"""`tiv verify` and `tiv optimize-and-verify` (spec §6.2).

    scripts/tiv verify --before P.mlir --after Q.mlir --contract C.json --out DIR
    scripts/tiv optimize-and-verify --input P.mlir --opt-level N --contract C.json --out DIR

This driver is untrusted orchestration. Every VERIFIED or COUNTEREXAMPLE status is backed by a Lean
certificate (DIR/certificate.lean) that this driver writes and then checks with the Lean kernel;
the status is reported only if that check succeeds, and the certificate's axioms are recorded.

Inputs to `verify` must be in MLIR generic form (`cuda-tile-opt --mlir-print-op-generic`), which
is what TIV imports; `optimize-and-verify` produces the generic forms itself (on Modal, where
the pinned NVIDIA toolchain is built).

Heavy Lean work runs one process at a time, in its own process group, killed on timeout or above
the memory cap (scripts/acceptance_certs.run_capped).
"""
import argparse
import hashlib
import itertools
import json
import pathlib
import random
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from acceptance_certs import run_capped, params as entry_params, ELEM   # noqa: E402

EXE = ROOT / "lean" / ".lake" / "build" / "bin" / "tiv"
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# TILEPROOF_TIERS=N skips the Tier K attempts (evaluated and symbolic), for corpus-scale audits
CERT_TIERS = [t for t in (("K", "decide_cbv"), ("N", "native_decide"))
              if t[0] in __import__("os").environ.get("TILEPROOF_TIERS", "KN")]
TIMEOUT_K = 300
TIMEOUT_N = int(__import__("os").environ.get("TILEPROOF_TIMEOUT_N", "600"))   # seconds per Tier N certificate check
WIDTH = {"i1": 1, "i8": 8, "i16": 16, "i32": 32, "i64": 64}


# seconds for one counterexample search (`refute-batch`); corpus audits lower it (TILEPROOF_REFUTE_TIMEOUT)
REFUTE_TIMEOUT = int(__import__("os").environ.get("TILEPROOF_REFUTE_TIMEOUT", "900"))


def tp(*args, timeout=600):
    try:
        r = subprocess.run([str(EXE), *map(str, args)], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return 124, ""   # no JSON line: callers treat it as no result
    return r.returncode, r.stdout.strip()


def last_json(text):
    for line in reversed(text.splitlines()):
        line = line.strip()
        if line.startswith("{"):
            return json.loads(line)
    return None


def sha256(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


# ---------------------------------------------------------------- candidate launches

def eval_term(t, ints, signed, contract):
    if "arg" in t:
        i = t["arg"]
        v = ints[i]
        w = WIDTH[contract_int_type(contract, i)]
        return (v - (1 << w) if v >= (1 << (w - 1)) else v) if signed else v
    if "const" in t:
        return t["const"]
    if "element_count" in t:
        return next(a["element_count"] for a in contract["allocations"] if a["id"] == t["element_count"])
    a, b = t["add"]
    return eval_term(a, ints, signed, contract) + eval_term(b, ints, signed, contract)


def contract_int_type(contract, i):
    return next(a["type"] for a in contract["arguments"] if a["index"] == i)


def relations_hold(contract, ints):
    for r in contract.get("relations", []):
        s = r["signedness"] == "signed"
        x, y = eval_term(r["lhs"], ints, s, contract), eval_term(r["rhs"], ints, s, contract)
        if not {"le": x <= y, "lt": x < y, "eq": x == y}[r["op"]]:
            return False
    return True


def int_candidates(arg):
    w = WIDTH[arg["type"]]
    lo = arg.get("signed_min", -(1 << (w - 1)))
    hi = arg.get("signed_max", (1 << (w - 1)) - 1)
    base = [0, 1, 2, 3, 4, 7, 8, 16, 32, 64, 128, 256, -1, lo, hi, lo + 1, hi - 1, (lo + hi) // 2]
    vals = sorted({v for v in base if lo <= v <= hi})
    return vals, w


def int_combos(contract, n, rng):
    """All integer assignments when the ranges are small, otherwise the small/boundary values plus a
    uniform sample; only assignments satisfying every relation are kept."""
    int_args = [a for a in contract["arguments"] if a["kind"] == "integer"]
    if not int_args:
        return int_args, [()]
    spans = []
    for a in int_args:
        w = WIDTH[a["type"]]
        spans.append((a.get("signed_min", -(1 << (w - 1))), a.get("signed_max", (1 << (w - 1)) - 1)))
    total = 1
    for lo, hi in spans:
        total *= hi - lo + 1
    if total <= n:
        combos = list(itertools.product(*[range(lo, hi + 1) for lo, hi in spans]))
    else:
        base = [int_candidates(a)[0] for a in int_args]
        combos = list(dict.fromkeys(itertools.islice(itertools.product(*base), n // 2)))
        while len(combos) < n:
            combos.append(tuple(rng.choice(b) if rng.random() < 0.5 else rng.randint(lo, hi)
                                for b, (lo, hi) in zip(base, spans)))
    keep = []
    for combo in combos:
        ints = {a["index"]: v % (1 << WIDTH[a["type"]]) for a, v in zip(int_args, combo)}
        if relations_hold(contract, ints):
            keep.append(combo)
    return int_args, keep


def candidate_launches(contract, budget_elems=4_000_000, max_n=20_000, seed=7):
    """Launches admitted by the contract, as (json-for-cli, lean-term). Allocation contents are
    universally quantified by the contract, so any fill is admissible."""
    allocs = contract["allocations"]
    ids = [a["id"] for a in allocs]
    elems = max(1, sum(a["element_count"] for a in allocs))
    n = max(1, min(max_n, budget_elems // elems))
    int_args, combos = int_combos(contract, n, random.Random(seed))
    out = []
    for fill in ("zero", "iota"):
        for combo in combos[: max(1, n // 2)]:
            ints = {a["index"]: v % (1 << WIDTH[a["type"]]) for a, v in zip(int_args, combo)}
            la, ll = [], []
            for a in allocs:
                cnt, e = a["element_count"], a["element_type"]
                if "init" in a:
                    # fixed contents (a module global, MD-28)
                    la.append({"elem": e, "values": a["init"], "writable": a["writable"]})
                    ll.append(f"({ELEM[e]}, [{', '.join(map(str, a['init']))}], {str(a['writable']).lower()})")
                elif fill == "iota" and e.startswith("i"):
                    m = 1 << min(WIDTH[e], 16)
                    la.append({"elem": e, "values": [i % m for i in range(cnt)], "writable": a["writable"]})
                    ll.append(f"({ELEM[e]}, (List.range {cnt}).map (· % {m}), {str(a['writable']).lower()})")
                else:
                    la.append({"elem": e, "values": [0] * cnt, "writable": a["writable"]})
                    ll.append(f"({ELEM[e]}, List.replicate {cnt} 0, {str(a['writable']).lower()})")
            args_j, args_l = [], []
            for a in sorted(contract["arguments"], key=lambda a: a["index"]):
                if a["kind"] == "pointer":
                    k = ids.index(a["allocation"])
                    args_j.append({"ptr": [k, a["element_offset"]]}); args_l.append(f".ptr {k} {a['element_offset']}")
                else:
                    v = ints[a["index"]]
                    args_j.append({"int": v}); args_l.append(f".int {v}")
            L = {"grid": contract["grid"][0], "allocations": la, "args": args_j}
            out.append((L, "{ grid := %d, allocs := [%s], args := [%s] }" % (contract["grid"][0], ", ".join(ll), ", ".join(args_l))))
    return out


def contract_satisfiable_by_enumeration(contract, cap=1_000_000):
    """True/False when the integer ranges are small enough to enumerate; None otherwise."""
    int_args = [a for a in contract["arguments"] if a["kind"] == "integer"]
    ranges = []
    total = 1
    for a in int_args:
        w = WIDTH[a["type"]]
        lo = a.get("signed_min", -(1 << (w - 1))); hi = a.get("signed_max", (1 << (w - 1)) - 1)
        if hi < lo:
            return False
        ranges.append(range(lo, hi + 1)); total *= hi - lo + 1
        if total > cap:
            return None
    for combo in itertools.product(*ranges):
        ints = {a["index"]: v % (1 << WIDTH[a["type"]]) for a, v in zip(int_args, combo)}
        if relations_hold(contract, ints):
            return True
    return False


def write_launch(L):
    f = tempfile.NamedTemporaryFile("w", suffix=".json", delete=False)
    json.dump(L, f); f.close()
    return f.name


# ---------------------------------------------------------------- certificates

def certificate(kind, P, Q, C, L0, tactic):
    head = f"""-- TIV certificate ({kind}). Generated by scripts/tiv_cli.py; do not edit.
import TIV

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

namespace TIV.Cert

open TIV TIV.Sem TIV.Check TIV.Meta

attribute [local cbv_eval] TIV.Check.pe_app_cbv

def P : Op := {P}

def Q : Op := {Q}

/-- The contract, as validated against the schema (spec §6.2). -/
def C : TIV.Contract.Contract := {C}

/-- A launch state admitted by the contract. -/
def L0 : Launch := {L0}

theorem admits_ok : C.admitsLaunch L0 = true := by decide_cbv
"""
    if kind == "VERIFIED":
        body = f"""
theorem check_ok : check P Q = true := by {tactic}

theorem defined_ok : definedC execModel P L0 = true := by {tactic}

/-- TIVVerified (spec §5.2) under the contract. -/
theorem result : TIVVerified P Q (fun L => C.admitsLaunch L = true) :=
  Meta.verifiedC P Q _ check_ok L0 admits_ok defined_ok
"""
    elif kind == "OBS":
        body = f"""
theorem refutes_ok : refutesB execModel P Q L0 = true := by {tactic}

/-- COUNTEREXAMPLE (OBS): on L0, P is defined and Q completes with a final memory P cannot produce. -/
theorem result : ¬ Refines execModel P Q (fun L => C.admitsLaunch L = true) :=
  not_refines_of_refutesB_at execModel P Q _ L0 admits_ok refutes_ok
"""
    else:
        body = f"""
theorem refutes_ok : refutesUB execModel P Q L0 = true := by {tactic}

/-- COUNTEREXAMPLE (UB): on L0, P is defined and Q reaches immediate undefined behavior or a race. -/
theorem result : ¬ Refines execModel P Q (fun L => C.admitsLaunch L = true) :=
  not_refines_of_refutesUB execModel P Q _ L0 admits_ok refutes_ok
"""
    return head + body + "\nend TIV.Cert\n"


def full_certificate(P, Q, C, tactic):
    """VERIFIED in the full memory model (`Meta.AC.verified_lock_nv`), for kernels with atomics, on
    which v1 definedness never holds: full-model refinement for every float model, and non-vacuity
    (an admitted launch that is DefinedF and has a legal execution in which every block completes)."""
    return f"""-- TIV certificate (VERIFIED, full memory model). Generated by scripts/tiv_cli.py; do not edit.
import TIV

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

namespace TIV.Cert

open TIV TIV.Sem TIV.Check TIV.Meta

attribute [local cbv_eval] TIV.Check.pe_app_cbv

def P : Op := {P}

def Q : Op := {Q}

/-- The contract, as validated against the schema (spec §6.2). -/
def C : TIV.Contract.Contract := {C}

theorem check_ok : check P Q = true := by {tactic}

theorem lock_ok : LockSafe.lockSafeB C P (.int 32) = true := by {tactic}

theorem nv_ok : NV.nonvacB C P = true := by {tactic}

/-- TIVVerified in the full memory model, non-vacuous (`NV.TIVVerifiedFN`). -/
theorem result : NV.TIVVerifiedFN P Q (fun L => C.admitsLaunch L = true) :=
  AC.verified_lock_nv C P Q (.int 32) check_ok lock_ok nv_ok

end TIV.Cert
"""


def certify_full(out, P, Q, C):
    for tier, tactic in CERT_TIERS:
        path = out / "certificate.lean"
        path.write_text(full_certificate(P, Q, C, tactic))
        ok, got_tier, axioms, log = check_certificate(path)
        if ok:
            return {"tier": got_tier, "axioms": axioms, "certificate": "certificate.lean", "memory_model": "full (NVIDIA §8)"}
        (out / f"certificate_full_tier{tier}.log").write_text(log)
    (out / "certificate.lean").unlink(missing_ok=True)
    return None


def vacuity_certificate(C):
    return f"""-- TIV certificate (INVALID_INPUT: vacuous contract). Generated by scripts/tiv_cli.py.
import TIV

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

namespace TIV.Cert

open TIV TIV.Sem

def C : TIV.Contract.Contract := {C}

/-- The contract admits no launch state at all (spec §6.2, INVALID_INPUT). -/
theorem result : ∀ L : Launch, C.admitsLaunch L = false :=
  TIV.Contract.vacuousB_sound C (by decide_cbv)

end TIV.Cert
"""


def check_certificate(path, thm="result"):
    """Kernel-check the certificate; return (ok, tier, axioms, log) for its theorem `thm`."""
    tmp = path.with_suffix(".check.lean")
    tmp.write_text(path.read_text() + f"\n#print axioms TIV.Cert.{thm}\n")
    try:
        ok, out = run_capped(["lake", "-d", "lean", "env", "lean", str(tmp)], TIMEOUT_N if "native_decide" in path.read_text() else TIMEOUT_K)
    finally:
        tmp.unlink(missing_ok=True)
    m = re.search(r"depends on axioms: \[(.*?)\]", out, re.S)
    axioms = [a.strip() for a in m.group(1).split(",")] if m else None
    if not ok or axioms is None or any("sorry" in a for a in axioms):
        return False, None, axioms, out[-2000:]
    return True, ("K" if set(axioms) <= STD_AXIOMS else "N"), axioms, out[-2000:]


SYM_TIMEOUT = 3 * 3600   # per Lean process of a symbolic certificate (memory is capped separately)

SYM_HEAD = """-- TIV certificate (VERIFIED, symbolic witness). Generated by scripts/tiv_cli.py; do not edit.
-- Check with: lake -d lean env lean -DmaxRecDepth=100000000 <this file>
import TIV.TierK

set_option maxHeartbeats 0
set_option cbv.maxSteps 1000000000
"""


def sym_fuel(P, lean_launch):
    """The smallest fuel for which the symbolic run (`Meta.symCheck2`) succeeds, by compiled evaluation;
    `None` when the symbolic run does not cover the kernel. `cbv` costs grow with the fuel."""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=ROOT / "proofs" / "tier_k", delete=False) as f:
        f.write(f"""import TIV.TierK
open TIV TIV.Sem TIV.Meta
def P : Op := {P}
def L0 : Launch := {lean_launch}
def okF (F : Nat) : Bool := symCheck2 F P L0
def bs : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | n + 1, lo, hi => if lo + 1 ≥ hi then hi else if okF ((lo + hi) / 2) then bs n lo ((lo + hi) / 2) else bs n ((lo + hi) / 2) hi
#eval if okF 4096 then s!"fuel {{bs 20 0 4096}}" else "fuel none"
""")
        path = pathlib.Path(f.name)
    try:
        out = subprocess.run(["lake", "-d", "lean", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True, timeout=1800).stdout
    finally:
        path.unlink(missing_ok=True)
    m = re.search(r"fuel (\d+)", out)
    return int(m.group(1)) if m else None


def sym_defs(P, Q, C, lean_launch):
    return f"""def P : Op := {P}

def Q : Op := {Q}

def C : TIV.Contract.Contract := {C}

def L0 : Launch := {lean_launch}
"""


SYM_TAINT = "theorem taint_ok : (match elabKernel P with | some K => (tchkX K.body (fun _ => false)).isSome | none => false) = true := by\n  decide_cbv\n"


def sym_certificate(P, Q, C, lean_launch, F):
    """One file: refinement, admission, cross-model taint check and the symbolic witness (`Meta.verifiedSym2`)."""
    return SYM_HEAD + """
namespace TIV.Cert

open TIV TIV.Sem TIV.Check TIV.Meta

attribute [local cbv_eval] TIV.Check.pe_app_cbv

""" + sym_defs(P, Q, C, lean_launch) + f"""
theorem admits_ok : C.admitsLaunch L0 = true := by decide_cbv

theorem check_ok : check P Q = true := by decide_cbv

""" + SYM_TAINT + f"""
theorem sym_ok : symCheck2 {F} P L0 = true := by decide_cbv

/-- TIVVerified (spec §5.2) under the contract, with the witness by the symbolic run. -/
theorem result : TIVVerified P Q (fun L => C.admitsLaunch L = true) :=
  Meta.verifiedSym2 {F} P Q _ check_ok L0 admits_ok taint_ok sym_ok

end TIV.Cert
"""


def certify_symbolic(out, P, Q, C, lean_launch):
    """Tier K with the symbolic witness: first in one file, then with each theorem in its own module
    (a theorem's proof stays in memory for the rest of its file). `None` if neither checks."""
    F = sym_fuel(P, lean_launch)
    if F is None:
        (out / "certificate_symbolic.log").write_text("the symbolic run does not cover this kernel\n")
        return None
    # one file
    path = out / "certificate.lean"
    path.write_text(sym_certificate(P, Q, C, lean_launch, F))
    tmp = path.with_suffix(".check.lean")
    tmp.write_text(path.read_text() + "\n#print axioms TIV.Cert.result\n")
    try:
        ok, log = run_capped(["lake", "-d", "lean", "env", "lean", "-DmaxRecDepth=100000000", str(tmp)], SYM_TIMEOUT)
    finally:
        tmp.unlink(missing_ok=True)
    m = re.search(r"depends on axioms: \[(.*?)\]", log, re.S)
    axioms = [a.strip() for a in m.group(1).split(",")] if m else None
    if ok and axioms is not None and set(axioms) <= STD_AXIOMS:
        return {"tier": "K", "axioms": axioms, "certificate": "certificate.lean", "witness": f"symbolic (fuel {F})"}
    (out / "certificate_symbolic.log").write_text(log[-2000:])
    path.unlink(missing_ok=True)
    # one module per theorem, built under the CertsK library (which passes -DmaxRecDepth)
    ident = "Cli_" + hashlib.sha256((P + Q + C + lean_launch).encode()).hexdigest()[:16]
    d = ROOT / "proofs" / "CertsK" / ident
    d.mkdir(parents=True, exist_ok=True)
    ns = f"\nnamespace CertsK.{ident}\n\nopen TIV TIV.Sem TIV.Check TIV.Meta\n\n"
    end = f"\nend CertsK.{ident}\n"
    imp = f"import CertsK.{ident}.Defs\n"
    mods = {
        "Defs": SYM_HEAD + ns + sym_defs(P, Q, C, lean_launch) + end,
        "Adm": imp + SYM_HEAD + ns + "theorem admits_ok : C.admitsLaunch L0 = true := by decide_cbv\n" + end,
        "Chk": imp + SYM_HEAD + ns + "theorem check_ok : check P Q = true := by decide_cbv\n" + end,
        "Tnt": imp + SYM_HEAD + ns + SYM_TAINT + end,
        "Sym": imp + SYM_HEAD + ns + f"theorem sym_ok : symCheck2 {F} P L0 = true := by decide_cbv\n" + end,
        "Main": f"import CertsK.{ident}.Adm\nimport CertsK.{ident}.Chk\nimport CertsK.{ident}.Tnt\nimport CertsK.{ident}.Sym\n"
            + ns + f"""theorem result : TIVVerified P Q (fun L => C.admitsLaunch L = true) :=
  Meta.verifiedSym2 {F} P Q _ check_ok L0 admits_ok taint_ok sym_ok

#print axioms result
""" + end,
    }
    for name, text in mods.items():
        (d / f"{name}.lean").write_text(text)
    log = ""
    for name in mods:
        ok, log = run_capped(["lake", "-d", "lean", "build", f"CertsK.{ident}.{name}"], SYM_TIMEOUT)
        if not ok:
            (out / "certificate_modules.log").write_text(f"module {name}:\n" + log[-2000:])
            return None
    m = re.search(r"depends on axioms: \[(.*?)\]", log, re.S)
    axioms = [a.strip() for a in m.group(1).split(",")] if m else None
    if axioms is None or not set(axioms) <= STD_AXIOMS:
        return None
    cdir = out / "certificate"
    cdir.mkdir(exist_ok=True)
    for name in mods:
        shutil.copy(d / f"{name}.lean", cdir / f"{name}.lean")
    return {"tier": "K", "axioms": axioms, "certificate": f"certificate/ (modules CertsK.{ident}.*)",
            "witness": f"symbolic (fuel {F})"}


def strict_certificate(P, Q, C, tactic):
    """NVIDIA's official reading of overflow flags (cuda-tile#30, MD-2 `strict_ub`): for a flag-free source,
    the VERIFIED result of certificate.lean is also `TIVVerifiedS` (`Meta.verifiedS_of_verified`)."""
    return f"""-- TIV certificate (strict_ub). Generated by scripts/tiv_cli.py; do not edit.
import TIV

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

namespace TIV.Cert

open TIV TIV.Sem TIV.Check TIV.Meta

def P : Op := {P}

def Q : Op := {Q}

/-- The contract, as validated against the schema (spec §6.2). -/
def C : TIV.Contract.Contract := {C}

/-- No pure operation of the source reads `strictUB` (no overflow flags). -/
theorem strict_free : strictFreeP P = true := by {tactic}

/-- The VERIFIED result of certificate.lean (`TIVVerified`) holds under the official reading:
refinement for every float model and a source run defined under strict undefined behavior. -/
theorem result_strict (h : TIVVerified P Q (fun L => C.admitsLaunch L = true)) :
    TIVVerifiedS P Q (fun L => C.admitsLaunch L = true) :=
  Meta.verifiedS_of_verified P Q _ h strict_free

end TIV.Cert
"""


def certify_strict(out, before, P, Q, C):
    """The `strict_ub` field: PROVED only with a checked certificate_strict.lean."""
    _, o = tp("strict-free", before)
    if not (last_json(o) or {}).get("strict_free"):
        return {"strict_ub": "NOT_PROVED: the source carries an integer overflow flag; the result holds for the "
                             "deferred reading (MD-2) and for every float model, but no strict witness is established"}
    for tier, tactic in CERT_TIERS:
        path = out / "certificate_strict.lean"
        path.write_text(strict_certificate(P, Q, C, tactic))
        ok, got_tier, axioms, log = check_certificate(path, "result_strict")
        if ok:
            return {"strict_ub": "PROVED", "strict_certificate": "certificate_strict.lean", "strict_tier": got_tier}
    (out / "certificate_strict.lean").unlink(missing_ok=True)
    return {"strict_ub": "NOT_PROVED: certificate_strict.lean did not pass the Lean kernel within the limits"}


def certify(out, kind, P, Q, C, lean_launch):
    """Write and check a certificate: Tier K (evaluated witness, then for VERIFIED the symbolic witness),
    then Tier N."""
    for tier, tactic in CERT_TIERS:
        path = out / "certificate.lean"
        path.write_text(certificate(kind, P, Q, C, lean_launch, tactic))
        ok, got_tier, axioms, log = check_certificate(path)
        if ok:
            return {"tier": got_tier, "axioms": axioms, "certificate": "certificate.lean"}
        (out / f"certificate_tier{tier}.log").write_text(log)
        if tier == "K" and kind == "VERIFIED":
            res = certify_symbolic(out, P, Q, C, lean_launch)
            if res is not None:
                return res
    (out / "certificate.lean").unlink(missing_ok=True)
    return None


def safe_certificate(P, C, tactic, thm="safe_of_safeB"):
    return f"""-- TIVSafe certificate. Generated by scripts/tiv_cli.py; do not edit.
import TIV

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

namespace TIV.Cert

open TIV TIV.Sem TIV.Check TIV.Meta

attribute [local cbv_eval] TIV.Check.pe_app_cbv

def P : Op := {P}

/-- The contract, as validated against the schema (spec §6.2). -/
def C : TIV.Contract.Contract := {C}

/-- TIVSafe (spec §5.2): the source is defined on every launch the contract admits. -/
theorem result : TIVSafe P (fun L => C.admitsLaunch L = true) := {thm} C P (by {tactic})

end TIV.Cert
"""


def certify_safe(out, P, C, thm="safe_of_safeB"):
    """Write and check the TIVSafe certificate, Tier K first, then Tier N."""
    for tier, tactic in CERT_TIERS:
        path = out / "source_safe.lean"
        path.write_text(safe_certificate(P, C, tactic, thm))
        ok, got_tier, axioms, log = check_certificate(path)
        if ok:
            return {"tier": got_tier, "axioms": axioms, "certificate": "source_safe.lean"}
        (out / f"source_safe_tier{tier}.log").write_text(log)
    (out / "source_safe.lean").unlink(missing_ok=True)
    return None


# ---------------------------------------------------------------- verify

def verify(before, after, contract_path, out, extra=None):
    out = pathlib.Path(out); out.mkdir(parents=True, exist_ok=True)
    shutil.copy(before, out / "before.mlir"); shutil.copy(after, out / "after.mlir")
    shutil.copy(contract_path, out / "contract.json")
    before, after, contract_path = out / "before.mlir", out / "after.mlir", out / "contract.json"
    report = {"status": None, "kind": None, "reason": "", "source_safe": "UNKNOWN",
              "source_safe_note": "TIVSafe is not attempted yet (not implemented)",
              "strict_ub": "n/a", "tier": None, "axioms": None, "certificate": None,
              "hashes": {"before": sha256(before), "after": sha256(after), "contract": sha256(contract_path)},
              "toolchain": {"lean": (ROOT / "lean-toolchain").read_text().strip(), "tile_ir": "13.5"}}
    if extra:
        report.update(extra)
    _, dec = tp("decisions")
    report["modeling_decisions"] = [d["id"] + ": " + d["summary"] for d in json.loads(dec)]

    def finish(status, kind=None, reason=""):
        report.update(status=status, kind=kind, reason=reason)
        (out / "verdict.json").write_text(json.dumps(report, indent=1) + "\n")
        (out / "report.md").write_text(render(report))
        print(json.dumps({"status": status, "kind": kind, "reason": reason, "tier": report["tier"], "out": str(out)}))
        return report

    # 1. import, round trip, coverage, typing, contract schema (both programs)
    for name, f in (("before", before), ("after", after)):
        _, o = tp("check", f, "--contract", contract_path)
        v = last_json(o) or {"status": "INVALID_INPUT", "stage": "import", "reason": o[:300]}
        if v["status"] != "OK":
            return finish(v["status"], reason=f"{name}: {v.get('stage', '')}: {v.get('reason', '')}")
        _, norm = tp("roundtrip", f)
        (out / f"{name}.normalized.mlir").write_text(norm + "\n")
    _, C = tp("emit-contract", contract_path, before)
    (out / "contract.elaborated.txt").write_text(C + "\n")
    # witness launches come from the elaborated contract, which adds the allocations and hidden
    # arguments of globals (MD-28), allocas (MD-29) and multicast replicas (MD-30)
    _, CJ = tp("emit-contract-json", contract_path, before)
    _, P = tp("emit", before)
    _, Q = tp("emit", after)
    report["hashes"]["before_ast"] = hashlib.sha256(P.encode()).hexdigest()
    report["hashes"]["after_ast"] = hashlib.sha256(Q.encode()).hexdigest()
    contract = json.loads(contract_path.read_text())
    contract = {**contract, **json.loads(CJ)}

    # source safety (TIVSafe): `Meta.safe_of_safeB` enumerates bounded contracts;
    # `Meta.safe_of_safeTC` treats unbounded integer arguments as taint sources
    _, so = tp("safe", contract_path, before)
    sv = last_json(so) or {}
    thm = "safe_of_safeTC" if sv.get("method") == "taint" else "safe_of_safeB"
    if not sv.get("bounded"):
        report["source_safe_note"] = "contract has an integer argument that is neither bounded nor fully unbounded"
    elif not sv.get("safe"):
        report["source_safe_note"] = (f"safety check failed on one of {sv.get('launches')} admitted argument lists"
                                      + (" (unbounded arguments reach only data and typed if conditions)" if thm == "safe_of_safeTC" else ""))
    else:
        sc = certify_safe(out, P, C, thm)
        if sc:
            report["source_safe"] = "PROVED"
            report["source_safe_note"] = (f"Tier {sc['tier']} certificate {sc['certificate']} over "
                                          f"{sv.get('launches')} argument lists, axioms {sc['axioms']}")
        else:
            report["source_safe_note"] = "safety check passed but the certificate did not check"

    # 2. admissible states
    _, o = tp("vacuous", contract_path, before)
    if (last_json(o) or {}).get("vacuous"):
        path = out / "certificate.lean"
        path.write_text(vacuity_certificate(C))
        ok, tier, axioms, log = check_certificate(path)
        if ok:
            report.update(tier=tier, axioms=axioms, certificate="certificate.lean")
            return finish("INVALID_INPUT", reason="the contract admits no launch state (Lean-checked: Contract.vacuousB_sound)")
        (out / "certificate.log").write_text(log)
        path.unlink(missing_ok=True)
    cands = candidate_launches(contract)
    if not cands:
        sat = contract_satisfiable_by_enumeration(contract)
        if sat is False:
            return finish("INVALID_INPUT", reason="the contract admits no launch state (checked by enumerating the integer ranges)")
        return finish("UNKNOWN", reason="no admissible launch state found for the non-vacuity witness")

    # 3. one pass over the candidates in Lean: the first launch where P is defined (non-vacuity
    #    witness) and the first where P is defined and Q is refuted (OBS or UB)
    _, o = tp("verify", before, after)
    v = last_json(o) or {}
    # When the checker already verifies the pair no refutation exists, so a short prefix of the
    # candidates usually yields the witness; unbounded contracts give thousands of candidates.
    b = {}
    if v.get("verdict") == "VERIFIED" and len(cands) <= 16:
        # the checker verifies the pair, so no refutation exists: only the witness is needed, and
        # `defined` finds it without running Q (refute-batch evaluates both, much slower on large launches)
        for i, (L, _) in enumerate(cands):
            _, o = tp("defined", before, "--launch", write_launch(L), timeout=REFUTE_TIMEOUT)
            if (last_json(o) or {}).get("defined"):
                b = {"first_defined": i}
                break
    if not b and v.get("verdict") == "VERIFIED" and len(cands) > 16:
        _, o = tp("refute-batch", before, after, "--launches", write_launch([L for L, _ in cands[:16]]), timeout=REFUTE_TIMEOUT)
        b = last_json(o) or {}
        if b.get("first_defined") is None:
            b = {}
    if not b:
        batch = write_launch([L for L, _ in cands])
        rc, o = tp("refute-batch", before, after, "--launches", batch, timeout=REFUTE_TIMEOUT)
        b = last_json(o) or {}
        if rc == 124:
            return finish("UNKNOWN", reason=("checker: " + v.get("reason", "rejected") + "; " if v.get("verdict") != "VERIFIED" else "")
                          + f"evaluating the candidate launches exceeded {REFUTE_TIMEOUT} s")
    if b.get("first_defined") is None:
        sat = contract_satisfiable_by_enumeration(contract)
        if sat is False:
            return finish("INVALID_INPUT", reason="the contract admits no launch state (checked by enumerating the integer ranges)")
        # kernels with atomics are never v1-defined: try the full-model route (lock safety and
        # sequential non-vacuity, `Meta.AC.verified_lock_nv`)
        _, lo = tp("locksafe", contract_path, before)
        if v.get("verdict") == "VERIFIED" and (last_json(lo) or {}).get("locksafe"):
            res = certify_full(out, P, Q, C)
            if res is not None:
                report.update(res, strict_ub="NOT_PROVED: full memory model certificate; the strict reading is not "
                                             "established for it")
                return finish("VERIFIED")
        return finish("UNKNOWN", reason="P is not shown defined on any candidate admissible launch (non-vacuity not established)")

    # 4. the checker
    if v.get("verdict") == "VERIFIED":
        if b.get("index") is not None:
            return finish("UNKNOWN", reason="internal inconsistency: the checker accepts the pair but a refutation was found; report this")
        L, lean = cands[b["first_defined"]]
        res = certify(out, "VERIFIED", P, Q, C, lean)
        if res is None:
            return finish("UNKNOWN", reason="the checker accepts the pair but the certificate did not pass the Lean kernel within the limits")
        report.update(res, witness_launch=L)
        report.update(certify_strict(out, before, P, Q, C))
        return finish("VERIFIED")

    # 5. counterexample
    if b.get("index") is not None:
        L, lean = cands[b["index"]]
        res = certify(out, b["kind"], P, Q, C, lean)
        if res is not None:
            report.update(res, counterexample_launch=L)
            return finish("COUNTEREXAMPLE", kind=b["kind"], reason="checker: " + v.get("reason", ""))
        return finish("UNKNOWN", reason="a counterexample was found by evaluation but its certificate did not pass the Lean kernel within the limits")
    return finish("UNKNOWN", reason="checker: " + v.get("reason", "rejected") + f"; no counterexample among {len(cands)} candidate launches")


def render(r):
    lines = [f"# TIV report", "", f"**Status:** {r['status']}" + (f" ({r['kind']})" if r.get("kind") else ""), ""]
    if r.get("reason"):
        lines += [f"**Reason:** {r['reason']}", ""]
    lines += [f"- Certificate: {r.get('certificate') or 'none'}",
              f"- Tier: {r.get('tier') or 'n/a'}",
              f"- Axioms: {', '.join(r['axioms']) if r.get('axioms') else 'n/a'}",
              f"- source_safe: {r['source_safe']} ({r['source_safe_note']})",
              f"- strict_ub: {r['strict_ub']}",
              f"- Lean toolchain: {r['toolchain']['lean']}; Tile IR {r['toolchain']['tile_ir']}"]
    if r.get("nvidia"):
        lines += [f"- NVIDIA: {r['nvidia']}"]
    lines += ["", "## Hashes (SHA-256)", ""] + [f"- {k}: `{v}`" for k, v in r["hashes"].items()]
    lines += ["", "## Modeling decisions (spec §5.4)", ""] + [f"- {d}" for d in r["modeling_decisions"]]
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------- optimize-and-verify

def optimize_and_verify(inp, level, contract_path, out):
    import modal
    sys.path.insert(0, str(ROOT))
    from infra.modal_fuzz import app, optimize_level
    out = pathlib.Path(out); out.mkdir(parents=True, exist_ok=True)
    text = pathlib.Path(inp).read_text()
    shutil.copy(inp, out / "input.mlir")
    with app.run():
        res = optimize_level.remote(text, level)
    (out / "optimizer.stderr.txt").write_text(res.get("stderr", ""))
    (out / "optimizer.version.txt").write_text(res.get("version", ""))
    manifest = json.loads((ROOT / "experiments" / "manifest.json").read_text())
    nvidia = {"cuda_tile": manifest["tools"]["cuda-tile"], "llvm": manifest["tools"]["llvm"],
              "version": res.get("version", "").strip(), "opt_level": level,
              "flags": f"--opt-level={level}"}
    if res.get("input_generic") is None or res.get("optimized_generic") is None:
        (out / "verdict.json").write_text(json.dumps({"status": "INVALID_INPUT", "reason": res.get("input_err") or res.get("stderr"), "nvidia": nvidia}, indent=1))
        print(json.dumps({"status": "INVALID_INPUT"}))
        return
    (out / "optimized.mlir").write_text(res["optimized"])
    (out / "input.generic.mlir").write_text(res["input_generic"])
    (out / "optimized.generic.mlir").write_text(res["optimized_generic"])
    verify(out / "input.generic.mlir", out / "optimized.generic.mlir", contract_path, out, extra={"nvidia": nvidia})


def main():
    ap = argparse.ArgumentParser(prog="tiv")
    sub = ap.add_subparsers(dest="mode", required=True)
    v = sub.add_parser("verify")
    v.add_argument("--before", required=True); v.add_argument("--after", required=True)
    v.add_argument("--contract", required=True); v.add_argument("--out", required=True)
    o = sub.add_parser("optimize-and-verify")
    o.add_argument("--input", required=True); o.add_argument("--opt-level", type=int, choices=[0, 1, 2, 3], required=True)
    o.add_argument("--contract", required=True); o.add_argument("--out", required=True)
    a = ap.parse_args()
    if a.mode == "verify":
        r = verify(a.before, a.after, a.contract, a.out)
        sys.exit({"VERIFIED": 0, "COUNTEREXAMPLE": 1, "UNKNOWN": 3, "UNSUPPORTED": 4}.get(r["status"], 2))
    optimize_and_verify(a.input, a.opt_level, a.contract, a.out)


if __name__ == "__main__":
    main()
