"""Smaller witness launches for AttentionFMHA.

The witness launches found earlier give each tensor shape [16, 16, 16, 16] (65,536 elements). Tier K
certificates evaluate the launch with `cbv`, and building those allocations alone costs about 40 minutes
per module. With one tile block only one [16, 16, 16] slice is touched, so the leading dimension can be 1
(the kernel assumes the other three dimensions divisible by 16): 4,096 elements per tensor.

For each pair, writes the smaller launch into proofs/tier_k/cover/<pair>.lean when the symbolic run
(`Meta.symCheck2`, by compiled evaluation) accepts it, and records the outcome.

    .venv/bin/python -I scripts/tierk_shrink.py cutile_AttentionFMHA_0_O1 ...

Results: experiments/tier_k/runs/shrink.jsonl.
"""
import json, pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "experiments/tier_k/runs/shrink.jsonl"


def source(pair):
    for p in (ROOT / "proofs" / "tier_k" / "cover" / f"{pair}.lean", ROOT / "proofs" / "tier_k" / f"{pair}.lean"):
        if p.exists():
            return p
    return None


def shrink(L0):
    """Leading dimension 1 and 4,096-element allocations; None if the launch is not of that form."""
    if L0.count("List.replicate 65536 0") != 4:
        return None
    new = L0.replace("List.replicate 65536 0", "List.replicate 4096 0")
    new, n = re.subn(r"(\.ptr (\d+) 0, )\.int 16,", r"\1.int 1,", new)
    return new if n == 4 else None


# Explicit witnesses (3 Dec 2026) for the AttentionFMHA kernels with 128- or 256-row tiles: query length,
# key length and query offset (`input_pos`). With the offset at or past the keys the causal mask is all
# true, so only the unmasked loop runs (its tiles are uniform under the constant float model).
EXPLICIT = {
    "cutile_AttentionFMHA_2": (16, 128, 128), "cutile_AttentionFMHA_4": (16, 128, 128),
    "cutile_AttentionFMHA_6": (16, 64, 64), "cutile_AttentionFMHA_7": (16, 128, 128),
    "cutile_AttentionFMHA_8": (16, 128, 128), "cutile_AttentionFMHA_9": (16, 16, 0),
    "cutile_AttentionFMHA_11": (16, 128, 128),
}


def explicit(sq, sk, pos):
    """Shapes [1, 16, S, 16] (strides [16 S 16, 16 S, 16, 1]) for Q, K, V, Out; scale bits 0; offset `pos`."""
    def grp(n, S):
        return [f".ptr {n} 0", ".int 1", ".int 16", f".int {S}", ".int 16", f".int {16 * S * 16}", f".int {S * 16}", ".int 16", ".int 1"]
    al = lambda n: f'((.float "f16"), List.replicate {n} 0, true)'
    allocs = ", ".join(al(16 * x * 16) for x in (sq, sk, sk, sq))
    args = ", ".join(grp(0, sq) + grp(1, sk) + grp(2, sk) + grp(3, sq) + [".int 0", f".int {pos}"])
    return f"def L0 : Launch := {{ grid := 1, allocs := [{allocs}], args := [{args}] }}"


# MoE_0 and MoE_1 (5 Dec 2026): every routing id is the sentinel 16 (rejected by the token mask), so the
# gathers read nothing and the output store writes nothing; the tiles stay uniform and the run is fully
# symbolic. With distinct ids the gather tiles vary by row and column, which lane formulas cannot express.
MOE_MASKED = ("cutile_MoE_0", "cutile_MoE_1")


def moe_masked(L0):
    """`acceptance_certs.moe_launch` with hidden sizes K = N = 16 (the kernel assumes multiples of 16; the expert
    weight tile then has 256 in-bound lanes instead of 8,192) and every routing id the sentinel."""
    sys.path.insert(0, str(ROOT / "scripts"))
    from acceptance_certs import moe_launch
    _, lean = moe_launch(K=16, N=16)
    new = re.sub(r"\[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15(, 16)*\]", "(List.replicate 128 16)", lean)
    return f"def L0 : Launch := {new}" if new != lean else None


def check(src, L0):
    head = [l for l in src.read_text().splitlines() if l.startswith(("import", "set_option", "namespace", "open", "def P "))]
    f = ROOT / "proofs" / "tier_k" / "_shrink.lean"
    f.write_text("\n".join(head) + "\n" + L0 + "\n#eval symCheck2 100000 P L0\n")
    try:
        out = subprocess.run(["lake", "-d", "lean", "env", "lean", "-DmaxRecDepth=100000000", str(f)], cwd=ROOT,
                             capture_output=True, text=True, timeout=3600).stdout
    finally:
        f.unlink(missing_ok=True)
    return out.strip().splitlines()[-1:] == ["true"]


for pair in sys.argv[1:]:
    src = source(pair)
    if src is None:
        r = {"pair": pair, "ok": False, "why": "no source certificate"}
    else:
        text = src.read_text()
        L0 = [l for l in text.splitlines() if l.startswith("def L0")][0]
        kernel = pair.rsplit("_", 1)[0]
        new = (explicit(*EXPLICIT[kernel]) if kernel in EXPLICIT else
               moe_masked(L0) if kernel in MOE_MASKED else shrink(L0))
        if new is None:
            r = {"pair": pair, "ok": False, "why": "launch not of the expected form"}
        elif check(src, new):
            dst = ROOT / "proofs" / "tier_k" / "cover" / f"{pair}.lean"
            dst.parent.mkdir(exist_ok=True)
            dst.write_text(text.replace(L0, new))
            r = {"pair": pair, "ok": True, "covered": True}
        else:
            r = {"pair": pair, "ok": True, "covered": False}
    with open(OUT, "a") as f:
        f.write(json.dumps(r) + "\n")
    print(json.dumps(r), flush=True)
