"""And 12.9: Tier K certificates for a sample of VERIFIED TileGym pairs.

For each sample entry (short name, kernel function), takes the highest optimization level whose
output differs from -O0 (else -O3), copies `def P`, `def Q` and `def L0` from its Tier N certificate
(experiments/tilegym/verdicts/<kernel>_O<l>/certificate.lean) to proofs/certs/tg_<short>_O<l>.lean and
proofs/tier_k/tg_<short>_O<l>.lean, which is the layout scripts/tierk_pieces.py reads, and runs
tierk_pieces on it (one Lean process at a time, memory capped). Results append to
experiments/tilegym/tierk.jsonl.

    .venv/bin/python -I scripts/tilegym_tierk.py [SHORT ...]
"""
import json
import pathlib
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
TG = ROOT / "experiments" / "tilegym"
SAMPLE = [  # families the 90 real Tier K pairs do not cover
    ("mla_decode", "_decode_mla_kv_paged_kernel"),
    ("mla_prefill", "_prefill_mla_kernel"),
    ("gdr_chunk_h", "chunk_gated_delta_rule_fwd_kernel_h_blockdim64"),
    ("gdr_recurrent", "fused_recurrent_gated_delta_rule_fwd_kernel_ct"),
    ("fp8_block_gemm", "w8a8_block_fp8_matmul_kernel_ct_tma"),
    ("grouped_gemm", "_grouped_gemm_fwd_kernel_ct"),
    ("fp8_group_quant", "_per_token_group_quant_8bit_kernel"),
    ("liger_swiglu", "_swiglu_fwd_ct"),
    ("liger_rms_norm", "_rms_norm_fwd_ct"),
    ("fused_moe", "_fused_moe_kernel"),
]


def stage(short, fn):
    recs = [json.loads(l) for l in (TG / "verdicts.jsonl").read_text().splitlines() if l.strip()]
    rs = sorted((r for r in recs if r["function"] == fn and r.get("level")), key=lambda r: r["level"])
    if not rs or any(r["status"] != "VERIFIED" for r in rs):
        return None, "not VERIFIED at every level"
    pick = next((r for r in reversed(rs) if not r.get("identical") and not r.get("same_as_level")), rs[-1])
    lvl = pick.get("same_as_level") or pick["level"]
    cert = TG / "verdicts" / f"{pick['kernel']}_O{lvl}" / "certificate.lean"
    lines = cert.read_text().splitlines()
    keep = [l for l in lines if l.startswith(("def P ", "def Q ", "def L0 "))]
    pair = f"tg_{short}_O{pick['level']}"
    body = "\n".join(["-- TileGym pair staged for scripts/tierk_pieces.py (from " + str(cert.relative_to(ROOT)) + ")",
                      "import TIV", ""] + keep) + "\n"
    (ROOT / "proofs" / "certs" / f"{pair}.lean").write_text(body)
    (ROOT / "proofs" / "tier_k" / f"{pair}.lean").write_text(body)
    return pair, {"function": fn, "kernel": pick["kernel"], "level": pick["level"], "identical": pick.get("identical")}


def main():
    want = set(sys.argv[1:])
    out = TG / "tierk.jsonl"
    done = {json.loads(l)["short"] for l in out.read_text().splitlines()} if out.exists() else set()
    for short, fn in SAMPLE:
        if (want and short not in want) or short in done:
            continue
        pair, info = stage(short, fn)
        if pair is None:
            rec = {"short": short, "function": fn, "status": "skipped", "reason": info}
        else:
            t = time.time()
            env = dict(__import__("os").environ, TIERK_CAP_GB=__import__("os").environ.get("SAMPLE_CAP_GB", "14"))   # the standing cap; 24 GB was for AttentionFMHA only

            def attempt(flags):
                p = subprocess.run([str(ROOT / ".venv/bin/python"), "-I", str(ROOT / "scripts/tierk_pieces.py"), *flags, pair],
                                   cwd=ROOT, capture_output=True, text=True, env=env)
                res = [json.loads(l) for l in (ROOT / "experiments/tier_k/runs/results_pieces.jsonl").read_text().splitlines()
                       if l.strip() and json.loads(l).get("pair") == pair]
                return p, (res[-1] if res else {})
            p, last = attempt([])
            mode = "taint"
            # loads that feed addresses (paged KV, routing ids) fail the cross-model taint check (module D);
            # memory-level taint (Meta.MT, `verifiedSymW`) treats loads from never-written memory as untainted
            if not last.get("ok") and "/D.lean" in str(last.get("error", "")):
                p, last = attempt(["--memtaint"])
                mode = "memtaint"
            ax = set(last.get("axioms") or [])
            rec = {"short": short, "pair": pair, **info, "mode": mode, "seconds": round(time.time() - t), "ok": last.get("ok"),
                   "tier": "K" if last.get("ok") and ax <= {"propext", "Classical.choice", "Quot.sound"} else None,
                   "peak_gb": last.get("peak_gb"), "result": {k: v for k, v in last.items() if k not in ("pair", "steps")},
                   "tail": (p.stdout + p.stderr)[-1500:]}
        with out.open("a") as f:
            f.write(json.dumps(rec) + "\n")
        print(short, rec.get("ok"), rec.get("tier"), rec.get("seconds"), rec.get("reason", ""), flush=True)


if __name__ == "__main__":
    main()
