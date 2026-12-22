"""Family-1 loop-split witness written as an ordinary cuTile Python kernel (cuda-tile 1.8.1).

cuTile Python runs its own loop-split pass (src/cuda/tile/_passes/loop_split.py) unconditionally.
For `if i > c` it splits at `c + 1`, which wraps when c is the maximum of the index type.

Expected (Python reference): sum over i in range(n) of (1000 + i if i > c else i).
Run on a GPU:  python cutile_loop_split.py
"""
import cuda.tile as ct
import torch


@ct.kernel
def gt_kernel(out, n, c):
    acc = 0
    for i in range(n):
        if i > c:
            acc = acc + 1000 + i
        else:
            acc = acc + i
    ct.store(out, index=(0,), tile=ct.full((1,), acc, dtype=out.dtype))


@ct.kernel
def le_kernel(out, n, c):
    acc = 0
    for i in range(n):
        if i <= c:
            acc = acc + 1000 + i
        else:
            acc = acc + i
    ct.store(out, index=(0,), tile=ct.full((1,), acc, dtype=out.dtype))


def reference(kind, n, c):
    hit = (lambda i: i > c) if kind == "gt" else (lambda i: i <= c)
    return sum(1000 + i if hit(i) else i for i in range(n))


def run(kernel, kind, n, c):
    out = torch.zeros(1, dtype=torch.int32, device="cuda")
    ct.launch(torch.cuda.current_stream(), (1,), kernel, (out, n, c))
    torch.cuda.synchronize()
    got, exp = int(out.item()), reference(kind, n, c)
    status = "OK" if got == exp else "MISCOMPILE"
    print(f"{kind} n={n} c={c}: gpu={got} reference={exp} {status}")
    return dict(kind=kind, n=n, c=c, gpu=got, reference=exp, status=status)


if __name__ == "__main__":
    import json, sys
    rows = []
    for c in (1, 2**31 - 1):
        rows.append(run(gt_kernel, "gt", 4, c))
        rows.append(run(le_kernel, "le", 4, c))
    print("JSON " + json.dumps(rows))
    sys.exit(0)
