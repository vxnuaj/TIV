# Exact check of split-point formulas for cuTile loop splitting (NVIDIA/cutile-python#128).
"""Exact check of split-point formulas. The split keeps i < s in the first loop and i >= s in
the second (contiguous ranges), so it is correct for every start and stop iff
(i < s) == (i <= c) for every reachable i, that is MIN <= i <= MAX - 1 (i < stop <= MAX)."""
import numpy as np, sys

def check(width, signed):
    lo, hi = (-(1 << (width - 1)), (1 << (width - 1)) - 1) if signed else (0, (1 << width) - 1)
    MAX = hi
    def wrap(x):
        m = np.mod(x, 1 << width)
        return np.where(m > hi, m - (1 << width), m) if signed else m
    c = np.arange(lo, hi + 1, dtype=np.int64)
    forms = {
        "original c+1": wrap(c + 1),
        "ours eq+select": np.where(c == MAX, MAX, wrap(c + 1)),
        "maintainer min(c,MAX-1)+1": np.minimum(c, MAX - 1) + 1,
        "max(c,c+1) [wrap-dependent]": np.maximum(c, wrap(c + 1)),
    }
    i = np.arange(lo, MAX, dtype=np.int64)          # reachable iteration values
    res = {}
    for name, s in forms.items():
        want = i[None, :] <= c[:, None]
        got = i[None, :] < s[:, None]
        res[name] = int((want != got).any(axis=1).sum())   # number of c values with some wrong iteration
    return len(c), res

for w in list(range(2, 13)) + [16]:
    for signed in (True, False):
        n, res = check(w, signed)
        print(("i" if signed else "u") + str(w), f"c values {n}", "bad c values:", res, flush=True)
