"""Exact model of cuda-tile v13.5.0 LoopSplit.cpp bound arithmetic vs. the original loop.

Original:  for iv in [lb, ub) step s (cmp signed/unsigned):  if (iv PRED c) THEN else ELSE
Split (performLoopSplit): sp = c (+1 for GT/LE); if step != 1: sp = lb + ceildiv(sp - lb, s) * s;
  loop1 = [lb, min(sp, ub)) runs branch B1, loop2 = [max(sp, lb), ub) runs branch B2,
  with B1 = then for LT/LE, else for GT/GE (secondThen = GT/GE).
All arithmetic is W-bit two's-complement wraparound, as in the emitted addi/subi/divi/muli/mini/maxi
(none of which carry overflow flags in LoopSplit.cpp).
We compare the sequence of (iv, branch) executions. The IV increment never wraps in the
cases reported (we require lb + n*s to stay in range for the original loop).
"""
import itertools, sys

def mk(W):
    M = 1 << W
    def u(x): return x % M
    def s(x):
        x %= M
        return x - M if x >= M // 2 else x
    return M, u, s

def run_loop(lb, ub, step, signed, W, branch_fn, limit=10**6):
    M, u, s = mk(W)
    conv = s if signed else u
    out, iv = [], u(lb)
    while conv(iv) < conv(ub):
        out.append((conv(iv), branch_fn(iv)))
        nxt = iv + step
        if conv(nxt) <= conv(iv):  # would wrap: treat as unsupported/undefined, skip case
            return None
        iv = u(nxt)
        if len(out) > limit:
            return None
    return out

def ceildiv(a, b, signed, W):
    M, u, s = mk(W)
    if signed:
        a, b = s(a), s(b)
        q = -((-a) // b)  # ceil for b > 0
        return u(q)
    a, b = u(a), u(b)
    return u(-((-a) // b))

def orig(lb, ub, step, c, pred, signed, W):
    M, u, s = mk(W)
    conv = s if signed else u
    def br(iv):
        x, y = conv(iv), conv(c)
        return {'LT': x < y, 'LE': x <= y, 'GT': x > y, 'GE': x >= y}[pred]
    return run_loop(lb, ub, step, signed, W, lambda iv: 'T' if br(iv) else 'E')

def split(lb, ub, step, c, pred, signed, W):
    M, u, s = mk(W)
    conv = s if signed else u
    sp = u(c + 1) if pred in ('GT', 'LE') else u(c)
    if step != 1:
        diff = u(sp - lb)
        k = ceildiv(diff, step, signed, W)
        sp = u(lb + u(k * step))
    mn = sp if conv(sp) < conv(ub) else u(ub)
    mx = sp if conv(sp) > conv(lb) else u(lb)
    second_then = pred in ('GT', 'GE')
    b1 = 'E' if second_then else 'T'
    b2 = 'T' if second_then else 'E'
    l1 = run_loop(lb, mn, step, signed, W, lambda iv: b1)
    l2 = run_loop(mx, ub, step, signed, W, lambda iv: b2)
    if l1 is None or l2 is None:
        return None
    return l1 + l2

def search(W, steps, signed_opts=(True, False), first_only=True):
    M, u, s = mk(W)
    found = []
    vals = range(M)
    for signed in signed_opts:
        for pred in ('LT', 'LE', 'GT', 'GE'):
            for step in steps:
                for lb, ub, c in itertools.product(vals, vals, vals):
                    o = orig(lb, ub, step, c, pred, signed, W)
                    if o is None:
                        continue
                    p = split(lb, ub, step, c, pred, signed, W)
                    if p != o:
                        conv = s if signed else u
                        found.append(dict(W=W, signed=signed, pred=pred, step=step,
                                          lb=conv(lb), ub=conv(ub), c=conv(c), orig=o, split=p))
                        if first_only:
                            break
    return found

if __name__ == '__main__':
    W = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    res = search(W, steps=range(1, 8))
    by = {}
    for r in res:
        by.setdefault((r['signed'], r['pred'], r['step']), r)
    for k, r in sorted(by.items()):
        print(r)
    print('mismatch classes:', len(by))


def split_fixed(lb, ub, step, c, pred, signed, W):
    """Proposed fix for LoopSplit.cpp. Never wraps, and needs no wider type.

    1. sp0 = c for < and >=, and the saturating c + 1 for > and <=.
    2. sp1 = clamp(sp0, lb, ub) in the loop's signedness.
    3. For step != 1, d = sp1 - lb and R = ub - lb are both nonnegative, so they are computed
       as unsigned. k = ceildiv_u(d, step). If k <= R / step (unsigned floor), the aligned
       point is lb + k * step, which cannot pass ub. Otherwise no iteration lies in
       [sp1, ub), and the split point is ub.
    4. The loops are [lb, sp) and [sp, ub).
    """
    M, u, s = mk(W)
    conv = s if signed else u
    mx = (1 << (W - 1)) - 1 if signed else M - 1
    if pred in ('GT', 'LE'):
        sp = u(c) if conv(c) == mx else u(c + 1)
    else:
        sp = u(c)
    if conv(ub) < conv(lb):
        sp1 = u(lb)
    else:
        sp1 = u(lb) if conv(sp) < conv(lb) else (u(ub) if conv(sp) > conv(ub) else u(sp))
    if step != 1:
        d = u(sp1 - lb)
        R = u(ub - lb) if conv(ub) >= conv(lb) else 0
        k = -((-d) // step)
        sp1 = u(lb + k * step) if k <= R // step else u(ub)
    second_then = pred in ('GT', 'GE')
    b1 = 'E' if second_then else 'T'
    b2 = 'T' if second_then else 'E'
    l1 = run_loop(lb, sp1, step, signed, W, lambda iv: b1)
    l2 = run_loop(sp1, ub, step, signed, W, lambda iv: b2)
    if l1 is None or l2 is None:
        return None
    return l1 + l2


def check_fixed(W, steps=range(1, 8)):
    M, u, s = mk(W)
    bad = 0
    total = 0
    for signed in (True, False):
        for pred in ('LT', 'LE', 'GT', 'GE'):
            for step in steps:
                for lb in range(M):
                    for ub in range(M):
                        for c in range(M):
                            o = orig(lb, ub, step, c, pred, signed, W)
                            if o is None:
                                continue
                            total += 1
                            if split_fixed(lb, ub, step, c, pred, signed, W) != o:
                                bad += 1
    return total, bad
