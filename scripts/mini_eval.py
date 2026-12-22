"""Tiny reference evaluator for scalar CUDA Tile IR as printed by cuda-tile-optimize v13.5.0.

UNTRUSTED scratch tool (not part of TIV's TCB). Supports only rank-0 integer tiles and the ops
needed by experiments/optimizer/loopsplit: constant, addi, subi, muli, divi, mini, maxi, cmpi, select, trunci,
exti, if/yield/else, for [unsigned]/continue, store_ptr_tko (records the stored value), return.
Semantics follow the 13.5 Operations chapter: wrap-around integer arithmetic, explicit signedness,
divi rounding modes, for-loop termination when iv >= ub in the loop's signedness.

Usage:  python3 -I scripts/mini_eval.py FILE.mlir arg1=VAL arg2=VAL ...
Pointer arguments are ignored; the script prints every value stored by store_ptr_tko.
"""
import re
import sys


def mask(w): return (1 << w) - 1
def to_u(x, w): return x & mask(w)
def to_s(x, w):
    x &= mask(w)
    return x - (1 << w) if x >> (w - 1) else x


def width(ty):
    m = re.search(r"tile<i(\d+)>", ty)
    if not m:
        raise ValueError(f"unsupported type: {ty}")
    return int(m.group(1))


def parse_block(lines, i):
    """Parse statements until a closing '}' line. Returns (stmts, index_of_closing_line)."""
    stmts = []
    while i < len(lines):
        ln = lines[i]
        if ln.startswith("}"):
            return stmts, i
        if ln.endswith("{"):
            head = ln[:-1].strip()
            body, j = parse_block(lines, i + 1)
            else_body = None
            if lines[j].startswith("} else {"):
                else_body, j = parse_block(lines, j + 1)
            stmts.append(("region", head, body, else_body))
            i = j + 1
            continue
        stmts.append(("op", ln))
        i += 1
    return stmts, i


class Exit(Exception):
    def __init__(self, kind, vals): self.kind, self.vals = kind, vals


class Evaluator:
    def __init__(self): self.stores = []

    def val(self, env, name):
        return env[name.strip()]

    def run_block(self, stmts, env):
        for st in stmts:
            if st[0] == "op":
                self.op(st[1], env)
            else:
                self.region(st, env)

    def op(self, ln, env):
        m = re.match(r"(%[\w:#]+(?:\s*,\s*%[\w]+)*)\s*=\s*(.*)", ln)
        lhs, rhs = (m.group(1), m.group(2)) if m else (None, ln)
        names = [n.strip().split(":")[0] for n in lhs.split(",")] if lhs else []
        word = rhs.split()[0]
        if word == "constant":
            c = re.match(r"constant <i(\d+): (-?\d+)>", rhs)
            w = int(c.group(1)); env[names[0]] = (w, to_u(int(c.group(2)), w)); return
        if word in ("addi", "subi", "muli"):
            a, b = [x.strip() for x in re.match(r"\w+ ([^:]*?)(?: overflow<[^>]*>)? :", rhs).group(1).split(",")]
            (w, x), (_, y) = self.val(env, a), self.val(env, b)
            r = {"addi": x + y, "subi": x - y, "muli": x * y}[word]
            fl = re.search(r"overflow<(\w+)>", rhs)
            if fl:
                rs = {"addi": to_s(x, w) + to_s(y, w), "subi": to_s(x, w) - to_s(y, w), "muli": to_s(x, w) * to_s(y, w)}[word]
                sw = not (-(1 << (w - 1)) <= rs < (1 << (w - 1)))
                uw = not (0 <= r < (1 << w))
                if (fl.group(1) in ("no_signed_wrap", "no_wrap") and sw) or (fl.group(1) in ("no_unsigned_wrap", "no_wrap") and uw):
                    raise RuntimeError("overflow-flag violation: deferred UB (MD-2)")
            env[names[0]] = (w, to_u(r, w)); return
        if word == "assume":
            v = re.match(r"assume [^,]*?(?:<[^>]*>)?, (%\w+)", rhs).group(1)
            env[names[0]] = self.val(env, v); return
        if word in ("andi", "ori", "xori"):
            a, b = [x.strip() for x in re.match(r"\w+ ([^:]*) :", rhs).group(1).split(",")]
            (w, x), (_, y) = self.val(env, a), self.val(env, b)
            env[names[0]] = (w, {"andi": x & y, "ori": x | y, "xori": x ^ y}[word]); return
        if word == "remi":
            mm = re.match(r"remi (%\w+), (%\w+) (signed|unsigned)", rhs)
            (w, x), (_, y) = self.val(env, mm.group(1)), self.val(env, mm.group(2))
            if mm.group(3) == "signed":
                xa, ya = to_s(x, w), to_s(y, w)
                if ya == 0: raise RuntimeError("remi by zero: undefined behavior")
                r = abs(xa) % abs(ya); r = -r if xa < 0 else r
            else:
                if y == 0: raise RuntimeError("remi by zero: undefined behavior")
                r = x % y
            env[names[0]] = (w, to_u(r, w)); return
        if word in ("divi", "mini", "maxi"):
            mm = re.match(r"\w+ (%\w+), (%\w+) (signed|unsigned)(?: rounding<(\w+)>)? :", rhs)
            (w, x), (_, y) = self.val(env, mm.group(1)), self.val(env, mm.group(2))
            conv = to_s if mm.group(3) == "signed" else to_u
            xa, ya = conv(x, w), conv(y, w)
            if word == "mini": r = min(xa, ya)
            elif word == "maxi": r = max(xa, ya)
            else:
                if ya == 0: raise RuntimeError("divi by zero: undefined behavior")
                q, rem = abs(xa) // abs(ya), abs(xa) % abs(ya)
                neg = (xa < 0) != (ya < 0)
                mode = mm.group(4) or "zero"
                r = -q if neg else q
                if rem:
                    if mode == "positive_inf" and not neg: r += 1
                    if mode == "negative_inf" and neg: r -= 1
            env[names[0]] = (w, to_u(r, w)); return
        if word == "cmpi":
            mm = re.match(r"cmpi (\w+) (%\w+), (%\w+), (signed|unsigned)", rhs)
            (w, x), (_, y) = self.val(env, mm.group(2)), self.val(env, mm.group(3))
            conv = to_s if mm.group(4) == "signed" else to_u
            xa, ya = conv(x, w), conv(y, w)
            r = {"equal": xa == ya, "not_equal": xa != ya, "less_than": xa < ya,
                 "less_than_or_equal": xa <= ya, "greater_than": xa > ya,
                 "greater_than_or_equal": xa >= ya}[mm.group(1)]
            env[names[0]] = (1, int(r)); return
        if word == "select":
            c, a, b = [x.strip() for x in re.match(r"select ([^:]*) :", rhs).group(1).split(",")]
            env[names[0]] = self.val(env, a) if self.val(env, c)[1] else self.val(env, b); return
        if word in ("trunci", "exti"):
            mm = re.match(r"(\w+) (%\w+)(?: (signed|unsigned))?(?: overflow<\w+>)? : (tile<i\d+>) -> (tile<i\d+>)", rhs)
            w0, x = self.val(env, mm.group(2)); w1 = width(mm.group(5))
            if word == "exti" and mm.group(3) == "signed": x = to_s(x, w0)
            env[names[0]] = (w1, to_u(x, w1)); return
        if word == "store_ptr_tko":
            v = re.match(r"store_ptr_tko weak (%\w+), (%\w+)", rhs).group(2)
            w, x = self.val(env, v); self.stores.append(to_s(x, w))
            if names: env[names[0]] = ("token", 0)
            return
        if word in ("continue", "yield", "return"):
            ops = re.match(rf"{word}\s*([^:]*)", rhs).group(1).strip()
            vals = [self.val(env, o) for o in ops.split(",")] if ops else []
            raise Exit(word, vals)
        raise ValueError(f"unsupported op: {ln}")

    def region(self, st, env):
        _, head, body, else_body = st
        m = re.match(r"(?:(%[\w]+(?::\d+)?)\s*=\s*)?(.*)", head)
        res, h = m.group(1), m.group(2)
        if h.startswith("if "):
            c = re.match(r"if (%\w+)", h).group(1)
            blk = body if self.val(env, c)[1] else (else_body or [])
            vals = []
            try:
                self.run_block(blk, dict(env))
            except Exit as e:
                if e.kind != "yield": raise
                vals = e.vals
            self.bind(env, res, vals); return
        if h.startswith("for "):
            mm = re.match(r"for( unsigned)? (%\w+) in \((%\w+) to (%\w+), step (%\w+)\) : (tile<i\d+>)"
                          r"(?: iter_values\(([^)]*)\))?", h)
            uns, iv = bool(mm.group(1)), mm.group(2)
            w, lb = self.val(env, mm.group(3)); _, ub = self.val(env, mm.group(4)); _, st_ = self.val(env, mm.group(5))
            conv = to_u if uns else to_s
            iters = []
            if mm.group(7):
                for part in mm.group(7).split(","):
                    n, init = [x.strip() for x in part.split("=")]
                    iters.append((n, self.val(env, init)))
            carried = [v for _, v in iters]
            cur, trips = lb, 0
            while conv(cur, w) < conv(ub, w):
                local = dict(env); local[iv] = (w, cur)
                for (n, _), v in zip(iters, carried): local[n] = v
                try:
                    self.run_block(body, local)
                    raise RuntimeError("for body fell through without continue")
                except Exit as e:
                    if e.kind != "continue": raise
                    carried = e.vals
                nxt = to_u(cur + st_, w)
                if conv(nxt, w) <= conv(cur, w): raise RuntimeError("induction variable wrapped (MD-5: UB)")
                cur, trips = nxt, trips + 1
                if trips > 10**6: raise RuntimeError("trip limit")
            self.bind(env, res, carried); return
        if h.startswith("cuda_tile.module") or h.startswith("module") or h.startswith("entry"):
            if h.startswith("entry"):
                self.entry_params = re.findall(r"(%\w+): (tile<[^>]*>+)", h)
                for k, (n, ty) in enumerate(self.entry_params):
                    if n in env: continue
                    if "ptr" in ty: env[n] = ("ptr", 0)
            try:
                self.run_block(body, env)
            except Exit as e:
                if e.kind != "return": raise
            return
        raise ValueError(f"unsupported region: {head}")

    def bind(self, env, res, vals):
        if not res: return
        base = res.split(":")[0]
        if len(vals) == 1: env[base] = vals[0]
        for k, v in enumerate(vals): env[f"{base}#{k}"] = v


def main():
    path, args = sys.argv[1], sys.argv[2:]
    text = open(path).read()
    lines = [l.strip() for l in text.splitlines() if l.strip() and not l.strip().startswith("//")]
    stmts, _ = parse_block(lines + ["}"], 0)
    ev = Evaluator()
    params = re.findall(r"entry @\w+\(([^)]*)\)", text)[0]
    plist = [p.split(":")[0].strip() for p in params.split(",")]
    env = {}
    ints = [a for a in args]
    int_params = [p for p, ty in re.findall(r"(%\w+): (tile<[^,)]*)", params) if "ptr" not in ty]
    for p, a in zip(int_params, ints):
        ty = dict(re.findall(r"(%\w+): (tile<[^,)]*)", params))[p]
        w = width(ty + ">") if not ty.endswith(">") else width(ty)
        env[p] = (w, to_u(int(a.split("=")[-1]), w))
    ev.run_block(stmts, env)
    print("stored:", ev.stores)


if __name__ == "__main__":
    main()
