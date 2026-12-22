"""Random generator of UB-free CUDA Tile IR 13.5 kernels for differential testing.

Every generated program is free of undefined behavior by construction.
* Memory: reads come only from input buffer A (read-only, 64 x i32 per tile block). Each store
  writes a fresh, disjoint slot range of output buffer B, offset by the tile block id, so no two
  memory accesses conflict. Stores inside loops are token-chained through a loop-carried token, so
  successive iterations writing the same slot are ordered. Hence no data races.
* Arithmetic: wrapping ops carry no overflow flag, except ops whose operands are tagged "small"
  (values in [0, 255]) which may carry no_signed_wrap/no_unsigned_wrap/no_wrap. Division and remainder
  use nonzero constant divisors other than -1.
* Loops: bounds are constants, or kernel arguments clamped into a small window, so trip counts are
  bounded and induction variables never wrap. Steps are positive constants.
* assume predicates are true by construction (applied to andi-masked values).
Comparisons against kernel arguments and edge constants (INT32_MAX, INT32_MIN, -1, 0) make loop
splitting, if/select canonicalization, CSE and LICM all reachable.

A program is a tree of statements; `neutralize(path)` replaces a statement by constants of its result
types, which the minimizer uses.
"""
from __future__ import annotations

import copy
import random
from dataclasses import dataclass, field

I32_MAX, I32_MIN = 2**31 - 1, -2**31
EDGE = [0, 1, -1, 2, 3, 7, 8, 100, I32_MAX, I32_MIN, I32_MAX - 1, I32_MIN + 1]
SLOTS = 64   # B slots per tile block
TILE = 8


@dataclass
class Stmt:
    kind: str
    results: list            # [(name, type)]
    text: list               # lines (for leaf statements)
    body: list = field(default_factory=list)       # nested statements (for/if then)
    body2: list = field(default_factory=list)      # if else
    head: str = ""
    tail: str = ""
    tail2: str = ""
    post: list = field(default_factory=list)       # lines emitted after the region closes
    store_slots: int = 0


class Gen:
    def __init__(self, seed: int, size: int = 24):
        self.r = random.Random(seed)
        self.size = size
        self.n = 0
        self.slot = 0
        self.small = set()
        self.grid = self.r.choice([1, 1, 2])
        self.loop_depth = 0

    def fresh(self, base="v"):
        self.n += 1
        return f"%{base}{self.n}"

    # ------------------------------------------------------------ pools
    def pick(self, pool, ty):
        c = [v for v, t in pool if t == ty]
        return self.r.choice(c) if c else None

    def pick_new(self, block_pool, outer_pool, ty):
        """Prefer a value defined inside the branch, else any visible value of the type."""
        new = [x for x in block_pool if x not in outer_pool and x[1] == ty]
        return self.pick(new, ty) or self.pick(block_pool, ty) or self.pick(outer_pool, ty)

    def const_stmt(self, ty, val=None):
        name = self.fresh("c")
        if val is None:
            val = self.r.choice(EDGE) if ty.startswith("i32") or "xi32" in ty else self.r.choice([0, 1, -1, 5, 2**63 - 1, -2**63])
        if ty in ("tile<i1>",):
            val = self.r.choice([0, 1])
            return Stmt("const", [(name, ty)], [f"{name} = constant <i1: {'true' if val else 'false'}> : {ty}"])
        elem = "i64" if "i64" in ty else "i32"
        if elem == "i32":
            val = max(I32_MIN, min(I32_MAX, val))
        return Stmt("const", [(name, ty)], [f"{name} = constant <{elem}: {val}> : {ty}"])

    # ------------------------------------------------------------ leaf statements
    def leaf(self, pool, depth, in_loop_tok=None):
        r = self.r
        k = r.choices(["const", "bin", "minmax", "div", "cmp_select", "ext", "bcast", "dup", "mask_small",
                       "load", "load_view", "store", "assume"],
                      weights=[2, 6, 2, 2, 4, 1, 2, 2, 2, 2, 1, 2, 1])[0]
        si = "tile<i32>"
        ti = f"tile<{TILE}xi32>"
        if k == "const":
            return self.const_stmt(r.choice([si, si, ti]))
        if k in ("bin", "dup"):
            ty = r.choice([si, si, ti])
            a, b = self.pick(pool, ty), self.pick(pool, ty)
            if a is None or b is None:
                return self.const_stmt(ty)
            op = r.choice(["addi", "subi", "muli", "andi", "ori", "xori"])
            flag = ""
            if op in ("addi", "subi", "muli") and a in self.small and b in self.small and r.random() < 0.6:
                if op == "subi":
                    flag = " overflow<no_signed_wrap>"
                else:
                    flag = " overflow<" + r.choice(["no_signed_wrap", "no_unsigned_wrap", "no_wrap"]) + ">"
            names = [self.fresh()]
            lines = [f"{names[0]} = {op} {a}, {b}{flag} : {ty}"]
            if k == "dup":   # CSE fodder: the same expression twice, combined
                names.append(self.fresh())
                names.append(self.fresh())
                lines.append(f"{names[1]} = {op} {a}, {b}{flag} : {ty}")
                lines.append(f"{names[2]} = xori {names[0]}, {names[1]} : {ty}")
                return Stmt("leaf", [(names[2], ty), (names[0], ty)], lines)
            return Stmt("leaf", [(names[0], ty)], lines)
        if k == "minmax":
            ty = r.choice([si, ti])
            a, b = self.pick(pool, ty), self.pick(pool, ty)
            if a is None or b is None:
                return self.const_stmt(ty)
            n = self.fresh()
            return Stmt("leaf", [(n, ty)], [f"{n} = {r.choice(['mini', 'maxi'])} {a}, {b} {r.choice(['signed', 'unsigned'])} : {ty}"])
        if k == "div":
            ty = si
            a = self.pick(pool, ty)
            if a is None:
                return self.const_stmt(ty)
            c, n = self.fresh("c"), self.fresh()
            d = r.choice([1, 2, 3, 5, 7, 8, 16, -3, -8])
            sg = r.choice(["signed", "unsigned"])
            op = r.choice(["divi", "remi"])
            rnd = ""
            if op == "divi":
                rnd = r.choice(["", " rounding<positive_inf>"] + ([" rounding<negative_inf>"] if sg == "signed" else []))
            return Stmt("leaf", [(n, ty)], [f"{c} = constant <i32: {d}> : {ty}", f"{n} = {op} {a}, {c} {sg}{rnd} : {ty}"])
        if k == "cmp_select":
            ty = r.choice([si, ti])
            a, b = self.pick(pool, ty), self.pick(pool, ty)
            x, y = self.pick(pool, ty), self.pick(pool, ty)
            if None in (a, b, x, y):
                return self.const_stmt(ty)
            c, n = self.fresh("b"), self.fresh()
            bty = "tile<i1>" if ty == si else f"tile<{TILE}xi1>"
            pred = r.choice(["equal", "not_equal", "less_than", "less_than_or_equal", "greater_than", "greater_than_or_equal"])
            return Stmt("leaf", [(n, ty), (c, bty)], [f"{c} = cmpi {pred} {a}, {b}, {r.choice(['signed', 'unsigned'])} : {ty} -> {bty}",
                                                      f"{n} = select {c}, {x}, {y} : {bty}, {ty}"])
        if k == "ext":
            a = self.pick(pool, si)
            if a is None:
                return self.const_stmt(si)
            e, t2 = self.fresh(), self.fresh()
            sg = r.choice(["signed", "unsigned"])
            other = r.choice(["i64", "i16", "i8"])
            if other == "i64":
                return Stmt("leaf", [(t2, si)], [f"{e} = exti {a} {sg} : tile<i32> -> tile<i64>",
                                                 f"{t2} = trunci {e} : tile<i64> -> tile<i32>"])
            return Stmt("leaf", [(t2, si)], [f"{e} = trunci {a} : tile<i32> -> tile<{other}>",
                                             f"{t2} = exti {e} {sg} : tile<{other}> -> tile<i32>"])
        if k == "bcast":
            a = self.pick(pool, si)
            if a is None:
                return self.const_stmt(ti)
            rr, bb = self.fresh(), self.fresh()
            return Stmt("leaf", [(bb, ti)], [f"{rr} = reshape {a} : tile<i32> -> tile<1xi32>",
                                             f"{bb} = broadcast {rr} : tile<1xi32> -> tile<{TILE}xi32>"])
        if k == "mask_small":
            ty = r.choice([si, ti])
            a = self.pick(pool, ty)
            if a is None:
                return self.const_stmt(ty)
            c, n = self.fresh("c"), self.fresh()
            st = Stmt("leaf", [(n, ty)], [f"{c} = constant <i32: 255> : {ty}", f"{n} = andi {a}, {c} : {ty}"])
            self.small.add(n)
            return st
        if k == "assume":
            a = self.pick(pool, si)
            if a is None:
                return self.const_stmt(si)
            c, m, n = self.fresh("c"), self.fresh(), self.fresh()
            st = Stmt("leaf", [(n, si)], [f"{c} = constant <i32: 31> : {si}", f"{m} = andi {a}, {c} : {si}",
                                          f"{n} = assume bounded<0, 31>, {m} : {si}"])
            self.small.add(n)
            return st
        if k in ("load", "load_view"):
            a = self.pick(pool, si)
            if a is None:
                return self.const_stmt(ti)
            c31, base, bx = self.fresh("c"), self.fresh(), self.fresh()
            lines = [f"{c31} = constant <i32: {31 if k == 'load' else 7}> : {si}", f"{base} = andi {a}, {c31} : {si}"]
            if k == "load_view":
                tv, pv, v, t = self.fresh(), self.fresh(), self.fresh(), self.fresh("t")
                lines += [f"{tv} = make_tensor_view %A, shape = [64], strides = [1] : tensor_view<64xi32, strides=[1]>",
                          f"{pv} = make_partition_view {tv} : partition_view<tile=({TILE}), tensor_view<64xi32, strides=[1]>>",
                          f"{v}, {t} = load_view_tko weak {pv}[{base}] : partition_view<tile=({TILE}), tensor_view<64xi32, strides=[1]>>, tile<i32> -> tile<{TILE}xi32>, token"]
                return Stmt("leaf", [(v, ti)], lines)
            io, br, bb, off, pr, pb, p, v, t = [self.fresh() for _ in range(9)]
            lines += [f"{io} = iota : {ti}", f"{br} = reshape {base} : tile<i32> -> tile<1xi32>",
                      f"{bb} = broadcast {br} : tile<1xi32> -> {ti}", f"{off} = addi {io}, {bb} : {ti}",
                      f"{pr} = reshape %A : tile<ptr<i32>> -> tile<1xptr<i32>>",
                      f"{pb} = broadcast {pr} : tile<1xptr<i32>> -> tile<{TILE}xptr<i32>>",
                      f"{p} = offset {pb}, {off} : tile<{TILE}xptr<i32>>, {ti} -> tile<{TILE}xptr<i32>>"]
            mk = self.pick(pool, f"tile<{TILE}xi1>")
            if mk and r.random() < 0.5:
                pad = self.fresh("c")
                lines += [f"{pad} = constant <i32: {r.choice([0, -1, 7])}> : {ti}",
                          f"{v}, {t} = load_ptr_tko weak {p}, {mk}, {pad} : tile<{TILE}xptr<i32>>, tile<{TILE}xi1>, {ti} -> {ti}, token"]
            else:
                lines += [f"{v}, {t} = load_ptr_tko weak {p} : tile<{TILE}xptr<i32>> -> {ti}, token"]
            return Stmt("leaf", [(v, ti)], lines)
        if k == "store":
            if self.loop_depth and (in_loop_tok is None or self.loop_depth > 1):
                # a store inside a loop must be token-chained, otherwise iterations race
                return self.const_stmt(si)
            return self.store_stmt(pool, in_loop_tok)
        return self.const_stmt(si)

    def store_stmt(self, pool, tok=None, value=None):
        r = self.r
        si, ti = "tile<i32>", f"tile<{TILE}xi32>"
        ty = r.choice([si, ti]) if value is None else value[1]
        v = value[0] if value is not None else self.pick(pool, ty)
        if v is None:
            return self.const_stmt(si)
        width = 1 if ty == si else TILE
        if self.slot + width > SLOTS:
            return self.const_stmt(si)
        slot = self.slot
        self.slot += width
        bx, c64, boff, cs, off = [self.fresh() for _ in range(5)]
        lines = [f"{bx}, {self.fresh()}, {self.fresh()} = get_tile_block_id : tile<i32>",
                 f"{c64} = constant <i32: {SLOTS}> : {si}", f"{boff} = muli {bx}, {c64} : {si}",
                 f"{cs} = constant <i32: {slot}> : {si}", f"{off} = addi {boff}, {cs} : {si}"]
        tn = self.fresh("t")
        tokpart = f" token={tok}" if tok else ""
        if ty == si:
            p = self.fresh()
            lines += [f"{p} = offset %B, {off} : tile<ptr<i32>>, tile<i32> -> tile<ptr<i32>>",
                      f"{tn} = store_ptr_tko weak {p}, {v}{tokpart} : tile<ptr<i32>>, tile<i32> -> token"]
        else:
            io, br, bb, o2, pr, pb, p = [self.fresh() for _ in range(7)]
            lines += [f"{io} = iota : {ti}", f"{br} = reshape {off} : tile<i32> -> tile<1xi32>",
                      f"{bb} = broadcast {br} : tile<1xi32> -> {ti}", f"{o2} = addi {io}, {bb} : {ti}",
                      f"{pr} = reshape %B : tile<ptr<i32>> -> tile<1xptr<i32>>",
                      f"{pb} = broadcast {pr} : tile<1xptr<i32>> -> tile<{TILE}xptr<i32>>",
                      f"{p} = offset {pb}, {o2} : tile<{TILE}xptr<i32>>, {ti} -> tile<{TILE}xptr<i32>>"]
            mk = self.pick(pool, f"tile<{TILE}xi1>")
            if mk and r.random() < 0.4:
                lines += [f"{tn} = store_ptr_tko weak {p}, {v}, {mk}{tokpart} : tile<{TILE}xptr<i32>>, {ti}, tile<{TILE}xi1> -> token"]
            else:
                lines += [f"{tn} = store_ptr_tko weak {p}, {v}{tokpart} : tile<{TILE}xptr<i32>>, {ti} -> token"]
        return Stmt("store", [(tn, "token")], lines, store_slots=width)

    # ------------------------------------------------------------ region statements
    def block(self, pool, n, depth, tok=None):
        stmts = []
        pool = list(pool)
        for _ in range(n):
            s = self.stmt(pool, depth, tok)
            stmts.append(s)
            if s.kind == "store" and tok is not None:
                tok = s.results[0][0]
            pool += [x for x in s.results if x[1] != "token"]
        return stmts, pool, tok

    def stmt(self, pool, depth, tok=None):
        r = self.r
        if depth < 2 and r.random() < 0.22:
            return self.if_stmt(pool, depth)
        if depth < 2 and r.random() < 0.18:
            return self.for_stmt(pool, depth)
        return self.leaf(pool, depth, tok)

    def if_stmt(self, pool, depth):
        r = self.r
        si = "tile<i32>"
        a, b = self.pick(pool, si), self.pick(pool, si)
        if a is None or b is None:
            return self.const_stmt(si)
        c = self.fresh("b")
        pred = r.choice(["less_than", "greater_than", "equal", "less_than_or_equal", "greater_than_or_equal"])
        cond = f"{c} = cmpi {pred} {a}, {b}, {r.choice(['signed', 'unsigned'])} : tile<i32> -> tile<i1>"
        res = self.fresh("r")
        trivial = r.random() < 0.35
        if trivial:
            x, y = self.pick(pool, si), self.pick(pool, si)
            then, else_ = [], []
            ya, yb = x, y
        else:
            then, tp, _ = self.block(pool, r.randint(1, 3), depth + 1)
            else_, ep, _ = self.block(pool, r.randint(0, 2), depth + 1)
            ya = self.pick_new(tp, pool, si)
            yb = self.pick_new(ep, pool, si)
        st = Stmt("if", [(res, si)], [cond], then, else_,
                  head=f"{res} = if {c} -> (tile<i32>) {{", tail=f"yield {ya} : tile<i32>", tail2=f"yield {yb} : tile<i32>")
        return st

    def for_stmt(self, pool, depth):
        r = self.r
        unsigned = r.random() < 0.3
        ty = r.choice(["tile<i32>", "tile<i32>", "tile<i64>"])
        elem = ty[5:-1]
        lines = []
        lb_v = r.choice([0, 1, 2, 3]) if unsigned else r.choice([-2, 0, 1, 3])
        step = r.choice([1, 1, 2, 3, 4, 6])
        trips = r.randint(0, 6)
        ub_v = lb_v + trips * step + r.randint(0, step - 1)
        lb, ub, st = self.fresh("c"), self.fresh("c"), self.fresh("c")
        lines += [f"{lb} = constant <{elem}: {lb_v}> : {ty}", f"{st} = constant <{elem}: {step}> : {ty}"]
        param = self.pick(pool, "tile<i32>")
        if param and elem == "i32" and r.random() < 0.5:
            # dynamic upper bound clamped into [lb, lb + 6 * step]
            lo, hi = self.fresh("c"), self.fresh("c")
            m1, m2 = self.fresh(), self.fresh()
            lines += [f"{lo} = constant <i32: {lb_v}> : {ty}", f"{hi} = constant <i32: {lb_v + 6 * step}> : {ty}",
                      f"{m1} = maxi {param}, {lo} {'unsigned' if unsigned else 'signed'} : {ty}",
                      f"{ub} = mini {m1}, {hi} {'unsigned' if unsigned else 'signed'} : {ty}"]
        else:
            lines += [f"{ub} = constant <{elem}: {ub_v}> : {ty}"]
        iv = self.fresh("iv")
        acc_init = self.pick(pool, "tile<i32>")
        if acc_init is None:
            return self.const_stmt("tile<i32>")
        acc, tk, tok0 = self.fresh("acc"), self.fresh("tk"), self.fresh("t")
        lines.append(f"{tok0} = make_token : token")
        res = self.fresh("r")
        # body: comparisons of iv against pool values and edge constants feed an if (loop-split fodder)
        ivi = iv
        body = []
        inner_pool = list(pool) + [(acc, "tile<i32>")]
        self.loop_depth += 1
        if elem == "i64":
            ivt = self.fresh()
            body.append(Stmt("leaf", [(ivt, "tile<i32>")], [f"{ivt} = trunci {iv} : tile<i64> -> tile<i32>"]))
            inner_pool.append((ivt, "tile<i32>"))
            ivi = ivt
        else:
            inner_pool.append((iv, "tile<i32>"))
        if r.random() < 0.7:
            cmp_against = self.pick(pool, "tile<i32>") if (elem == "i32" and r.random() < 0.6) else None
            cl = []
            if cmp_against is None:
                cv = self.fresh("c")
                edge = r.choice([I32_MAX, I32_MIN, -1, 0, lb_v, ub_v, ub_v - 1, 2]) if elem == "i32" else r.choice([2**63 - 1, -1, 0, 2])
                cl.append(f"{cv} = constant <{elem}: {edge}> : {ty}")
                cmp_against = cv
            cb = self.fresh("b")
            pred = r.choice(["less_than", "less_than_or_equal", "greater_than", "greater_than_or_equal"])
            cl.append(f"{cb} = cmpi {pred} {iv}, {cmp_against}, {'unsigned' if unsigned else 'signed'} : {ty} -> tile<i1>")
            body.append(Stmt("leaf", [], cl))
            thn, tp, _ = self.block(inner_pool, r.randint(1, 2), depth + 1)
            els, ep, _ = self.block(inner_pool, r.randint(1, 2), depth + 1)
            ya = self.pick_new(tp, inner_pool, "tile<i32>")
            yb = self.pick_new(ep, inner_pool, "tile<i32>")
            ir = self.fresh("r")
            body.append(Stmt("if", [(ir, "tile<i32>")], [], thn, els, head=f"{ir} = if {cb} -> (tile<i32>) {{",
                             tail=f"yield {ya} : tile<i32>", tail2=f"yield {yb} : tile<i32>"))
            inner_pool.append((ir, "tile<i32>"))
        more, inner_pool, tk_out = self.block(inner_pool, r.randint(1, 3), depth + 1, tok=tk)
        body += more
        self.loop_depth -= 1
        nacc = self.fresh()
        upd = self.pick(inner_pool, "tile<i32>")
        body.append(Stmt("leaf", [(nacc, "tile<i32>")], [f"{nacc} = addi {acc}, {upd} : tile<i32>"]))
        fl = "for unsigned" if unsigned else "for"
        head = (f"{res}:2 = {fl} {iv} in ({lb} to {ub}, step {st}) : {ty} "
                f"iter_values({acc} = {acc_init}, {tk} = {tok0}) -> (tile<i32>, token) {{")
        alias = self.fresh("r")
        st_ = Stmt("for", [(alias, "tile<i32>")], lines, body, [], head=head,
                   tail=f"continue {nacc}, {tk_out} : tile<i32>, token",
                   post=[f"{alias} = ori {res}#0, {res}#0 : tile<i32>"])
        return st_

    # ------------------------------------------------------------ program
    def program(self):
        pool = [("%s0", "tile<i32>"), ("%s1", "tile<i32>"), ("%s2", "tile<i32>"), ("%s3", "tile<i32>")]
        stmts, pool, _ = self.block(pool, self.size, 0)
        # store a few live values at the end so results are observable
        live = [p for p in pool if p[1] in ("tile<i32>", f"tile<{TILE}xi32>")]
        self.r.shuffle(live)
        for v in live[:6]:
            stmts.append(self.store_stmt(pool, value=v))
        return Program(stmts, self.grid)


@dataclass
class Program:
    stmts: list
    grid: int

    def render(self, name="fuzz"):
        out = [f"cuda_tile.module @{name} {{",
               "  entry @kernel(%A: tile<ptr<i32>>, %B: tile<ptr<i32>>, %s0: tile<i32>, %s1: tile<i32>, %s2: tile<i32>, %s3: tile<i32>) {"]

        def emit(stmts, ind):
            for s in stmts:
                pad = "  " * ind
                for l in s.text:
                    out.append(pad + l)
                if s.kind == "if":
                    out.append(pad + s.head)
                    emit(s.body, ind + 1)
                    out.append(pad + "  " + s.tail)
                    out.append(pad + "} else {")
                    emit(s.body2, ind + 1)
                    out.append(pad + "  " + s.tail2)
                    out.append(pad + "}")
                elif s.kind == "for":
                    out.append(pad + s.head)
                    emit(s.body, ind + 1)
                    out.append(pad + "  " + s.tail)
                    out.append(pad + "}")
                for l in s.post:
                    out.append(pad + l)

        emit(self.stmts, 2)
        out += ["    return", "  }", "}"]
        return "\n".join(out) + "\n"

    def paths(self):
        """All statement paths, outermost first."""
        res = []

        def walk(stmts, pre):
            for i, s in enumerate(stmts):
                res.append(pre + (i,))
                if s.kind in ("if", "for"):
                    walk(s.body, pre + (i, "b"))
                    walk(s.body2, pre + (i, "e"))
        walk(self.stmts, ())
        return res

    def neutralize(self, path):
        """Copy with the statement at `path` replaced by constants for its results (tokens -> make_token)."""
        p = copy.deepcopy(self)
        stmts = p.stmts
        for step in path[:-1]:
            if step == "b":
                stmts = cur.body
            elif step == "e":
                stmts = cur.body2
            else:
                cur = stmts[step]
        s = stmts[path[-1]]
        if s.kind == "const" or (s.kind == "leaf" and not s.results):
            return None
        lines = []
        for n, t in s.results:
            base = n.split("#")[0]
            if t == "token":
                lines.append(f"{n} = make_token : token")
            elif t == "tile<i1>":
                lines.append(f"{n} = constant <i1: false> : {t}")
            else:
                lines.append(f"{n} = constant <i32: 0> : {t}")
        stmts[path[-1]] = Stmt("const", s.results, lines)
        return p

    def size(self):
        return len(self.paths())

    def _locate(self, path):
        stmts, cur = self.stmts, None
        for step in path[:-1]:
            if step == "b":
                stmts = cur.body
            elif step == "e":
                stmts = cur.body2
            else:
                cur = stmts[step]
        return stmts

    def drop(self, path):
        """Copy with the statement at `path` deleted, if none of its results is used elsewhere."""
        p = copy.deepcopy(self)
        stmts = p._locate(path)
        s = stmts[path[-1]]
        del stmts[path[-1]]
        text = p.render()
        import re as _re
        for n, _ in s.results:
            base = n.split("#")[0]
            if _re.search(_re.escape(base) + r"(?![\w])", text):
                return None
        for l in s.text + s.post:
            for d in _re.findall(r"(%[\w]+)(?:, %[\w]+)*\s*=", l):
                if _re.search(_re.escape(d) + r"(?![\w#])", text):
                    return None
        return p

    def line_count(self):
        return len(self.render().splitlines())


def launch_for(seed: int, grid: int):
    """Inputs: A (64 x grid i32, read-only, edge-biased values), B zero, and four scalars."""
    r = random.Random(seed * 7919 + 1)
    a = [r.choice(EDGE + [r.randint(-1000, 1000) for _ in range(4)]) for _ in range(64 * grid)]
    scalars = [r.choice(EDGE + [r.randint(-50, 50)]) for _ in range(4)]
    return dict(A=a, B=[0] * (SLOTS * grid), scalars=scalars, grid=grid)
