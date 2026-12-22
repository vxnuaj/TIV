"""A reference lowering from Triton TTIR to CUDA Tile IR (generic form).

This is TIV's meaning of a TTIR kernel, written independently of NVIDIA's TritonToCudaTile
pass. NVIDIA's lowering of the same kernel is VERIFIED when TIV's checker certifies that it
refines this reference (`tiv verify --before REF --after NVIDIA`).

Choices that fix TTIR's meaning, each recorded as a modeling decision (MD-31):
  * Memory order: by default the reference keeps Triton's program order between memory operations
    on the same pointer value (a store after a load of the same pointers, as in in-place kernels)
    and leaves the rest unordered (Tile IR's model); the certificate's safety check proves the
    result race-free on the contract, so the omitted program order cannot change it. Inside loops
    no tokens are threaded. `--tokens=none` drops all tokens; `--tokens=po` orders every tt.load
    and tt.store after the previous one by a token chain, threaded through scf.for.
  * tt.reduce has no identity in TTIR; Tile IR's reduce needs one. We use the operation's identity
    (+0.0 for addf, 1.0 for mulf, -inf for maxnumf/maximumf, +inf for minnumf, 0 for addi, ...).
    This differs from TTIR only when every element is -0.0 under addf.
  * tt.divisibility argument hints are assumptions (Tile IR `assume div_by<k>`), as in Triton,
    which specializes kernels on them.
  * Integer arithmetic has no overflow flags (it wraps), as in Triton.

Usage:  python3 scripts/ttir_ref.py KERNEL.ttir OUT.generic.mlir [--tokens=po]
"""
import re
import sys


class Unsupported(Exception):
    pass


# ---------------------------------------------------------------- lexing helpers

def strip_locs(text):
    out, i = [], 0
    while True:
        j = text.find(" loc(", i)
        if j < 0:
            out.append(text[i:])
            break
        out.append(text[i:j])
        k, depth = j + 5, 1
        while depth:
            depth += {"(": 1, ")": -1}.get(text[k], 0)
            k += 1
        i = k
    return "".join(out)


def split_top(s, sep=","):
    """Split at top-level separators (outside <>, (), [], {})."""
    parts, depth, cur = [], 0, ""
    for ch in s:
        if ch in "<([{":
            depth += 1
        elif ch in ">)]}":
            depth -= 1
        if ch == sep and depth == 0:
            parts.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        parts.append(cur.strip())
    return parts


# ---------------------------------------------------------------- types

ELEM = {"i1", "i8", "i16", "i32", "i64", "f16", "bf16", "f32", "f64"}


def ttype(t):
    """TTIR type -> (shape, elem) with elem possibly 'ptr<f32>'."""
    t = t.strip()
    m = re.fullmatch(r"tensor<(.*)>", t)
    if m:
        body = m.group(1)
        dims = []
        while True:
            mm = re.match(r"(\d+)x", body)
            if not mm:
                break
            dims.append(int(mm.group(1)))
            body = body[mm.end():]
        return dims, elem(body)
    return [], elem(t)


def elem(e):
    e = e.strip()
    m = re.fullmatch(r"!tt\.ptr<(\w+)>", e)
    if m:
        return f"ptr<{m.group(1)}>"
    if e in ELEM:
        return e
    raise Unsupported(f"type {e}")


def tile(shape, el):
    return "!cuda_tile.tile<" + "".join(f"{d}x" for d in shape) + el + ">"


# ---------------------------------------------------------------- emitter

class Emit:
    def __init__(self):
        self.n = 0
        self.lines = []
        self.ind = 6

    def fresh(self):
        self.n += 1
        return f"%v{self.n}"

    def op(self, name, args, ins, outs, props=None, res=None, nres=1):
        r = res if res is not None else (self.fresh() if outs else None)
        p = f" <{{{props}}}>" if props else ""
        outt = outs[0] if len(outs) == 1 else "(" + ", ".join(outs) + ")"
        lhs = (f"{r}:{nres} = " if nres > 1 else f"{r} = ") if r else ""
        self.lines.append(" " * self.ind + f'{lhs}"cuda_tile.{name}"({", ".join(args)}){p} : ({", ".join(ins)}) -> {outt if outs else "()"}')
        return r


class Lower:
    tokens = "same"  # "same": program order between operations on the same pointer value; "none"; "po"

    def __init__(self, text):
        self.text = strip_locs(text)
        self.e = Emit()
        self.env = {}     # TTIR name -> (tile-ir value, shape, elem)
        self.tok = None   # current token in program order
        self.ptok = {}    # pointer value -> token of the last memory operation on it ("same" mode)
        # Floating-point contraction (Triton's default, enable_fp_fusion=True): an arith.mulf whose only
        # use is an arith.addf becomes one fma with it.
        self.pending_mul = {}
        self.fusable = set()
        body = [l.strip() for l in self.text.splitlines()]
        defs = {}
        for l in body:
            m = re.match(r"(%[\w.#]+) = arith\.mulf\b", l)
            if m:
                defs[m.group(1)] = True
        for name in defs:
            uses = [l for l in body if re.search(re.escape(name) + r"(?![\w.#])", l) and not l.startswith(name + " =")]
            if len(uses) == 1 and re.match(r"%[\w.#]+ = arith\.addf\b", uses[0]):
                self.fusable.add(name)

    def val(self, name):
        if name not in self.env:
            raise Unsupported(f"unknown value {name}")
        return self.env[name]

    def bind(self, name, v, shape, el):
        self.env[name] = (v, shape, el)

    # ---- pieces
    def splat(self, v, shape, el, to_shape):
        e = self.e
        if shape == to_shape:
            return v
        if shape:
            return e.op("broadcast", [v], [tile(shape, el)], [tile(to_shape, el)])
        r = e.op("reshape", [v], [tile([], el)], [tile([1] * len(to_shape), el)])
        return e.op("broadcast", [r], [tile([1] * len(to_shape), el)], [tile(to_shape, el)])

    def mem_token_in(self):
        if self.tok is None:
            self.tok = self.e.op("make_token", [], [], ["!cuda_tile.token"])
        return self.tok

    # ---- one operation line
    def line(self, ln, lines, idx):
        ln = ln.strip()
        if not ln or ln.startswith("^") or ln == "}":
            return idx + 1
        m = re.match(r"(?:(%[\w.#]+)(?::(\d+))? = )?(\"?[\w.]+\"?)\s*(.*)$", ln)
        if not m:
            raise Unsupported(f"line {ln[:80]}")
        res, nres, opn, rest = m.group(1), m.group(2), m.group(3).strip('"'), m.group(4)
        h = getattr(self, "op_" + opn.replace(".", "_"), None)
        if h is None:
            raise Unsupported(f"op {opn}")
        return h(res, rest, lines, idx)

    def body(self, lines, idx, end_marks=("}",)):
        while idx < len(lines):
            s = lines[idx].strip()
            if s.startswith("})") or s == "}" or s.startswith("} {"):
                return idx
            idx = self.line(lines[idx], lines, idx)
        return idx

    # ---- arith
    def binop(self, res, rest, tname, props=None):
        a, b = [x.strip() for x in rest.split(":")[0].split(",")[:2]]
        sh, el = ttype(rest.split(":")[-1])
        va, vb = self.val(a)[0], self.val(b)[0]
        r = self.e.op(tname, [va, vb], [tile(sh, el)] * 2, [tile(sh, el)], props)
        self.bind(res, r, sh, el)

    def _bin(name, tname, props=None):
        def f(self, res, rest, lines, idx):
            self.binop(res, rest, tname, props)
            return idx + 1
        return f

    OV = "overflow = #cuda_tile.overflow<none>"
    RN = "rounding_mode = #cuda_tile.rounding<nearest_even>"
    SS = "signedness = #cuda_tile.signedness<signed>"
    op_arith_addi = _bin("addi", "addi", OV)
    op_arith_subi = _bin("subi", "subi", OV)
    op_arith_muli = _bin("muli", "muli", OV)
    op_arith_andi = _bin("andi", "andi")
    op_arith_ori = _bin("ori", "ori")
    op_arith_xori = _bin("xori", "xori")
    def op_arith_addf(self, res, rest, lines, idx):
        a, b = [x.strip() for x in rest.split(":")[0].split(",")[:2]]
        sh, el = ttype(rest.split(":")[-1])
        for m_, other in ((a, b), (b, a)):
            if m_ in self.pending_mul:
                x, y = self.pending_mul.pop(m_)
                if other in self.pending_mul:  # both operands are products: the other one stays a mulf
                    ox, oy = self.pending_mul.pop(other)
                    osh, oel = ttype(rest.split(":")[-1])
                    self.bind(other, self.e.op("mulf", [self.val(ox)[0], self.val(oy)[0]], [tile(osh, oel)] * 2,
                                               [tile(osh, oel)], self.RN), osh, oel)
                r = self.e.op("fma", [self.val(x)[0], self.val(y)[0], self.val(other)[0]], [tile(sh, el)] * 3, [tile(sh, el)], self.RN)
                self.bind(res, r, sh, el)
                return idx + 1
        self.binop(res, rest, "addf", self.RN)
        return idx + 1

    def op_arith_mulf(self, res, rest, lines, idx):
        a, b = [x.strip() for x in rest.split(":")[0].split(",")[:2]]
        if res in self.fusable:
            self.pending_mul[res] = (a, b)  # emitted as part of the fma at its single use
            return idx + 1
        self.binop(res, rest, "mulf", self.RN)
        return idx + 1
    op_arith_subf = _bin("subf", "subf", RN)
    # Triton's `/` on floats is the full-range approximate division (its PTX path emits div.full.f32;
    # exact division is tl.math.div_rn), which Tile IR spells rounding<full>.
    op_arith_divf = _bin("divf", "divf", "rounding_mode = #cuda_tile.rounding<full>")
    op_arith_maxnumf = _bin("maxnumf", "maxf")
    op_arith_minnumf = _bin("minnumf", "minf")
    op_arith_divsi = _bin("divsi", "divi", "rounding = #cuda_tile.rounding<zero>, " + SS)
    op_arith_remsi = _bin("remsi", "remi", SS)
    op_arith_minsi = _bin("minsi", "mini", SS)
    op_arith_maxsi = _bin("maxsi", "maxi", SS)

    def op_arith_cmpi(self, res, rest, lines, idx):
        pred, a, b = [x.strip() for x in rest.split(":")[0].split(",")]
        sh, el = ttype(rest.split(":")[-1])
        P = {"slt": ("less_than", "signed"), "sle": ("less_than_or_equal", "signed"), "sgt": ("greater_than", "signed"),
             "sge": ("greater_than_or_equal", "signed"), "eq": ("equal", "signed"), "ne": ("not_equal", "signed"),
             "ult": ("less_than", "unsigned"), "ule": ("less_than_or_equal", "unsigned"),
             "ugt": ("greater_than", "unsigned"), "uge": ("greater_than_or_equal", "unsigned")}[pred]
        r = self.e.op("cmpi", [self.val(a)[0], self.val(b)[0]], [tile(sh, el)] * 2, [tile(sh, "i1")],
                      f"comparison_predicate = #cuda_tile.comparison_predicate<{P[0]}>, signedness = #cuda_tile.signedness<{P[1]}>")
        self.bind(res, r, sh, "i1")
        return idx + 1

    def conv(self, res, rest, tname, props):
        m = re.match(r"(%[\w.#]+)\s*:\s*(.+?)\s+to\s+(.+)$", rest)
        a, t1, t2 = m.group(1), m.group(2), m.group(3)
        s1, e1 = ttype(t1)
        s2, e2 = ttype(t2)
        r = self.e.op(tname, [self.val(a)[0]], [tile(s1, e1)], [tile(s2, e2)], props)
        self.bind(res, r, s2, e2)

    def op_arith_extsi(self, res, rest, lines, idx):
        self.conv(res, rest, "exti", self.SS); return idx + 1

    def op_arith_sitofp(self, res, rest, lines, idx):
        self.conv(res, rest, "itof", self.RN + ", " + self.SS); return idx + 1

    def op_arith_truncf(self, res, rest, lines, idx):
        self.conv(res, rest, "ftof", self.RN); return idx + 1

    def op_arith_extf(self, res, rest, lines, idx):
        self.conv(res, rest, "ftof", self.RN); return idx + 1

    def op_arith_select(self, res, rest, lines, idx):
        c, a, b = [x.strip() for x in rest.split(":")[0].split(",")]
        tys = split_top(rest.split(":", 1)[1])
        sh, el = ttype(tys[-1])
        sc, ec = ttype(tys[0]) if len(tys) > 1 else (sh, "i1")
        vc = self.val(c)
        cv = vc[0] if vc[1] == sh else self.splat(vc[0], vc[1], "i1", sh)
        r = self.e.op("select", [cv, self.val(a)[0], self.val(b)[0]], [tile(sh, "i1"), tile(sh, el), tile(sh, el)], [tile(sh, el)])
        self.bind(res, r, sh, el)
        return idx + 1

    def op_arith_constant(self, res, rest, lines, idx):
        m = re.match(r"dense<(.+?)>\s*:\s*(.+)$", rest)
        if m:
            v, t = m.group(1), m.group(2)
        else:
            v, t = [x.strip() for x in rest.split(":")]
        sh, el = ttype(t)
        if v in ("true", "false"):
            v = {"true": "true", "false": "false"}[v]
        r = self.e.op("constant", [], [], [tile(sh, el)], f"value = dense<{v}> : {tile(sh, el)}")
        self.bind(res, r, sh, el)
        return idx + 1

    # ---- math / extern
    def unary(self, res, rest, tname, props=None):
        a = rest.split(":")[0].strip()
        sh, el = ttype(rest.split(":")[-1].split("->")[-1])
        r = self.e.op(tname, [self.val(a)[0]], [tile(sh, el)], [tile(sh, el)], props)
        self.bind(res, r, sh, el)

    def op_math_exp(self, res, rest, lines, idx):
        self.unary(res, rest, "exp", "rounding_mode = #cuda_tile.rounding<full>"); return idx + 1

    def op_math_exp2(self, res, rest, lines, idx):
        self.unary(res, rest, "exp2", "rounding_mode = #cuda_tile.rounding<full>"); return idx + 1

    def op_math_sqrt(self, res, rest, lines, idx):
        self.unary(res, rest, "sqrt", self.RN); return idx + 1

    def op_tt_extern_elementwise(self, res, rest, lines, idx):
        sym = re.search(r'symbol = "(\w+)"', rest).group(1)
        a = rest.split("{")[0].strip()
        sh, el = ttype(rest.split("->")[-1])
        name = {"__nv_rsqrtf": ("rsqrt", None), "__nv_tanhf": ("tanh", "rounding_mode = #cuda_tile.rounding<full>"),
                "__nv_expf": ("exp", "rounding_mode = #cuda_tile.rounding<full>"),
                "__nv_sqrtf": ("sqrt", self.RN)}.get(sym)
        if name is None:
            raise Unsupported(f"extern {sym}")
        r = self.e.op(name[0], [self.val(a)[0]], [tile(sh, el)], [tile(sh, el)], name[1])
        self.bind(res, r, sh, el)
        return idx + 1

    # ---- triton
    def op_tt_get_program_id(self, res, rest, lines, idx):
        ax = "xyz".index(rest.split(":")[0].strip())
        b = self.e.op("get_tile_block_id", [], [], [tile([], "i32")] * 3, nres=3)
        self.bind(res, f"{b}#{ax}", [], "i32")
        return idx + 1

    def op_tt_get_num_programs(self, res, rest, lines, idx):
        ax = "xyz".index(rest.split(":")[0].strip())
        b = self.e.op("get_num_tile_blocks", [], [], [tile([], "i32")] * 3, nres=3)
        self.bind(res, f"{b}#{ax}", [], "i32")
        return idx + 1

    def op_tt_make_range(self, res, rest, lines, idx):
        start = int(re.search(r"start = (-?\d+)", rest).group(1))
        sh, el = ttype(rest.split(":")[-1])
        r = self.e.op("iota", [], [], [tile(sh, el)])
        if start:
            c = self.e.op("constant", [], [], [tile(sh, el)], f"value = dense<{start}> : {tile(sh, el)}")
            r = self.e.op("addi", [r, c], [tile(sh, el)] * 2, [tile(sh, el)], self.OV)
        self.bind(res, r, sh, el)
        return idx + 1

    def op_tt_splat(self, res, rest, lines, idx):
        a = rest.split(":")[0].strip()
        sh, el = ttype(rest.split("->")[-1])
        v = self.val(a)
        self.bind(res, self.splat(v[0], v[1], v[2], sh), sh, el)
        return idx + 1

    def op_tt_broadcast(self, res, rest, lines, idx):
        a = rest.split(":")[0].strip()
        sh, el = ttype(rest.split("->")[-1])
        v = self.val(a)
        self.bind(res, self.splat(v[0], v[1], v[2], sh), sh, el)
        return idx + 1

    def op_tt_expand_dims(self, res, rest, lines, idx):
        a = rest.split("{")[0].strip()
        sh, el = ttype(rest.split("->")[-1])
        v = self.val(a)
        r = self.e.op("reshape", [v[0]], [tile(v[1], v[2])], [tile(sh, el)])
        self.bind(res, r, sh, el)
        return idx + 1

    def op_tt_addptr(self, res, rest, lines, idx):
        a, b = [x.strip() for x in rest.split(":")[0].split(",")]
        tys = split_top(rest.split(":", 1)[1])
        sh, el = ttype(tys[0])
        so, eo = ttype(tys[1])
        r = self.e.op("offset", [self.val(a)[0], self.val(b)[0]], [tile(sh, el), tile(so, eo)], [tile(sh, el)])
        self.bind(res, r, sh, el)
        return idx + 1

    def op_tt_load(self, res, rest, lines, idx):
        ops = [x.strip() for x in rest.split(":")[0].split(",")]
        ops = [o for o in ops if o.startswith("%")]
        sh, el = ttype(rest.split(":")[-1])
        pe = el
        de = el[4:-1]
        args = [self.val(ops[0])[0]]
        ins = [tile(sh, pe)]
        seg = [1, 0, 0, 1]
        if len(ops) > 1:
            args.append(self.val(ops[1])[0]); ins.append(tile(sh, "i1")); seg[1] = 1
        if len(ops) > 2:
            args.append(self.val(ops[2])[0]); ins.append(tile(sh, de)); seg[2] = 1
        pkey = self.val(ops[0])[0]
        if self.tokens == "po":
            args.append(self.mem_token_in()); ins.append("!cuda_tile.token")
        elif self.tokens == "same" and pkey in self.ptok:
            args.append(self.ptok[pkey]); ins.append("!cuda_tile.token")
        else:
            seg[3] = 0
        r = self.e.op("load_ptr_tko", args, ins, [tile(sh, de), "!cuda_tile.token"],
                      f"memory_ordering_semantics = 0 : i32, operandSegmentSizes = array<i32: {seg[0]}, {seg[1]}, {seg[2]}, {seg[3]}>", nres=2)
        if self.tokens == "po":
            self.tok = f"{r}#1"
        elif self.tokens == "same" and not self.in_loop:
            self.ptok[pkey] = f"{r}#1"
        self.bind(res, f"{r}#0", sh, de)
        return idx + 1

    def op_tt_store(self, res, rest, lines, idx):
        ops = [x.strip() for x in rest.split(":")[0].split(",")]
        sh, el = ttype(rest.split(":")[-1])
        de = el[4:-1]
        args = [self.val(ops[0])[0], self.val(ops[1])[0]]
        ins = [tile(sh, el), tile(sh, de)]
        seg = [1, 1, 0, 1]
        if len(ops) > 2:
            args.append(self.val(ops[2])[0]); ins.append(tile(sh, "i1")); seg[2] = 1
        pkey = self.val(ops[0])[0]
        if self.tokens == "po":
            args.append(self.mem_token_in()); ins.append("!cuda_tile.token")
        elif self.tokens == "same" and pkey in self.ptok:
            args.append(self.ptok[pkey]); ins.append("!cuda_tile.token")
        else:
            seg[3] = 0
        r = self.e.op("store_ptr_tko", args, ins, ["!cuda_tile.token"],
                      f"memory_ordering_semantics = 0 : i32, operandSegmentSizes = array<i32: {seg[0]}, {seg[1]}, {seg[2]}, {seg[3]}>")
        if self.tokens == "po":
            self.tok = r
        elif self.tokens == "same" and not self.in_loop:
            self.ptok[pkey] = r
        return idx + 1

    def op_tt_dot(self, res, rest, lines, idx):
        ops = [x.strip() for x in rest.split(":")[0].split(",")]
        tys = split_top(rest.split(":", 1)[1].replace("->", ",").replace(" * ", ","))
        (sa, ea), (sb, eb), (sc, ec) = ttype(tys[0]), ttype(tys[1]), ttype(tys[-1])
        r = self.e.op("mmaf", [self.val(o)[0] for o in ops[:3]], [tile(sa, ea), tile(sb, eb), tile(sc, ec)], [tile(sc, ec)])
        self.bind(res, r, sc, ec)
        return idx + 1

    def op_tt_return(self, res, rest, lines, idx):
        self.e.op("return", [], [], [])
        return idx + 1

    def op_tt_reduce_return(self, res, rest, lines, idx):
        a = rest.split(":")[0].strip()
        v = self.val(a)
        self.e.op("yield", [v[0]], [tile(v[1], v[2])], [])
        return idx + 1

    def op_scf_yield(self, res, rest, lines, idx):
        names = [x.strip() for x in rest.split(":")[0].split(",") if x.strip()]
        vals = [self.val(n) for n in names]
        args, ins = [v[0] for v in vals], [tile(v[1], v[2]) for v in vals]
        if self.loop_tok is not None:
            args.append(self.tok); ins.append("!cuda_tile.token")
        self.e.op("continue", args, ins, [])
        return idx + 1

    loop_tok = None
    in_loop = False

    def op_tt_reduce(self, res, rest, lines, idx):
        m = re.match(r"\((%[\w.#]+)\)\s*<\{axis = (\d+) : i32\}>", rest)
        a, axis = m.group(1), int(m.group(2))
        v = self.val(a)
        # the combiner: the next lines are ^bb0(%x: T, %y: T):, one op, tt.reduce.return
        hdr = lines[idx + 1].strip()
        bargs = re.findall(r"(%[\w.#]+): (\w+)", hdr)
        comb = lines[idx + 2].strip()
        cm = re.match(r"(%[\w.#]+) = ([\w.]+) ", comb)
        cname = cm.group(2)
        ident = {"arith.addf": "0.000000e+00", "arith.mulf": "1.000000e+00", "arith.maxnumf": "0xFF800000",
                 "arith.maximumf": "0xFF800000", "arith.minnumf": "0x7F800000", "arith.addi": "0"}.get(cname)
        if ident is None:
            raise Unsupported(f"reduce combiner {cname}")
        el = v[2]
        out_sh = v[1][:axis] + v[1][axis + 1:]
        r = self.e.fresh()
        self.e.lines.append(" " * self.e.ind + f'{r} = "cuda_tile.reduce"({v[0]}) <{{dim = {axis} : i32, identities = [{ident} : {el}]}}> ({{')
        x, y = self.e.fresh(), self.e.fresh()
        self.e.lines.append(" " * self.e.ind + f"^bb0({x}: {tile([], el)}, {y}: {tile([], el)}):")
        self.e.ind += 2
        self.bind(bargs[0][0], x, [], el)
        self.bind(bargs[1][0], y, [], el)
        j = self.body(lines, idx + 2)
        self.e.ind -= 2
        self.e.lines.append(" " * self.e.ind + f"}}) : ({tile(v[1], el)}) -> {tile(out_sh, el)}")
        self.bind(res, r, out_sh, el)
        return j + 1

    def op_scf_for(self, res, rest, lines, idx):
        m = re.match(r"(%[\w.#]+) = (%[\w.#]+) to (%[\w.#]+) step (%[\w.#]+)(?:\s+iter_args\((.*?)\)\s*->\s*\((.*?)\))?", rest)
        iv, lb, ub, st, iters, rtys = m.groups()
        ivt = (re.search(r":\s*(i\d+)\s*\{\s*$", rest) or re.search(r":\s*(i\d+)", rest.split(")")[-1] if ")" in rest else rest)).group(1)
        inits = []
        if iters:
            for p in split_top(iters):
                n, x = [t.strip() for t in p.split("=")]
                inits.append((n, self.val(x)))
        uses_mem = False
        depth, j = 1, idx + 1
        while depth:
            s = lines[j]
            depth += s.count("{") - s.count("}")
            if re.search(r"\btt\.(load|store)\b", s) and self.tokens == "po":
                uses_mem = True
            j += 1
        tokin = self.mem_token_in() if uses_mem else None
        args = [self.val(lb)[0], self.val(ub)[0], self.val(st)[0]] + [v[0] for _, v in inits] + ([tokin] if uses_mem else [])
        ins = [tile([], ivt)] * 3 + [tile(v[1], v[2]) for _, v in inits] + (["!cuda_tile.token"] if uses_mem else [])
        outs = [tile(v[1], v[2]) for _, v in inits] + (["!cuda_tile.token"] if uses_mem else [])
        r = self.e.fresh() if outs else None
        nout = len(outs)
        lhs = (f"{r}:{nout} = " if nout > 1 else f"{r} = ") if outs else ""
        self.e.lines.append(" " * self.e.ind + f'{lhs}"cuda_tile.for"({", ".join(args)}) ({{')
        bi = self.e.fresh()
        bas = [self.e.fresh() for _ in inits]
        bt = self.e.fresh() if uses_mem else None
        hdr = [f"{bi}: {tile([], ivt)}"] + [f"{b}: {tile(v[1], v[2])}" for b, (_, v) in zip(bas, inits)] + \
              ([f"{bt}: !cuda_tile.token"] if uses_mem else [])
        self.e.lines.append(" " * self.e.ind + "^bb0(" + ", ".join(hdr) + "):")
        self.e.ind += 2
        self.bind(iv, bi, [], ivt)
        for b, (n, v) in zip(bas, inits):
            self.bind(n, b, v[1], v[2])
        saved_tok, saved_lt = self.tok, self.loop_tok
        saved_in_loop, self.in_loop = self.in_loop, True
        if uses_mem:
            self.tok, self.loop_tok = bt, bt
        else:
            self.loop_tok = None
        k = self.body(lines, idx + 1)
        if not iters and not lines[k - 1].strip().startswith("scf.yield"):
            a2 = ([self.tok] if uses_mem else [])
            self.e.lines.append(" " * self.e.ind + f'"cuda_tile.continue"({", ".join(a2)}) : ({", ".join(["!cuda_tile.token"] * len(a2))}) -> ()')
        self.e.ind -= 2
        self.e.lines.append(" " * self.e.ind + "}) : (" + ", ".join(ins) + ") -> " + (outs[0] if nout == 1 else "(" + ", ".join(outs) + ")" if outs else "()"))
        self.tok, self.loop_tok = saved_tok, saved_lt
        self.in_loop = saved_in_loop
        if res:
            names = [res] if len(inits) == 1 else [f"{res}#{i}" for i in range(len(inits))]
            for i, (n, (_, v)) in enumerate(zip(names, inits)):
                self.bind(n, f"{r}#{i}" if nout > 1 else r, v[1], v[2])
        if uses_mem:
            self.tok = f"{r}#{nout - 1}" if nout > 1 else r
        return k + 1

    # ---- the function
    def run(self):
        lines = [l for l in self.text.splitlines() if l.strip() and not l.startswith("#")]
        fi = next(i for i, l in enumerate(lines) if "tt.func" in l)
        m = re.match(r"\s*tt\.func (?:public )?@(\w+)\((.*)\)\s*(?:attributes .*)?\{\s*$", lines[fi])
        name, params = m.group(1), m.group(2)
        ps = split_top(params)
        sig = []
        for i, p in enumerate(ps):
            pm = re.match(r"(%[\w.#]+): ([^{]+?)\s*(\{.*\})?$", p)
            pn, pt, pa = pm.group(1), pm.group(2), pm.group(3) or ""
            sh, el = ttype(pt)
            sig.append((pn, tile(sh, el), sh, el, re.search(r"tt\.divisibility = (\d+)", pa)))
        self.e.ind = 6
        for i, (pn, t, sh, el, dv) in enumerate(sig):
            v = f"%arg{i}"
            if dv:
                v = self.e.op("assume", [v], [t], [t], f"predicate = #cuda_tile.div_by<{dv.group(1)}>")
            self.bind(pn, v, sh, el)
        self.body(lines, fi + 1)
        head = ['"builtin.module"() ({', '  "cuda_tile.module"() <{sym_name = "cuda_tile_module"}> ({',
                f'    "cuda_tile.entry"() <{{function_type = ({", ".join(s[1] for s in sig)}) -> (), sym_name = "{name}"}}> ({{',
                "    ^bb0(" + ", ".join(f"%arg{i}: {s[1]}" for i, s in enumerate(sig)) + "):"]
        tail = ["    }) : () -> ()", "  }) : () -> ()", "}) : () -> ()"]
        return "\n".join(head + self.e.lines + tail) + "\n"


def main():
    for m in ("none", "same"):
        if f"--tokens={m}" in sys.argv:
            Lower.tokens = m
            sys.argv.remove(f"--tokens={m}")
    if "--tokens=po" in sys.argv:
        Lower.tokens = "po"
        sys.argv.remove("--tokens=po")
    try:
        out = Lower(open(sys.argv[1]).read()).run()
    except Unsupported as e:
        print(f"UNSUPPORTED: {e}")
        sys.exit(4)
    open(sys.argv[2], "w").write(out)
    print(f"wrote {sys.argv[2]}")


if __name__ == "__main__":
    main()
