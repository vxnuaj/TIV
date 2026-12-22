"""A.7: translate a NumPy-style reference into TIV reference expressions.

A reference is ordinary Python over `Tensor`s: inputs are allocations, operations are the float
model's own (`+`, `-`, `*`, `/`, `fma`, `exp2`, `sqrt`, `maximum`, conversions, `matmul`), and
`sum`/`amax` are reductions in an unspecified order. Tracing the reference builds an expression
graph; the translator hash-conses it, turns every non-leaf node used more than once into a shared
definition (`D`, in dependency order), and prints the Lean `D` and `REF` that
`Meta/Ref.lean` gives meaning to. The translator is untrusted: the certificate checks by evaluation
that the kernel's term run produces exactly these expressions, and `ev_ref` does the rest.

Usage:  python3 scripts/ref2lean.py REFERENCE.py OUT.lean
REFERENCE.py defines `reference()` returning the list of output allocations (flat Tensors), in
allocation order.
"""
import itertools
import math
import runpy
import sys

ETY = {"f32": "ef32", "f16": "ef16", "bf16": "ebf16"}


class Node:
    __slots__ = ("key", "uses")

    def __init__(self, key):
        self.key, self.uses = key, 0


class Graph:
    def __init__(self):
        self.nodes = {}

    def mk(self, *key):
        n = self.nodes.get(key)
        if n is None:
            n = self.nodes[key] = Node(key)
        return n


G = Graph()


class Tensor:
    """A flat list of nodes with a shape (row-major) and an element type."""

    def __init__(self, nodes, shape, ety):
        self.nodes, self.shape, self.ety = list(nodes), tuple(shape), ety
        assert len(self.nodes) == math.prod(self.shape)

    def _bin(self, op, other):
        o = other if isinstance(other, Tensor) else full(self.shape, other, self.ety)
        o = o.broadcast(self.shape)
        return Tensor([G.mk("ar", op, self.ety, (a, b)) for a, b in zip(self.nodes, o.nodes)], self.shape, self.ety)

    __add__ = lambda s, o: s._bin("addf", o)
    __sub__ = lambda s, o: s._bin("subf", o)
    __mul__ = lambda s, o: s._bin("mulf", o)
    __truediv__ = lambda s, o: s._bin("divf", o)
    __radd__ = lambda s, o: full(s.shape, o, s.ety)._bin("addf", s)
    __rmul__ = lambda s, o: full(s.shape, o, s.ety)._bin("mulf", s)
    __rtruediv__ = lambda s, o: full(s.shape, o, s.ety)._bin("divf", s)

    def maximum(self, o):
        return self._bin("maxf", o)

    def broadcast(self, shape):
        if self.shape == tuple(shape):
            return self
        assert len(self.nodes) == 1, "only scalars broadcast"
        return Tensor(self.nodes * math.prod(shape), shape, self.ety)

    def reshape(self, shape):
        return Tensor(self.nodes, shape, self.ety)

    def astype(self, ety):
        return Tensor([G.mk("cv", self.ety, ety, a) for a in self.nodes], self.shape, ety)

    def __getitem__(self, idx):
        return Tensor([self.nodes[self._flat(idx)]], (), self.ety)

    def _flat(self, idx):
        idx = idx if isinstance(idx, tuple) else (idx,)
        f = 0
        for i, n in zip(idx, self.shape):
            f = f * n + i
        return f


def _un(op, t):
    return Tensor([G.mk("ar", op, t.ety, (a,)) for a in t.nodes], t.shape, t.ety)


exp2 = lambda t: _un("exp2", t)
sqrt = lambda t: _un("sqrt", t)
neg = lambda t: _un("negf", t)
log2 = lambda t: _un("log2", t)


def fma(a, b, c):
    b, c = b.broadcast(a.shape), c.broadcast(a.shape)
    return Tensor([G.mk("ar", "fma", a.ety, (x, y, z)) for x, y, z in zip(a.nodes, b.nodes, c.nodes)], a.shape, a.ety)


def lit_bits(bits):
    return G.mk("lit", bits)


def full(shape, bits, ety):
    return Tensor([lit_bits(bits)] * math.prod(shape), shape, ety)


def inp(alloc, shape, ety):
    return Tensor([G.mk("inp", alloc, i) for i in range(math.prod(shape))], shape, ety)


def of_int(v, ety="f32"):
    return Tensor([G.mk("ofI", ety, v)], (), ety)


def where(mask, a, b):
    """A select whose condition is known from indices (masking, padding)."""
    a, b = a.broadcast(mask_shape(mask)), b.broadcast(mask_shape(mask))
    return Tensor([x if m else y for m, x, y in zip(mask, a.nodes, b.nodes)], a.shape, a.ety)


def mask_shape(mask):
    return (len(mask),)


def reduce(t, axis, op, init):
    """A reduction along `axis` in an unspecified order (a sum of one call)."""
    sh = t.shape
    out_shape = sh[:axis] + sh[axis + 1:]
    out = []
    for idx in itertools.product(*[range(n) for n in out_shape]):
        xs = []
        for k in range(sh[axis]):
            full_idx = idx[:axis] + (k,) + idx[axis:]
            f = 0
            for i, n in zip(full_idx, sh):
                f = f * n + i
            xs.append(t.nodes[f])
        out.append(G.mk("sum", op, t.ety, init, tuple(xs)))
    return Tensor(out, out_shape, t.ety)


def sum_(t, axis, init=0):
    return reduce(t, axis, "addf", init)


def amax(t, axis, init=0xFF800000):
    return reduce(t, axis, "maxf", init)


def matmul(a, b, c, ety_c="f32"):
    """`mma(a, b) + c` of 2-D tensors (an `mmaf`), lane by lane."""
    m, k = a.shape
    k2, n = b.shape
    assert k == k2 and c.shape == (m, n)
    d = G.mk("mmd", a.ety, ety_c, m, k, n, tuple(a.nodes), tuple(b.nodes), tuple(c.nodes))
    return Tensor([G.mk("mo", d, j) for j in range(m * n)], (m, n), ety_c)


# ---------------------------------------------------------------- printing

def children(key):
    tag = key[0]
    if tag == "ar":
        return list(key[3])
    if tag == "cv":
        return [key[3]]
    if tag == "sum":
        return list(key[4])
    if tag == "mmd":
        return list(key[6]) + list(key[7]) + list(key[8])
    if tag == "mo":
        return [key[1]]
    return []


def translate(outputs):
    roots = [n for t in outputs for n in t.nodes]
    order, seen = [], set()
    stack = [(n, False) for n in reversed(roots)]
    while stack:  # iterative post-order
        n, done = stack.pop()
        if done:
            order.append(n)
            continue
        if id(n) in seen:
            continue
        seen.add(id(n))
        stack.append((n, True))
        for ch in reversed(children(n.key)):
            if id(ch) not in seen:
                stack.append((ch, False))
    for n in order:
        for ch in children(n.key):
            ch.uses += 1
    for n in roots:
        n.uses += 1
    shared = [n for n in order if n.key[0] == "mmd" or (n.key[0] not in ("lit", "inp", "mo") and n.uses > 1)]
    idx = {id(n): i for i, n in enumerate(shared)}

    def ex(n, top=False):
        if not top and id(n) in idx:
            return f".ref {idx[id(n)]}"
        k = n.key
        t = k[0]
        if t == "lit":
            return f".lit {k[1]}"
        if t == "inp":
            return f".inp {k[1]} {k[2]}"
        if t == "ofI":
            return f".ofI {ETY[k[1]]} {k[2]}"
        if t == "ar":
            return f'.ar "{k[1]}" {ETY[k[2]]} [{", ".join(ex(a) for a in k[3])}]'
        if t == "cv":
            return f".cv {ETY[k[1]]} {ETY[k[2]]} ({ex(k[3])})"
        if t == "sum":
            return f'.sum "{k[1]}" {ETY[k[2]]} {k[3]} [{", ".join(ex(a) for a in k[4])}]'
        if t == "mmd":
            lst = lambda xs: "[" + ", ".join(ex(a) for a in xs) + "]"
            return f".mmd {ETY[k[1]]} {ETY[k[2]]} {k[3]} {k[4]} {k[5]} {lst(k[6])} {lst(k[7])} {lst(k[8])}"
        if t == "mo":
            return f".mo {idx[id(k[1])]} {k[2]}"
        raise ValueError(t)

    lines = ["def ef32 : ElemTy := .float \"f32\"", "def ef16 : ElemTy := .float \"f16\"",
             "def ebf16 : ElemTy := .float \"bf16\"", "",
             "/-- Shared definitions (generated by scripts/ref2lean.py). -/", "def D : List Ex := ["]
    lines += [f"  {ex(n, top=True)}," for n in shared]
    if shared:
        lines[-1] = lines[-1].rstrip(",")
    lines += ["]", "", "/-- The reference memory (generated by scripts/ref2lean.py). -/", "def REF : List (List Ex) := ["]
    for i, t in enumerate(outputs):
        lines.append("  [" + ", ".join(ex(n) for n in t.nodes) + "]" + ("," if i + 1 < len(outputs) else ""))
    lines.append("]")
    return "\n".join(lines) + "\n"


def main():
    ns = runpy.run_path(sys.argv[1], init_globals={k: v for k, v in globals().items() if not k.startswith("_")})
    text = translate(ns["reference"]())
    open(sys.argv[2], "w").write(text)
    print(f"wrote {sys.argv[2]} ({len(text)} bytes)")


if __name__ == "__main__":
    main()
