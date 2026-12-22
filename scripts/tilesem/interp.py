"""Executable reference semantics for CUDA Tile IR 13.5 (TIV).

UNTRUSTED. This is the reference that the Lean semantics is checked against. It
implements spec §4 including the revision 3 extensions (§4.6) and the modeling decisions of §5.4.

* Integers are fixed-width bitvectors held in numpy uint64 arrays with an explicit width. Arithmetic
  wraps. Overflow-flag violations, offset overflow and similar produce per-lane POISON (MD-2, MD-6)
  instead of raising, and poison raises `UB` only when it reaches a memory operand, a stored value,
  a control decision, an `assume` operand, or a divisor.
* Immediate undefined behavior (out-of-bounds access, divide by zero, a false `assume`, a non-positive
  `for` step, induction-variable wrap, internal overlap in a store) raises `UB`.
* Floats are IEEE via numpy (f16, f32, f64; bf16 and tf32 are emulated by rounding f32 mantissas).
  Float and MMA ops are evaluated concretely. Comparing two optimizer levels with the same evaluator
  is exact, because the optimizer never rewrites float arithmetic.
* Unspecified values (masked-out lanes without padding, partial view tiles without padding) are
  deterministically zero (MD-3). Generated programs always supply padding, so this choice is never
  observable in fuzzing.
* Memory operations are executed in program order within a tile block. That is exact for race-free
  programs by the determinism lemma (spec §4.4). The interpreter detects internal overlap within a
  single store but does not detect races between distinct unordered operations, so the generator
  token-chains every memory operation.
* Tile blocks of a launch run sequentially in block-id order.
"""
from __future__ import annotations

import math
import re
from dataclasses import dataclass, field

import numpy as np

from .mlir import Op, Block, parse, find_entry, split_top


class UB(Exception):
    """Undefined behavior reached."""


class Unsupported(Exception):
    pass


# ----------------------------------------------------------------------------- types

_INT = {"i1": 1, "i4": 4, "i8": 8, "i16": 16, "i32": 32, "i64": 64}
_FLOAT = {"f16": np.float16, "f32": np.float32, "f64": np.float64, "bf16": np.float32, "tf32": np.float32}
_ESIZE = {"i1": 1, "i8": 1, "i16": 2, "i32": 4, "i64": 8, "f16": 2, "bf16": 2, "f32": 4, "tf32": 4, "f64": 8}


@dataclass(frozen=True)
class TileType:
    shape: tuple
    elem: str          # "i32", "f32", "ptr<i32>", ...

    @property
    def is_ptr(self):
        return self.elem.startswith("ptr<")

    @property
    def pointee(self):
        return self.elem[4:-1]


def parse_tile_type(t: str) -> TileType:
    m = re.fullmatch(r"!cuda_tile\.tile<(.*)>", t.strip())
    if not m:
        raise Unsupported(f"type {t}")
    body = m.group(1)
    # shape prefix like 8x4x before the element type (element may be ptr<...>)
    shape = []
    while True:
        mm = re.match(r"(\d+)x", body)
        if not mm:
            break
        shape.append(int(mm.group(1)))
        body = body[mm.end():]
    body = re.sub(r"ptr<(\w+)(?:,[^>]*)?>", r"ptr<\1>", body)
    return TileType(tuple(shape), body)


# ----------------------------------------------------------------------------- values

@dataclass
class Tile:
    ty: TileType
    data: np.ndarray                     # uint64 for ints/ptrs, float array for floats
    poison: np.ndarray | None = None     # bool mask, same shape, or None

    @property
    def w(self):
        return _INT.get(self.ty.elem, 64)

    def any_poison(self):
        return self.poison is not None and bool(self.poison.any())


@dataclass
class Token:
    pass


TOKEN = Token()


@dataclass
class TensorView:
    base: int
    elem: str
    shape: tuple
    strides: tuple


@dataclass
class PartitionView:
    tv: TensorView
    tile: tuple
    dim_map: tuple
    padding: str | None


def mask_w(w):
    return np.uint64((1 << w) - 1) if w < 64 else np.uint64(0xFFFFFFFFFFFFFFFF)


def to_signed(a: np.ndarray, w: int) -> np.ndarray:
    a = np.asarray(np.asarray(a, dtype=np.uint64) & mask_w(w), dtype=np.uint64)
    if w == 64:
        return np.asarray(a.view(np.int64), dtype=object)
    s = a.astype(np.int64)
    return np.asarray(np.where(s >= (1 << (w - 1)), s - (1 << w), s), dtype=object)


def to_unsigned_obj(a: np.ndarray, w: int) -> np.ndarray:
    return np.asarray([int(v) for v in np.asarray(np.asarray(a, dtype=np.uint64) & mask_w(w), dtype=np.uint64).reshape(-1)],
                      dtype=object).reshape(np.shape(a))


def from_obj(a, w: int) -> np.ndarray:
    a = np.asarray(a, dtype=object)
    m = (1 << w) - 1
    return np.vectorize(lambda v: int(v) & m, otypes=[np.uint64])(a) if a.size else np.zeros(a.shape, np.uint64)


def scalar(t: Tile):
    if t.any_poison():
        raise UB("poison reached a control decision or scalar use")
    v = t.data.reshape(-1)[0]
    return v


def int_scalar(t: Tile, signed: bool) -> int:
    v = int(scalar(t))
    w = t.w
    return v - (1 << w) if signed and v >= (1 << (w - 1)) else v


def merge_poison(*ts):
    ps = [t.poison for t in ts if isinstance(t, Tile) and t.poison is not None]
    if not ps:
        return None
    out = ps[0].copy()
    for p in ps[1:]:
        out = out | p
    return out if out.any() else None


def round_float(x: np.ndarray, elem: str) -> np.ndarray:
    if elem == "bf16":
        b = x.astype(np.float32).view(np.uint32).astype(np.uint64)
        lsb = (b >> 16) & 1
        b = ((b + 0x7FFF + lsb) >> 16) << 16
        return (b & 0xFFFFFFFF).astype(np.uint32).view(np.float32)
    if elem == "tf32":
        b = x.astype(np.float32).view(np.uint32).astype(np.uint64)
        lsb = (b >> 13) & 1
        b = ((b + 0xFFF + lsb) >> 13) << 13
        return (b & 0xFFFFFFFF).astype(np.uint32).view(np.float32)
    return x.astype(_FLOAT[elem])


# ----------------------------------------------------------------------------- memory

@dataclass
class Allocation:
    base: int
    elem: str
    data: np.ndarray       # uint64 for ints, float array for floats
    writable: bool = True


@dataclass
class Memory:
    allocs: list[Allocation] = field(default_factory=list)
    next_base: int = 0x10000

    def alloc(self, elem: str, values, writable=True) -> int:
        es = _ESIZE[elem]
        n = len(values)
        if elem in _INT:
            data = from_obj(np.array([int(v) for v in values], dtype=object), _INT[elem]) if n else np.zeros(0, np.uint64)
        else:
            data = round_float(np.array(values, dtype=np.float64), elem)
        base = self.next_base
        self.next_base += max(es * n, 1) + 256
        self.next_base = (self.next_base + 255) // 256 * 256
        self.allocs.append(Allocation(base, elem, data, writable))
        return base

    def locate(self, addr: int, elem: str):
        es = _ESIZE[elem]
        for a in self.allocs:
            if a.base <= addr < a.base + len(a.data) * _ESIZE[a.elem]:
                if a.elem != elem:
                    raise UB(f"access type {elem} to allocation of {a.elem}")
                off = addr - a.base
                if off % es:
                    raise UB("misaligned access")
                return a, off // es
        raise UB(f"out-of-bounds access at {addr:#x}")

    def load(self, addr: int, elem: str):
        a, i = self.locate(addr, elem)
        return a.data[i]

    def store(self, addr: int, elem: str, value):
        a, i = self.locate(addr, elem)
        if not a.writable:
            raise UB("write to read-only allocation")
        a.data[i] = value


# ----------------------------------------------------------------------------- attribute helpers

def attr(op: Op, key: str):
    m = re.search(rf"(?:^|,\s*){re.escape(key)}(?:\s*=\s*((?:[^,<>\[\]]|<[^>]*>|\[[^\]]*\])+))?", op.attrs)
    if not m:
        return None
    return m.group(1).strip() if m.group(1) else True


def enum_attr(op: Op, key: str):
    v = attr(op, key)
    if v is None or v is True:
        return v
    m = re.search(r"<(\w+)>", v)
    return m.group(1) if m else v


def segments(op: Op):
    v = attr(op, "operandSegmentSizes")
    return [int(x) for x in re.findall(r"-?\d+", v.split(":", 1)[1])] if v else None


def split_segments(op: Op, vals):
    seg = segments(op)
    out, k = [], 0
    for n in seg:
        out.append(vals[k:k + n])
        k += n
    return out


# ----------------------------------------------------------------------------- interpreter

class Return(Exception):
    pass


class Break(Exception):
    def __init__(self, vals):
        self.vals = vals


class Continue(Exception):
    def __init__(self, vals):
        self.vals = vals


class Yield(Exception):
    def __init__(self, vals):
        self.vals = vals


@dataclass
class Machine:
    mem: Memory
    grid: tuple = (1, 1, 1)
    block_id: tuple = (0, 0, 0)
    steps: int = 0
    max_steps: int = 2_000_000

    # ---------------- helpers
    def new_int(self, ty: TileType, data, poison=None):
        w = _INT[ty.elem] if not ty.is_ptr else 64
        d = np.asarray(data, dtype=np.uint64) & mask_w(w)
        return Tile(ty, d.reshape(ty.shape), None if poison is None or not np.any(poison) else np.asarray(poison).reshape(ty.shape))

    def new_float(self, ty: TileType, data, poison=None):
        d = round_float(np.asarray(data, dtype=np.float64), ty.elem)
        return Tile(ty, d.reshape(ty.shape), None if poison is None or not np.any(poison) else poison)

    def check_no_poison(self, *ts, what="value"):
        for t in ts:
            if isinstance(t, Tile) and t.any_poison():
                raise UB(f"poison reached {what}")

    # ---------------- execution
    def run_block(self, blk: Block, env: dict, args):
        for (n, _), v in zip(blk.args, args):
            env[n] = v
        for op in blk.ops:
            self.steps += 1
            if self.steps > self.max_steps:
                raise Unsupported("step limit")
            self.exec(op, env)

    def exec(self, op: Op, env: dict):
        name = op.short
        f = getattr(self, "op_" + name.replace("$", "_"), None)
        if f is None:
            raise Unsupported(f"op {name}")
        vals = [env[o] for o in op.operands]
        res = f(op, vals, env)
        if res is None:
            res = []
        if not isinstance(res, (list, tuple)):
            res = [res]
        for n, v in zip(op.results, res):
            env[n] = v

    def out_ty(self, op, k=0):
        return parse_tile_type(op.out_types[k])

    # ---------------- core
    def op_constant(self, op, vals, env):
        ty = self.out_ty(op)
        m = re.search(r"dense<(.*)>\s*:", op.attrs)
        body = m.group(1).strip()
        if body.startswith("["):
            flat = re.findall(r"-?0x[0-9A-Fa-f]+|-?[\d.]+(?:e[+-]?\d+)?|true|false|nan|-?inf", body)
        else:
            flat = [body]
        n = int(np.prod(ty.shape)) if ty.shape else 1
        if len(flat) == 1:
            flat = flat * n

        def conv(s):
            if s in ("true", "false"):
                return 1 if s == "true" else 0
            if s.startswith(("0x", "-0x")):
                return int(s, 16)
            return float(s) if ty.elem in _FLOAT else int(s)

        data = np.array([conv(s) for s in flat], dtype=object).reshape(ty.shape)
        if ty.elem in _FLOAT:
            if isinstance(data.reshape(-1)[0], int) and re.search(r"0x", body):
                raw = np.array([int(s, 16) for s in flat], dtype=np.uint64)
                bits = {"f16": (np.uint16, np.float16), "f32": (np.uint32, np.float32), "f64": (np.uint64, np.float64)}[ty.elem]
                return Tile(ty, raw.astype(bits[0]).view(bits[1]).reshape(ty.shape))
            return self.new_float(ty, data.astype(np.float64))
        return self.new_int(ty, from_obj(data, _INT[ty.elem]))

    def op_iota(self, op, vals, env):
        ty = self.out_ty(op)
        return self.new_int(ty, np.arange(ty.shape[0], dtype=np.uint64))

    def op_broadcast(self, op, vals, env):
        (a,) = vals
        ty = self.out_ty(op)
        p = None if a.poison is None else np.broadcast_to(a.poison, ty.shape).copy()
        return Tile(ty, np.broadcast_to(a.data, ty.shape).copy(), p)

    def op_reshape(self, op, vals, env):
        (a,) = vals
        ty = self.out_ty(op)
        return Tile(ty, a.data.reshape(ty.shape).copy(), None if a.poison is None else a.poison.reshape(ty.shape))

    def op_permute(self, op, vals, env):
        (a,) = vals
        perm = [int(x) for x in re.findall(r"\d+", attr(op, "permutation").split(":", 1)[1])]
        ty = self.out_ty(op)
        return Tile(ty, np.transpose(a.data, perm).copy(), None if a.poison is None else np.transpose(a.poison, perm))

    def op_cat(self, op, vals, env):
        a, b = vals
        d = int(re.match(r"-?\d+", attr(op, "dim")).group(0))
        ty = self.out_ty(op)
        return Tile(ty, np.concatenate([a.data, b.data], axis=d), merge_poison(a, b) if False else None)

    def op_extract(self, op, vals, env):
        src, *idx = vals
        ty = self.out_ty(op)
        sl = []
        for d, t in enumerate(idx):
            k = int_scalar(t, False)
            n = ty.shape[d]
            if (k + 1) * n > src.ty.shape[d]:
                raise UB("extract index out of range")
            sl.append(slice(k * n, (k + 1) * n))
        return Tile(ty, src.data[tuple(sl)].copy())

    def op_get_tile_block_id(self, op, vals, env):
        t = parse_tile_type(op.out_types[0])
        return [self.new_int(t, [v]) for v in self.block_id]

    def op_get_num_tile_blocks(self, op, vals, env):
        t = parse_tile_type(op.out_types[0])
        return [self.new_int(t, [v]) for v in self.grid]

    def op_assume(self, op, vals, env):
        (a,) = vals
        pred = attr(op, "predicate")
        self.check_no_poison(a, what="assume")
        if a.ty.is_ptr or a.ty.elem in _INT:
            w = a.w if not a.ty.is_ptr else 64
            m = re.search(r"bounded<\s*([-?\d]+)\s*,\s*([-?\d]+)\s*>", pred)
            if m:
                s = to_signed(a.data, w)
                lo, hi = m.groups()
                if (lo != "?" and (s < int(lo)).any()) or (hi != "?" and (s > int(hi)).any()):
                    raise UB("assume bounded violated")
            m = re.search(r"div_by<\s*(\d+)\s*(?:,\s*every\s*(\d+)\s*along\s*(\d+))?\s*>", pred)
            if m and not m.group(2):
                d = int(m.group(1))
                vals_ = to_signed(a.data, w) if not a.ty.is_ptr else a.data.astype(object)
                if any(int(v) % d for v in np.asarray(vals_).reshape(-1)):
                    raise UB("assume div_by violated")
        return a

    def op_select(self, op, vals, env):
        c, x, y = vals
        # select is pure: a poison condition lane gives a poison result lane (MD-2)
        cond = c.data.astype(bool)
        data = np.where(cond, x.data, y.data)
        px = x.poison if x.poison is not None else np.zeros(x.data.shape, bool)
        py = y.poison if y.poison is not None else np.zeros(y.data.shape, bool)
        p = np.where(cond, px, py)
        if c.poison is not None:
            p = p | c.poison
        return Tile(x.ty, data, p if p.any() else None)

    def op_offset(self, op, vals, env):
        p, o = vals
        es = _ESIZE[p.ty.pointee]
        off = to_signed(o.data, o.w)
        base = p.data.astype(object)
        res = np.asarray(base + off * es, dtype=object)
        bad = np.vectorize(lambda v: v < 0 or v >= (1 << 64))(res) if res.size else np.zeros(0, bool)
        data = from_obj(res, 64)
        return Tile(p.ty, data.reshape(p.ty.shape), merge_poison(p, o, Tile(p.ty, data, bad if np.any(bad) else None)))

    # ---------------- integer arithmetic
    def _bin_int(self, op, vals, fn):
        a, b = vals
        ty = a.ty
        w = a.w
        sa, sb = to_signed(a.data, w), to_signed(b.data, w)
        ua, ub = to_unsigned_obj(a.data, w), to_unsigned_obj(b.data, w)
        r_s, r_u = np.asarray(fn(sa, sb), dtype=object), np.asarray(fn(ua, ub), dtype=object)
        res = from_obj(r_u, w)
        flag = enum_attr(op, "overflow") or "none"
        bad = np.zeros(ty.shape, bool)
        if flag in ("no_signed_wrap", "no_wrap"):
            bad |= np.vectorize(lambda v: not (-(1 << (w - 1)) <= v < (1 << (w - 1))))(r_s).reshape(ty.shape) if r_s.size else bad
        if flag in ("no_unsigned_wrap", "no_wrap"):
            bad |= np.vectorize(lambda v: not (0 <= v < (1 << w)))(r_u).reshape(ty.shape) if r_u.size else bad
        p = merge_poison(a, b)
        if bad.any():
            p = bad if p is None else (p | bad)
        return Tile(ty, res.reshape(ty.shape), p)

    def op_addi(self, op, v, e): return self._bin_int(op, v, lambda x, y: x + y)
    def op_subi(self, op, v, e): return self._bin_int(op, v, lambda x, y: x - y)
    def op_muli(self, op, v, e): return self._bin_int(op, v, lambda x, y: x * y)

    def op_negi(self, op, vals, env):
        (a,) = vals
        zero = Tile(a.ty, np.zeros_like(a.data))
        return self._bin_int(op, [zero, a], lambda x, y: x - y)

    def _signed(self, op):
        return (enum_attr(op, "signedness") or "signed") == "signed"

    def op_divi(self, op, vals, env):
        a, b = vals
        self.check_no_poison(b, what="divisor")
        w, sg = a.w, self._signed(op)
        conv = (lambda t: to_signed(t.data, w)) if sg else (lambda t: to_unsigned_obj(t.data, w))
        x, y = conv(a), conv(b)
        mode = enum_attr(op, "rounding") or "zero"
        out = np.empty(x.shape, dtype=object)
        for i, (p, q) in enumerate(zip(x.reshape(-1), y.reshape(-1))):
            if q == 0:
                raise UB("divi by zero")
            if sg and p == -(1 << (w - 1)) and q == -1:
                raise UB("signed divi overflow")
            qq = abs(p) // abs(q)
            neg = (p < 0) != (q < 0)
            r = -qq if neg else qq
            if abs(p) % abs(q):
                if mode == "positive_inf" and not neg:
                    r += 1
                if mode == "negative_inf" and neg:
                    r -= 1
            out.reshape(-1)[i] = r
        return Tile(a.ty, from_obj(out, w).reshape(a.ty.shape), merge_poison(a))

    def op_remi(self, op, vals, env):
        a, b = vals
        self.check_no_poison(b, what="divisor")
        w, sg = a.w, self._signed(op)
        conv = (lambda t: to_signed(t.data, w)) if sg else (lambda t: to_unsigned_obj(t.data, w))
        x, y = conv(a), conv(b)
        out = np.empty(x.shape, dtype=object)
        for i, (p, q) in enumerate(zip(x.reshape(-1), y.reshape(-1))):
            if q == 0:
                raise UB("remi by zero")
            r = abs(p) % abs(q)
            out.reshape(-1)[i] = -r if p < 0 else r
        return Tile(a.ty, from_obj(out, w).reshape(a.ty.shape), merge_poison(a))

    def _minmax(self, op, vals, fn):
        a, b = vals
        w = a.w
        conv = to_signed if self._signed(op) else to_unsigned_obj
        x, y = conv(a.data, w), conv(b.data, w)
        r = np.asarray(np.where(fn(x, y), x, y), dtype=object)
        return Tile(a.ty, from_obj(r, w).reshape(a.ty.shape), merge_poison(a, b))

    def op_mini(self, op, v, e): return self._minmax(op, v, lambda x, y: x <= y)
    def op_maxi(self, op, v, e): return self._minmax(op, v, lambda x, y: x >= y)

    def _bitwise(self, vals, fn):
        a, b = vals
        return Tile(a.ty, fn(a.data, b.data) & mask_w(a.w), merge_poison(a, b))

    def op_andi(self, op, v, e): return self._bitwise(v, np.bitwise_and)
    def op_ori(self, op, v, e): return self._bitwise(v, np.bitwise_or)
    def op_xori(self, op, v, e): return self._bitwise(v, np.bitwise_xor)

    def op_cmpi(self, op, vals, env):
        a, b = vals
        w = a.w
        conv = to_signed if self._signed(op) else to_unsigned_obj
        x, y = conv(a.data, w), conv(b.data, w)
        pred = enum_attr(op, "comparison_predicate")
        r = {"equal": x == y, "not_equal": x != y, "less_than": x < y, "less_than_or_equal": x <= y,
             "greater_than": x > y, "greater_than_or_equal": x >= y}[pred]
        ty = self.out_ty(op)
        return Tile(ty, np.asarray(r, dtype=bool).astype(np.uint64).reshape(ty.shape), merge_poison(a, b))

    def op_exti(self, op, vals, env):
        (a,) = vals
        ty = self.out_ty(op)
        src = to_signed(a.data, a.w) if self._signed(op) else to_unsigned_obj(a.data, a.w)
        return Tile(ty, from_obj(src, _INT[ty.elem]).reshape(ty.shape), merge_poison(a))

    def op_trunci(self, op, vals, env):
        (a,) = vals
        ty = self.out_ty(op)
        w2 = _INT[ty.elem]
        res = a.data & mask_w(w2)
        flag = enum_attr(op, "overflow") or "none"
        bad = np.zeros(ty.shape, bool)
        if flag in ("no_unsigned_wrap", "no_wrap"):
            bad |= (a.data & mask_w(a.w)) != res
        if flag in ("no_signed_wrap", "no_wrap"):
            bad |= np.asarray(to_signed(a.data, a.w) != to_signed(res, w2), dtype=bool)
        p = merge_poison(a)
        if bad.any():
            p = bad if p is None else (p | bad)
        return Tile(ty, res.reshape(ty.shape), p)

    # ---------------- floats (concrete IEEE)
    def _fl(self, op, vals, fn):
        ty = self.out_ty(op)
        args = [v.data.astype(np.float64) for v in vals]
        with np.errstate(all="ignore"):
            r = fn(*args)
        return self.new_float(ty, r)

    def op_addf(self, op, v, e): return self._fl(op, v, lambda x, y: x + y)
    def op_subf(self, op, v, e): return self._fl(op, v, lambda x, y: x - y)
    def op_mulf(self, op, v, e): return self._fl(op, v, lambda x, y: x * y)
    def op_divf(self, op, v, e): return self._fl(op, v, lambda x, y: x / y)
    def op_negf(self, op, v, e): return self._fl(op, v, lambda x: -x)
    def op_absf(self, op, v, e): return self._fl(op, v, np.abs)
    def op_fma(self, op, v, e): return self._fl(op, v, lambda x, y, z: x * y + z)
    def op_maxf(self, op, v, e): return self._fl(op, v, np.fmax)
    def op_minf(self, op, v, e): return self._fl(op, v, np.fmin)
    def op_exp(self, op, v, e): return self._fl(op, v, np.exp)
    def op_exp2(self, op, v, e): return self._fl(op, v, np.exp2)
    def op_log(self, op, v, e): return self._fl(op, v, np.log)
    def op_log2(self, op, v, e): return self._fl(op, v, np.log2)
    def op_sqrt(self, op, v, e): return self._fl(op, v, np.sqrt)
    def op_rsqrt(self, op, v, e): return self._fl(op, v, lambda x: 1 / np.sqrt(x))
    def op_tanh(self, op, v, e): return self._fl(op, v, np.tanh)

    def op_fpowi(self, op, vals, env):
        x, n = vals
        ty = self.out_ty(op)
        with np.errstate(all="ignore"):
            r = np.power(x.data.astype(np.float64), to_signed(n.data, n.w).astype(np.float64))
        return self.new_float(ty, r)

    def op_ftof(self, op, vals, env):
        (a,) = vals
        return self.new_float(self.out_ty(op), a.data.astype(np.float64))

    def op_itof(self, op, vals, env):
        (a,) = vals
        src = to_signed(a.data, a.w) if self._signed(op) else to_unsigned_obj(a.data, a.w)
        return self.new_float(self.out_ty(op), np.asarray(src, dtype=np.float64))

    def op_ftoi(self, op, vals, env):
        (a,) = vals
        ty = self.out_ty(op)
        w = _INT[ty.elem]
        x = a.data.astype(np.float64)
        lo, hi = (-(1 << (w - 1)), (1 << (w - 1)) - 1) if self._signed(op) else (0, (1 << w) - 1)
        bad = ~np.isfinite(x) | (np.trunc(x) < lo) | (np.trunc(x) > hi)
        xi = np.where(bad, 0, np.trunc(np.nan_to_num(x))).astype(object)
        return Tile(ty, from_obj(xi, w).reshape(ty.shape), bad if bad.any() else None)

    def op_cmpf(self, op, vals, env):
        a, b = vals
        pred = enum_attr(op, "comparison_predicate")
        x, y = a.data.astype(np.float64), b.data.astype(np.float64)
        r = {"equal": x == y, "not_equal": x != y, "less_than": x < y, "less_than_or_equal": x <= y,
             "greater_than": x > y, "greater_than_or_equal": x >= y}[pred]
        ty = self.out_ty(op)
        return Tile(ty, np.asarray(r, bool).astype(np.uint64).reshape(ty.shape))

    def op_mmaf(self, op, vals, env):
        a, b, c = vals
        ty = self.out_ty(op)
        r = np.matmul(a.data.astype(np.float64), b.data.astype(np.float64)) + c.data.astype(np.float64)
        return self.new_float(ty, r)

    # ---------------- reduce
    def op_reduce(self, op, vals, env):
        """Per output element, fold left to right from the identity (MD-16, canonical order).
        Region arguments are interleaved [op0_lhs, op0_rhs, op1_lhs, op1_rhs, ...] (NVIDIA §9.3.16)
        and typed rank-0, so the region is evaluated on scalars."""
        dim = int(re.match(r"-?\d+", attr(op, "dim")).group(0))
        blk = op.regions[0].blocks[0]
        idents = split_top(re.search(r"identities\s*=\s*\[(.*)\]", op.attrs).group(1))
        scal_types = [parse_tile_type(t) for _, t in blk.args[0::2]]
        ident_vals = []
        for idt, sty in zip(idents, scal_types):
            lit = idt.split(":")[0].strip()
            if sty.elem in _FLOAT:
                if lit.startswith("0x"):
                    bits = {"f16": (np.uint16, np.float16), "f32": (np.uint32, np.float32), "f64": (np.uint64, np.float64)}[sty.elem]
                    ident_vals.append(np.array([int(lit, 16)], dtype=np.uint64).astype(bits[0]).view(bits[1])[0])
                else:
                    ident_vals.append(float(lit))
            else:
                ident_vals.append(int(lit, 0) & ((1 << _INT[sty.elem]) - 1))
        out_types = [parse_tile_type(t) for t in op.out_types]
        length = vals[0].ty.shape[dim]
        out_shape = out_types[0].shape
        outs = [np.zeros(int(np.prod(out_shape)) if out_shape else 1,
                         dtype=(_FLOAT[t.elem] if t.elem in _FLOAT else np.uint64)) for t in out_types]
        n_out = int(np.prod(out_shape)) if out_shape else 1
        for p in range(n_out):
            pc = list(np.unravel_index(p, out_shape)) if out_shape else []
            accs = [Tile(sty, np.array(iv, dtype=(_FLOAT[sty.elem] if sty.elem in _FLOAT else np.uint64)).reshape(()))
                    for iv, sty in zip(ident_vals, scal_types)]
            for k in range(length):
                idx = tuple(pc[:dim] + [k] + pc[dim:])
                elems = [Tile(sty, np.array(v.data[idx]).reshape(())) for v, sty in zip(vals, scal_types)]
                args = [x for pair in zip(accs, elems) for x in pair]
                try:
                    self.run_block(blk, dict(env), args)
                    raise RuntimeError("reduce region without yield")
                except Yield as y:
                    accs = y.vals
            for i, a in enumerate(accs):
                outs[i][p] = a.data.reshape(-1)[0]
        return [Tile(t, o.reshape(t.shape)) for t, o in zip(out_types, outs)]

    # ---------------- tokens
    def op_make_token(self, op, v, e): return TOKEN
    def op_join_tokens(self, op, v, e): return TOKEN

    # ---------------- memory
    def _addresses(self, ptrs: Tile):
        self.check_no_poison(ptrs, what="memory address")
        return ptrs.data.reshape(-1).astype(object)

    def op_load_ptr_tko(self, op, vals, env):
        src, mask, pad, tok = split_segments(op, vals)
        ptrs = src[0]
        ty = self.out_ty(op)
        elem = ptrs.ty.pointee
        addrs = self._addresses(ptrs)
        m = np.ones(len(addrs), bool) if not mask else (self._mask(mask[0]).reshape(-1))
        out = []
        for a, on in zip(addrs, m):
            out.append(self.mem.load(int(a), elem) if on else None)
        if elem in _FLOAT:
            padv = pad[0].data.reshape(-1) if pad else np.zeros(len(addrs))
            data = np.array([o if o is not None else padv[i] for i, o in enumerate(out)], dtype=np.float64)
            return [self.new_float(ty, data), TOKEN]
        padv = pad[0].data.reshape(-1) if pad else np.zeros(len(addrs), np.uint64)
        data = np.array([int(o) if o is not None else int(padv[i]) for i, o in enumerate(out)], dtype=np.uint64)
        if elem == "i1":
            data = (data != 0).astype(np.uint64)
        return [self.new_int(ty, data), TOKEN]

    def _mask(self, m: Tile):
        self.check_no_poison(m, what="mask")
        return m.data.astype(bool)

    def op_store_ptr_tko(self, op, vals, env):
        dst, val, mask, tok = split_segments(op, vals)
        ptrs, v = dst[0], val[0]
        elem = ptrs.ty.pointee
        addrs = self._addresses(ptrs)
        m = np.ones(len(addrs), bool) if not mask else self._mask(mask[0]).reshape(-1)
        active = [int(a) for a, on in zip(addrs, m) if on]
        if len(set(active)) != len(active):
            raise UB("store with internal overlap (data race)")
        self.check_no_poison(v, what="stored value")
        flat = v.data.reshape(-1)
        for a, on, x in zip(addrs, m, flat):
            if on:
                self.mem.store(int(a), elem, (np.uint64(1 if x else 0) if elem == "i1" else x))
        return TOKEN

    def op_make_tensor_view(self, op, vals, env):
        base, dyn_shape, dyn_strides = split_segments(op, vals)
        b = base[0]
        self.check_no_poison(b, *dyn_shape, *dyn_strides, what="view operand")
        tv_ty = op.out_types[0]
        m = re.search(r"tensor_view<(.*?)x?(i\d+|f\d+|bf16|tf32)(?:, strides=\[(.*?)\])?", tv_ty)
        dims_s = re.match(r"!cuda_tile\.tensor_view<((?:[\d?]+x)*)", tv_ty).group(1)
        dims = [d for d in dims_s.split("x") if d]
        elem = re.search(r"((?:i|f|bf|tf)\d+)(?:,|>)", tv_ty[len("!cuda_tile.tensor_view<") + len(dims_s):]).group(1)
        strides_s = re.search(r"strides=\[(.*?)\]", tv_ty)
        strides = [s.strip() for s in strides_s.group(1).split(",")] if strides_s else []
        ds, dt = iter(dyn_shape), iter(dyn_strides)
        shape = [int_scalar(next(ds), False) if d == "?" else int(d) for d in dims]
        strd = [int_scalar(next(dt), False) if s == "?" else int(s) for s in strides]
        if any(s <= 0 for s in shape + strd):
            raise UB("tensor_view shape and strides must be strictly positive")
        return TensorView(int(scalar(b)), elem, tuple(shape), tuple(strd))

    def op_make_partition_view(self, op, vals, env):
        (tv,) = vals
        pv = op.out_types[0]
        tile = tuple(int(x) for x in re.search(r"tile=\(([\dx]+)\)", pv).group(1).split("x"))
        dm = re.search(r"dim_map=\[([\d, ]+)\]", pv)
        dim_map = tuple(int(x) for x in dm.group(1).split(",")) if dm else tuple(range(len(tile)))
        pad = re.search(r"padding_value\s*=\s*(\w+)", pv)
        return PartitionView(tv, tile, dim_map, pad.group(1) if pad else None)

    def _view_coords(self, pv: PartitionView, idx_tiles, inb):
        idx = [int_scalar(t, False) for t in idx_tiles]
        tv = pv.tv
        space = [math.ceil(tv.shape[pv.dim_map[d]] / pv.tile[d]) for d in range(len(pv.tile))]
        for d, (i, s) in enumerate(zip(idx, space)):
            if i >= s:
                raise UB("partition view index outside the index space")
        coords = np.indices(pv.tile).reshape(len(pv.tile), -1).T
        addrs, inside = [], []
        for c in coords:
            tcoord = [0] * len(tv.shape)
            for d, cd in enumerate(c):
                tcoord[pv.dim_map[d]] = idx[d] * pv.tile[d] + int(cd)
            ok = all(0 <= tcoord[k] < tv.shape[k] for k in range(len(tv.shape)))
            if not ok:
                for d in range(len(pv.tile)):
                    if inb[d] and not (idx[d] * pv.tile[d] + pv.tile[d] <= tv.shape[pv.dim_map[d]]):
                        raise UB("inbounds guarantee violated")
            inside.append(ok)
            addrs.append(tv.base + sum(tcoord[k] * tv.strides[k] for k in range(len(tv.shape))) * _ESIZE[tv.elem])
        return addrs, inside

    def _inbounds(self, op, n):
        v = attr(op, "inbounds")
        if not v:
            return [False] * n
        return [x == "true" for x in re.findall(r"true|false", v)]

    def op_load_view_tko(self, op, vals, env):
        view, idx, tok = split_segments(op, vals)
        pv = view[0]
        ty = self.out_ty(op)
        addrs, inside = self._view_coords(pv, idx, self._inbounds(op, len(idx)))
        elem = pv.tv.elem
        out = []
        for a, ok in zip(addrs, inside):
            if ok:
                out.append(self.mem.load(a, elem))
            else:
                out.append({"zero": 0, "neg_zero": -0.0, "nan": np.nan, "pos_inf": np.inf, "neg_inf": -np.inf}.get(pv.padding, 0))
        if elem in _FLOAT:
            return [self.new_float(ty, np.array(out, dtype=np.float64)), TOKEN]
        return [self.new_int(ty, np.array([int(x) for x in out], dtype=np.uint64)), TOKEN]

    def op_store_view_tko(self, op, vals, env):
        tile, view, idx, tok = split_segments(op, vals)
        pv, v = view[0], tile[0]
        addrs, inside = self._view_coords(pv, idx, self._inbounds(op, len(idx)))
        active = [a for a, ok in zip(addrs, inside) if ok]
        if len(set(active)) != len(active):
            raise UB("store through overlapping view (data race)")
        self.check_no_poison(v, what="stored value")
        for a, ok, x in zip(addrs, inside, v.data.reshape(-1)):
            if ok:
                self.mem.store(a, pv.tv.elem, x)
        return TOKEN

    def op_get_index_space_shape(self, op, vals, env):
        (pv,) = vals
        res = []
        for d, ot in enumerate(op.out_types):
            t = parse_tile_type(ot)
            res.append(self.new_int(t, [math.ceil(pv.tv.shape[pv.dim_map[d]] / pv.tile[d])]))
        return res

    def op_get_tensor_shape(self, op, vals, env):
        (tv,) = vals
        return [self.new_int(parse_tile_type(ot), [s]) for ot, s in zip(op.out_types, tv.shape)]

    # ---------------- control flow
    def op_yield(self, op, vals, env): raise Yield(vals)
    def op_continue(self, op, vals, env): raise Continue(vals)
    def op_break(self, op, vals, env): raise Break(vals)

    def op_return(self, op, vals, env):
        raise Return()

    def op_if(self, op, vals, env):
        (c,) = vals
        cond = bool(scalar(c))
        regs = op.regions
        if not cond and len(regs) < 2:
            return []
        blk = regs[0].blocks[0] if cond else regs[1].blocks[0]
        try:
            self.run_block(blk, env, [])
        except Yield as y:
            return y.vals
        return []

    def op_for(self, op, vals, env):
        lb, ub, st, *init = vals
        uns = attr(op, "unsignedCmp") is True
        w = lb.w
        conv = (lambda t: int_scalar(t, False)) if uns else (lambda t: int_scalar(t, True))
        lo, hi, step = conv(lb), conv(ub), int_scalar(st, True)
        if step <= 0:
            raise UB("for step must be positive (MD-5)")
        carried = list(init)
        blk = op.regions[0].blocks[0]
        iv = lo
        maxv = (1 << w) - 1 if uns else (1 << (w - 1)) - 1
        trips = 0
        while iv < hi:
            ivt = Tile(lb.ty, np.array([iv & ((1 << w) - 1)], dtype=np.uint64).reshape(lb.ty.shape))
            try:
                self.run_block(blk, env, [ivt] + carried)
                raise RuntimeError("for body fell through")
            except Continue as c:
                carried = c.vals
            if iv + step > maxv:
                # MD-5: an induction-variable increment that wraps is undefined behavior.
                raise UB("for induction variable wraps (MD-5)")
            iv += step
            trips += 1
        return carried

    def op_loop(self, op, vals, env):
        carried = list(vals)
        blk = op.regions[0].blocks[0]
        while True:
            try:
                self.run_block(blk, env, carried)
                raise RuntimeError("loop body fell through")
            except Continue as c:
                carried = c.vals
            except Break as b:
                return b.vals


# ----------------------------------------------------------------------------- driver

@dataclass
class Launch:
    """Kernel arguments. Each entry is ("ptr", allocation_index, element_offset) or ("int", value)."""
    args: list
    allocations: list           # list of (elem, values, writable)
    grid: tuple = (1, 1, 1)


def run_kernel(text: str, launch: Launch, max_steps=2_000_000):
    """Execute the kernel. Returns (status, final allocation contents) where status is
    "ok", "ub: ...", or "unsupported: ...". Contents are lists of Python ints or floats."""
    root = parse(text)
    entry = find_entry(root)
    mem = Memory()
    bases = [mem.alloc(e, vals, wr) for e, vals, wr in launch.allocations]
    params = entry.regions[0].blocks[0].args
    status = "ok"
    try:
        for bz in range(launch.grid[2]):
            for by in range(launch.grid[1]):
                for bx in range(launch.grid[0]):
                    m = Machine(mem, launch.grid, (bx, by, bz), max_steps=max_steps)
                    env = {}
                    args = []
                    for (pname, pty), a in zip(params, launch.args):
                        t = parse_tile_type(pty)
                        if a[0] == "ptr":
                            alloc = mem.allocs[a[1]]
                            args.append(Tile(t, np.array(alloc.base + a[2] * _ESIZE[alloc.elem], dtype=np.uint64).reshape(t.shape)))
                        elif t.elem in _FLOAT:
                            args.append(Tile(t, round_float(np.array(a[1], dtype=np.float64), t.elem).reshape(t.shape)))
                        else:
                            w = _INT[t.elem]
                            args.append(Tile(t, np.array(a[1] & ((1 << w) - 1), dtype=np.uint64).reshape(t.shape)))
                    try:
                        m.run_block(entry.regions[0].blocks[0], env, args)
                    except Return:
                        pass
    except UB as e:
        status = f"ub: {e}"
    except Unsupported as e:
        status = f"unsupported: {e}"
    contents = []
    for a in mem.allocs:
        if a.elem in _INT:
            w = _INT[a.elem]
            contents.append([int(v) - (1 << w) if int(v) >= (1 << (w - 1)) else int(v) for v in a.data])
        else:
            contents.append([float(v) for v in a.data])
    return status, contents
