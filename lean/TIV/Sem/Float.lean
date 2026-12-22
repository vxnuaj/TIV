/-
Floating-point and MMA operations as uninterpreted functions (spec §4.6, MD-15).

The semantics is parameterized by a `FloatModel`: every float operation is an arbitrary
deterministic function of its name, attributes, element type and operand bit patterns. Proofs
(on) quantify over all models, so no algebraic property is assumed.

`execModel` is one concrete model used only for executable runs and differential testing. It
evaluates in binary64 and rounds to the result type (round to nearest even). That is correctly
rounded for `+ - * / sqrt` on f32 (53 ≥ 2·24 + 2) and matches `scripts/tilesem`. Transcendentals use
the host libm. It is not part of any trusted claim.
-/
import TIV.Sem.Value

namespace TIV.Sem

open TIV

structure FloatModel where
  /-- `op name elem operands` for arithmetic and math ops (result has the operands' type). -/
  arith : String → ElemTy → List Nat → Nat
  /-- comparison predicate (cmpf), true or false. -/
  cmp : String → ElemTy → Nat → Nat → Bool
  /-- ftof from one float type to another. -/
  conv : ElemTy → ElemTy → Nat → Nat
  /-- itof of a mathematical integer. -/
  ofInt : ElemTy → Int → Nat
  /-- ftoi truncation; `none` when NaN, infinite or out of range (deferred UB, MD-15). -/
  toInt : ElemTy → Nat → Option Int
  /-- Strict variant of MD-2 (spec `strict_ub`): a flagged integer overflow is immediate
  undefined behavior instead of poison. Every theorem quantifies over the model, so certificates
  that do not assume lax semantics hold in both variants. -/
  strictUB : Bool := false
  /-- `mma A B C` on row-major operands with shapes (m,k), (k,n), (m,n). -/
  mma : ElemTy → ElemTy → Nat → Nat → Nat → Array Nat → Array Nat → Array Nat → Array Nat
  /-- `mmaf_scaled A B C SA SB` (operand and scale element types; shapes (m,k), (k,n), (m,n), (m,ks),
  (ks,n)): one more uninterpreted function (MD-15). -/
  mmaS : ElemTy → ElemTy → Nat → Nat → Nat → Nat → Array Nat → Array Nat → Array Nat → Array Nat → Array Nat → Array Nat :=
    fun _ _ _ _ _ _ _ _ C _ _ => C

/-! ### The executable model -/

/-- The sign bit of a `Float` (so that -0.0 is distinguished from +0.0). -/
def signBit (x : Float) : Bool := x.toBits >>> 63 == 1

def pow2 (k : Int) : Float := if k ≥ 0 then (2.0 : Float) ^ k.toNat.toFloat else 1.0 / (2.0 : Float) ^ (-k).toNat.toFloat

def f16ToFloat (b : Nat) : Float :=
  let s := (b >>> 15) % 2
  let e := (b >>> 10) % 32
  let m := b % 1024
  let mag : Float :=
    if e == 0 then m.toFloat * pow2 (-24)
    else if e == 31 then (if m == 0 then 1.0 / 0.0 else 0.0 / 0.0)
    else (1.0 + m.toFloat / 1024.0) * pow2 ((e : Int) - 15)
  if s == 1 then -mag else mag

/-- Round a non-negative value to the nearest integer, ties to even (exact for y < 2^52). -/
def rne (y : Float) : Nat :=
  let r := y.floor
  let d := y - r
  let n := r.toUInt64.toNat
  if d > 0.5 then n + 1 else if d < 0.5 then n else if n % 2 == 0 then n else n + 1

def floatToF16 (x : Float) : Nat :=
  if x.isNaN then 0x7E00 else
  let s := if x < 0.0 || (x == 0.0 && (1.0 / x) < 0.0) then 0x8000 else 0
  let a := x.abs
  if a.isInf then s + 0x7C00 else
  if a < pow2 (-14) then                     -- subnormal: units of 2^-24
    let q := rne (a * pow2 24)
    s + q                                     -- q = 1024 rolls into the smallest normal
  else
    let (fr, e) := a.frExp                    -- a = fr * 2^e, 0.5 <= fr < 1
    let ex : Int := e - 1                     -- a = (2 fr) * 2^ex, 1 <= 2 fr < 2
    let q := rne ((fr * 2.0 - 1.0) * 1024.0)
    let (q, ex) := if q == 1024 then (0, ex + 1) else (q, ex)
    if ex > 15 then s + 0x7C00 else s + (ex + 15).toNat * 1024 + q

/-- A minifloat format: sign bit, exponent and mantissa widths, bias, and whether the all-ones
exponent encodes infinity and NaN (IEEE-like), only NaN with an all-ones mantissa (`FN`), or nothing. -/
structure Mini where
  signed : Bool
  eb : Nat
  mb : Nat
  bias : Int
  special : Nat   -- 0: IEEE inf/NaN; 1: NaN only at all-ones (FN, FNU); 2: no special values

def miniOf : String → Option Mini
  | "f8E4M3FN" => some ⟨true, 4, 3, 7, 1⟩
  | "f8E5M2" => some ⟨true, 5, 2, 15, 0⟩
  | "f8E8M0FNU" => some ⟨false, 8, 0, 127, 1⟩
  | "f8E5M3FNU" => some ⟨false, 5, 3, 15, 1⟩
  | "f4E2M1FN" => some ⟨true, 2, 1, 1, 2⟩
  | _ => none

def Mini.width (f : Mini) : Nat := (if f.signed then 1 else 0) + f.eb + f.mb

def Mini.isNaN (f : Mini) (b : Nat) : Bool :=
  let e := (b >>> f.mb) % 2 ^ f.eb
  let m := b % 2 ^ f.mb
  match f.special with
  | 0 => e == 2 ^ f.eb - 1 && m != 0
  | 1 => e == 2 ^ f.eb - 1 && m == 2 ^ f.mb - 1
  | _ => false

def Mini.decode (f : Mini) (b : Nat) : Float :=
  let neg := f.signed && (b >>> (f.eb + f.mb)) % 2 == 1
  let e := (b >>> f.mb) % 2 ^ f.eb
  let m := b % 2 ^ f.mb
  let mag : Float :=
    if f.isNaN b then 0.0 / 0.0
    else if f.special == 0 && e == 2 ^ f.eb - 1 then 1.0 / 0.0
    else if e == 0 && f.mb > 0 then m.toFloat * pow2 (1 - f.bias - f.mb)
    else (1.0 + m.toFloat / (2 ^ f.mb).toFloat) * pow2 ((e : Int) - f.bias)
  if neg then -mag else mag

/-- Round to the nearest representable value (ties to an even code), by search over the codes, with
NVIDIA's `satfinite` conversion rule for these formats (Tile IR 13.5, Floating-Point Conversion Semantics):
a magnitude beyond the largest finite value, infinity included, gives the largest finite value of its
sign; NaN stays NaN, except in `f4E2M1FN`, which has none and takes the largest positive value; a negative
value in an unsigned format, an undefined value there, gives NaN. `% 2 ^ width` is the identity on these
codes and bounds the result for proofs. Executable model only (MD-15). -/
def Mini.encode (f : Mini) (x : Float) : Nat :=
  let codes := (List.range (2 ^ f.width)).filter fun c => !f.isNaN c && !(f.decode c).isInf
  let nan := (List.range (2 ^ f.width)).find? (f.isNaN) |>.getD 0
  -- the largest finite value's code
  let top := codes.foldl (fun t c => if f.decode c > f.decode t then c else t) 0
  let r :=
    if x.isNaN then (if f.special == 2 then top else nan)
    else if x.abs > f.decode top then
      (if x < 0.0 then (if f.signed then 2 ^ (f.eb + f.mb) + top else nan) else top)
    else
      let best := codes.foldl (fun (acc : Option (Nat × Float)) c =>
        let d := (f.decode c - x).abs
        match acc with
        | none => some (c, d)
        | some (c0, d0) => if d < d0 || (d == d0 && c % 2 == 0 && c0 % 2 == 1) then some (c, d) else acc) none
      let c := (best.map (·.1)).getD 0
      -- a zero result keeps the sign of the input in a signed format
      if f.signed && signBit x && f.decode c == 0.0 then 2 ^ (f.eb + f.mb) + c else c
  r % 2 ^ f.width

def decode (e : ElemTy) (b : Nat) : Float :=
  match e with
  | .float n => match miniOf n with
    | some f => f.decode b
    | none => decodeStd e b
  | _ => decodeStd e b

where decodeStd (e : ElemTy) (b : Nat) : Float :=
  match e with
  | .float "f64" => Float.ofBits b.toUInt64
  | .float "f16" => f16ToFloat b
  | .float "bf16" => (Float32.ofBits (b * 65536).toUInt32).toFloat
  | _ => (Float32.ofBits b.toUInt32).toFloat

def roundBits32 (bits : Nat) (drop : Nat) : Nat :=
  -- round an f32 bit pattern to fewer mantissa bits (round to nearest even), used for bf16 and tf32
  let lsb := (bits >>> drop) % 2
  let half := 2 ^ (drop - 1) - 1
  ((bits + half + lsb) >>> drop) <<< drop

def encode (e : ElemTy) (x : Float) : Nat :=
  match e with
  | .float n => match miniOf n with
    | some f => f.encode x
    | none => encodeStd e x
  | _ => encodeStd e x

where encodeStd (e : ElemTy) (x : Float) : Nat :=
  match e with
  | .float "f64" => x.toBits.toNat
  | .float "f16" => floatToF16 x
  | .float "bf16" =>
    let b := x.toFloat32.toBits.toNat
    if (x.toFloat32).isNaN then 0x7FC0 else (roundBits32 b 16 % 2 ^ 32) / 65536
  | .float "tf32" => roundBits32 x.toFloat32.toBits.toNat 13 % 2 ^ 32
  | _ => x.toFloat32.toBits.toNat

/-- NVIDIA `maxf`/`minf`: +0.0 is greater than -0.0. -/
def fmaxNum (a b : Float) : Float :=
  if a.isNaN then b else if b.isNaN then a else if a == b then (if signBit a then b else a) else if a > b then a else b
def fminNum (a b : Float) : Float :=
  if a.isNaN then b else if b.isNaN then a else if a == b then (if signBit a then a else b) else if a < b then a else b

def execArith (name : String) (e : ElemTy) (xs : List Nat) : Nat :=
  let v := xs.map (decode e)
  let a := v.getD 0 0.0
  let b := v.getD 1 0.0
  let c := v.getD 2 0.0
  let r : Float := match name with
    | "addf" => a + b | "subf" => a - b | "mulf" => a * b | "divf" => a / b
    | "negf" => -a | "absf" => a.abs | "fma" => a * b + c
    | "maxf" => fmaxNum a b | "minf" => fminNum a b
    | "exp" => a.exp | "exp2" => (2.0 : Float) ^ a | "log" => a.log | "log2" => a.log2
    | "sqrt" => a.sqrt | "rsqrt" => 1.0 / a.sqrt | "tanh" => a.tanh | "tan" => a.tan
    | "sin" => a.sin | "cos" => a.cos | "sinh" => a.sinh | "cosh" => a.cosh
    | "ceil" => a.ceil | "floor" => a.floor | "atan2" => Float.atan2 a b
    | "fpowf" => a ^ b
    -- remf: the sign of the dividend, |result| < |divisor| (C fmod). Executable model only, and
    -- computed through division, so not bit-exact for large quotients; proofs treat floats as
    -- uninterpreted (MD-15).
    | "remf" =>
      let q := a / b
      let r := a - b * (if q ≥ 0 then q.floor else q.ceil)
      -- a zero result keeps the dividend's sign (`a * 0` is -0 for negative or -0 dividends)
      if r == 0 then a * 0 else r
    -- fpowi: the exponent operand is an integer, passed as a 64-bit two's complement pattern
    | "fpowi" =>
      let n := xs.getD 1 0
      let ni : Int := if n ≥ 2 ^ 63 then (n : Int) - 2 ^ 64 else n
      a ^ (if ni < 0 then -((-ni).toNat.toFloat) else ni.toNat.toFloat)
    | _ => 0.0 / 0.0
  encode e r

def execCmp (pred : String) (e : ElemTy) (x y : Nat) : Bool :=
  let a := decode e x
  let b := decode e y
  match pred with
  | "equal" => a == b | "not_equal" => a != b | "less_than" => a < b
  | "less_than_or_equal" => a ≤ b | "greater_than" => a > b | "greater_than_or_equal" => a ≥ b
  | _ => false

/-- Toward zero; `none` for NaN, infinity and magnitudes of `2 ^ 64` or more (beyond every target; the
caller checks the target's range). Below `2 ^ 64` an integral `Float` converts exactly. -/
def execToInt (e : ElemTy) (x : Nat) : Option Int :=
  let a := decode e x
  if a.isNaN || a.isInf then none else
  let t := if a < 0.0 then -((-a).floor) else a.floor
  if t.abs ≥ 18446744073709551616.0 then none
  else some (if t < 0.0 then -((-t).toUInt64.toNat : Int) else t.toUInt64.toNat)

/-- `mmaf` in `Float`; `mmai` (integer operands) exactly, reading the operands as signed and wrapping
to the accumulator's width (the model does not see `signedness_lhs`/`signedness_rhs`, MD-15). -/
def execMma (ea ec : ElemTy) (m k n : Nat) (A B C : Array Nat) : Array Nat :=
  (Array.range (m * n)).map fun idx =>
    let i := idx / n
    let j := idx % n
    match ea with
    | .int wa =>
      let s : Int := (List.range k).foldl (fun acc t => acc + toSigned wa A[i * k + t]! * toSigned wa B[t * n + j]!) 0
      ofInt ec.width (s + toSigned ec.width C[idx]!)
    | _ =>
      let s := (List.range k).foldl (fun acc t => acc + decode ea A[i * k + t]! * decode ea B[t * n + j]!) 0.0
      encode ec (s + decode ec C[idx]!)

/-- `mmaf_scaled`: each operand element is scaled by the scale of its block of `k / ks` elements along K. -/
def execMmaS (ea es : ElemTy) (m k n ks : Nat) (A B C SA SB : Array Nat) : Array Nat :=
  let v := k / ks
  (Array.range (m * n)).map fun idx =>
    let i := idx / n
    let j := idx % n
    let s := (List.range k).foldl (fun acc t =>
      acc + decode ea A[i * k + t]! * decode es SA[i * ks + t / v]! * decode ea B[t * n + j]! * decode es SB[(t / v) * n + j]!) 0.0
    encode (.float "f32") (s + decode (.float "f32") C[idx]!)

/-- The operation name of a float key (`Exec.floatKey`): the text before the first `+`. -/
def baseKey (k : String) : String := (k.splitOn "+").headD k

def keyHas (k a : String) : Bool := (k.splitOn "+").contains a

/-- `execModel` reads the name and two value attributes of a key: `propagate_nan` for `maxf`/`minf`
(IEEE maximum instead of maximumNumber) and the ordering of `cmpf`. Rounding modes and flush-to-zero are
not modeled numerically; proofs quantify over every float model. -/
def execArithK (k : String) (e : ElemTy) (xs : List Nat) : Nat :=
  let n := baseKey k
  if keyHas k "nan" && (n == "maxf" || n == "minf") && (xs.any fun x => (decode e x).isNaN) then
    encode e (0.0 / 0.0)
  else execArith n e xs

/-- With a NaN operand an unordered comparison is true and an ordered one false, whatever the predicate
(NVIDIA `cmpf`). -/
def execCmpK (k : String) (e : ElemTy) (x y : Nat) : Bool :=
  if (decode e x).isNaN || (decode e y).isNaN then keyHas k "#cuda_tile.comparison_ordering<unordered>"
  else execCmp (baseKey k) e x y

def execModel : FloatModel where
  arith := execArithK
  cmp := execCmpK
  conv := fun from_ to x => encode to (decode from_ x)
  ofInt := fun e i => encode e (Float.ofInt i)
  toInt := execToInt
  mma := fun ea ec m k n A B C => execMma ea ec m k n A B C
  mmaS := execMmaS

end TIV.Sem
