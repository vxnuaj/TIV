/-
Semantics of TIV-Core-13.5 (spec §4 including §4.6, §5.1, modeling decisions §5.4).

`run fm o fuel prog launch` executes a kernel for every tile block of the launch, threading a memory
and an event trace. It is parameterized by
* `fm : FloatModel`, the uninterpreted float/MMA functions (MD-15), and
* `o : Oracle`, which fixes every nondeterministic choice: the value returned by each read event,
  each unspecified lane value (MD-3), and each reduction order (MD-16).
The canonical oracle reads the current memory, returns 0 for unspecified lanes, and reduces left to
right. The executable interpreter is `run` with the canonical oracle, so it is derived from the
specification by construction.

The definition is total: every recursive call consumes fuel, and running out is `unsupported`.
Immediate undefined behavior raises `Fail.ub`. Deferred undefined behavior is per-lane poison
(MD-2, MD-6, MD-12, MD-15) that becomes `Fail.ub` where it reaches a non-pure use.
-/
import Std
import TIV.Syntax
import TIV.Parse
import TIV.Sem.Value
import TIV.Sem.Memory
import TIV.Sem.Float
import TIV.Sem.Eff

namespace TIV.Sem

open TIV

/-- Per-block context: the tile block id and the grid size. -/
structure Ctx where
  blk : Nat
  grid : Nat

abbrev M := Eff

/-- Pure operations run in `PM`: they can fail (immediate UB or unsupported) but cannot touch
memory, the trace or the oracle. Purity is a matter of typing. -/
abbrev PM := Except Fail

instance : MonadLift PM Eff where
  monadLift
    | .ok a => .ret a
    | .error e => .fail e.pure

def ub (m : String) : PM α := .error (.ub m)
def unsup (m : String) : PM α := .error (.unsupported m)

abbrev Env := Std.HashMap String Val

inductive Ctrl where
  | next
  | ret
  | yld (vs : List Val)
  | cont (vs : List Val)
  | brk (vs : List Val)
  deriving Inhabited

/-! ### Attribute decoding -/

def attrV (o : Op) (k : String) : Option String := (o.attr? k).join

/-- `#cuda_tile.signedness<signed>` ↦ `signed`. -/
def enumV (o : Op) (k : String) : Option String :=
  (attrV o k).map fun v => ((((v.splitOn "<").getLast?).getD v).splitOn ">").head?.getD v

def isSigned (o : Op) : Bool := enumV o "signedness" != some "unsigned"

/-- The key under which the float model sees a float operation: its name, followed by the attributes
that change its value (NVIDIA Tile IR 13.5, Operations): a rounding mode other than the default
`nearest_even`, `flush_to_zero` and `propagate_nan`. Distinct attribute variants of one operation are
thus distinct functions of the float model, so a GPU on which they differ is still a float model
(`docs/fidelity.md`). Raw attribute text keeps the key cheap to compute. -/
def floatKey (o : Op) : String :=
  let rm := match attrV o "rounding_mode" with
    | some v => if v == "#cuda_tile.rounding<nearest_even>" then "" else "+" ++ v
    | none => ""
  o.short ++ rm ++ (if (o.attr? "flush_to_zero").isSome then "+ftz" else "") ++
    (if (o.attr? "propagate_nan").isSome then "+nan" else "")

/-- The key under which the float model sees a `cmpf` predicate: the predicate, followed by the
comparison ordering (ordered or unordered NaN handling) when present. -/
def cmpKey (o : Op) (pred : String) : String :=
  match attrV o "comparison_ordering" with
  | some v => pred ++ "+" ++ v
  | none => pred

/-- Digits of a character run, as a natural number (`none` if empty or not all digits). -/
def natOfDigits? : List Char → Option Nat
  | [] => none
  | cs => cs.foldl (fun acc c => acc.bind fun a => if c.isDigit then some (a * 10 + (c.toNat - '0'.toNat)) else none) (some 0)

/-- `String.toInt?` on a run of digits and `-`: an optional leading `-`, then digits. -/
def intOfChars? : List Char → Option Int
  | '-' :: ds => (natOfDigits? ds).map fun n => -(n : Int)
  | ds => (natOfDigits? ds).map Int.ofNat

/-- Split at every separator character, keeping empty pieces (as `String.split`). -/
def splitChars (p : Char → Bool) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs => if p c then [] :: splitChars p cs else match splitChars p cs with
    | t :: ts => (c :: t) :: ts
    | [] => [[c]]

/-- The integers in a string: maximal runs of digits and `-` that parse as integers. Defined on the
character list (the earlier `String.split`/`toInt?` form gave the same result on every attribute string
of the corpus) because `decide_cbv` evaluates it far faster. -/
def numbersIn (s : String) : List Int :=
  (splitChars (fun c => !(c.isDigit || c == '-')) s.toList).filterMap intOfChars?

def segsOf (o : Op) : List Nat :=
  match attrV o "operandSegmentSizes" with
  | some v => ((v.splitOn ":").getD 1 "" |> numbersIn).map Int.toNat
  | none => []

def splitSegs {α} (segs : List Nat) (xs : List α) : List (List α) :=
  (segs.foldl (fun (acc : List (List α) × List α) n => (acc.1 ++ [acc.2.take n], acc.2.drop n)) ([], xs)).1

/-- Scalar tokens of a `dense<...>` or identity list, as strings. -/
def scalarTokens (body : String) : List String :=
  (body.split (fun c => c == '[' || c == ']' || c == ',' || c == ' ')).toList.map (·.toString) |>.filter (!·.isEmpty)

/-- Decimal float literal to binary64 (via exact rational conversion). -/
def parseDecimal (t : String) : Option Float := do
  let (neg, t) := if t.startsWith "-" then (true, (t.drop 1).toString) else (false, if t.startsWith "+" then (t.drop 1).toString else t)
  let (mant, ex) := match t.splitOn "e" with
    | [m, e] => (m, e.toInt?.getD 0)
    | _ => match t.splitOn "E" with | [m, e] => (m, e.toInt?.getD 0) | _ => (t, 0)
  let (ip, fp) := match mant.splitOn "." with | [a, b] => (a, b) | _ => (mant, "")
  let digits := ip ++ fp
  let n ← digits.toNat?
  let e : Int := ex - fp.length
  let v := if e ≥ 0 then Float.ofScientific (n * 10 ^ e.toNat) false 0 else Float.ofScientific n true (-e).toNat
  return if neg then -v else v

/-- A decimal literal `[+-]digits[.digits][(e|E)[+-]digits]` as (negative, digits, decimal exponent),
on characters (no `Float`), so that the kernel can evaluate it. -/
def decParts (cs : List Char) : Option (Bool × Nat × Int) :=
  let (neg, cs) := match cs with
    | '-' :: r => (true, r) | '+' :: r => (false, r) | r => (false, r)
  let ip := cs.takeWhile Char.isDigit
  let r := cs.dropWhile Char.isDigit
  let (fp, r) := match r with
    | '.' :: r' => (r'.takeWhile Char.isDigit, r'.dropWhile Char.isDigit)
    | _ => ([], r)
  let ex : Option Int := match r with
    | [] => some 0
    | c :: r' =>
      if c == 'e' || c == 'E' then
        let (sg, ds) := match r' with | '-' :: d => (-1, d) | '+' :: d => (1, d) | d => (1, d)
        if !ds.isEmpty && ds.all Char.isDigit then
          some (sg * ((ds.foldl (fun a c => a * 10 + (c.toNat - 48)) 0 : Nat) : Int))
        else none
      else none
  let digits := ip ++ fp
  if digits.isEmpty then none else
  ex.map fun x => (neg, digits.foldl (fun a c => a * 10 + (c.toNat - 48)) 0, x - fp.length)

/-- `n * 10 ^ e10`, rounded to nearest (ties to even) in the IEEE binary format with `eb` exponent bits and
`mb` mantissa bits: its bit pattern (overflow gives infinity). -/
def roundDecRaw (neg : Bool) (n : Nat) (e10 : Int) (eb mb : Nat) : Nat :=
  let sign := if neg then 2 ^ (eb + mb) else 0
  if n = 0 then sign else
  let p := if e10 ≥ 0 then n * 10 ^ e10.toNat else n
  let q := if e10 ≥ 0 then 1 else 10 ^ (-e10).toNat
  let bias : Int := 2 ^ (eb - 1) - 1
  -- floor (log2 (p / q))
  let g : Int := (Nat.log2 p : Int) - (Nat.log2 q : Int)
  let e2 : Int := if g ≥ 0 then (if p ≥ q * 2 ^ g.toNat then g else g - 1)
    else (if p * 2 ^ (-g).toNat ≥ q then g else g - 1)
  let E : Int := max e2 (1 - bias)
  let k : Int := (mb : Int) - E
  let num := if k ≥ 0 then p * 2 ^ k.toNat else p
  let den := if k ≥ 0 then q else q * 2 ^ (-k).toNat
  let N0 := num / den
  let rem := num % den
  let N := if 2 * rem > den || (2 * rem == den && N0 % 2 == 1) then N0 + 1 else N0
  let (N, E) := if N ≥ 2 ^ (mb + 1) then (N / 2, E + 1) else (N, E)
  if E > bias then sign + (2 ^ eb - 1) * 2 ^ mb
  else if N < 2 ^ mb then sign + N
  else sign + (E + bias).toNat * 2 ^ mb + (N - 2 ^ mb)

/-- `roundDecRaw`; `% 2 ^ 64` is the identity on the formats of `decFormat` (at most 64 bits) and bounds
the result for proofs. -/
def roundDec (neg : Bool) (n : Nat) (e10 : Int) (eb mb : Nat) : Nat := roundDecRaw neg n e10 eb mb % 2 ^ 64

/-- Exponent and mantissa bits of the formats whose decimal literals are rounded exactly. -/
def decFormat : String → Option (Nat × Nat)
  | "f16" => some (5, 10)
  | "bf16" => some (8, 7)
  | "f32" => some (8, 23)
  | "f64" => some (11, 52)
  | _ => none

/-- A hex digit's value. -/
def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The value of a nonempty string of hex digits. -/
def hexVal? (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else cs.foldlM (fun acc c => (hexDigit c).map (acc * 16 + ·)) 0

/-- `n * 10 ^ e10` (`n > 0`) rounded to nearest, ties to even, in a minifloat format, as MLIR's `APFloat`
parses a literal. `none` where the result is not a finite value of the format: a negative value in an
unsigned format, zero in a format without zero (`f8E8M0FNU`), or overflow in a format without
infinities. Those literals are rejected rather than guessed. -/
def roundMini (f : Mini) (neg : Bool) (n : Nat) (e10 : Int) : Option Nat :=
  let sign := if neg then 2 ^ (f.eb + f.mb) else 0
  if neg && !f.signed then none else
  if n = 0 then (if f.mb = 0 then none else some sign) else
  let p := if e10 ≥ 0 then n * 10 ^ e10.toNat else n
  let q := if e10 ≥ 0 then 1 else 10 ^ (-e10).toNat
  let g : Int := (Nat.log2 p : Int) - (Nat.log2 q : Int)
  let e2 : Int := if g ≥ 0 then (if p ≥ q * 2 ^ g.toNat then g else g - 1)
    else (if p * 2 ^ (-g).toNat ≥ q then g else g - 1)
  -- smallest exponent: subnormals below `1 - bias`; a format without mantissa bits has none
  let minE : Int := if f.mb = 0 then -f.bias else 1 - f.bias
  let E : Int := max e2 minE
  let k : Int := (f.mb : Int) - E
  let num := if k ≥ 0 then p * 2 ^ k.toNat else p
  let den := if k ≥ 0 then q else q * 2 ^ (-k).toNat
  let N0 := num / den
  let rem := num % den
  let N := if 2 * rem > den || (2 * rem == den && N0 % 2 == 1) then N0 + 1 else N0
  let (N, E) := if N ≥ 2 ^ (f.mb + 1) then (N / 2, E + 1) else (N, E)
  if N = 0 then (if f.mb = 0 then none else some sign) else
  -- largest exponent: IEEE-like formats reserve the all-ones exponent; `FN` formats reserve only the
  -- all-ones pattern (NaN); formats without special values reserve nothing
  let maxE : Int := if f.special == 0 then f.bias else 2 ^ f.eb - 1 - f.bias
  if E > maxE || (f.special == 1 && E == maxE && N == 2 ^ (f.mb + 1) - 1) then
    (if f.special == 0 then some (sign + (2 ^ f.eb - 1) * 2 ^ f.mb) else none)
  else if N < 2 ^ f.mb then some (sign + N)
  else some (sign + (E + f.bias).toNat * 2 ^ f.mb + (N - 2 ^ f.mb))

/-- The storage bits of a decimal float literal of format `n`, rounded exactly (MLIR parses literals with
`APFloat`, nearest-even). TF32 is IEEE-like with 8 exponent and 10 mantissa bits, stored in the top
19 bits of 32 (spec §7.3.1). `none` for a format or literal not decoded exactly. -/
def floatLit (n : String) (cs : List Char) : Option Nat := do
  let (neg, m, x) ← decParts cs
  if n == "tf32" then some (roundDecRaw neg m x 8 10 * 2 ^ 13) else
  match decFormat n with
  | some (eb, mb) => some (roundDecRaw neg m x eb mb)
  | none => match miniOf n with
    | some f => roundMini f neg m x
    | none => none

/-- The bits of a hex literal: MLIR's bit pattern of the element type, which for TF32 is the compact
19-bit code (stored shifted to the top of 32 bits). `none` past the type's width. -/
def hexLit (e : ElemTy) (v : Nat) : Option Nat :=
  match e with
  | .float "tf32" => if v < 2 ^ 19 then some (v * 2 ^ 13) else none
  | _ => if v < 2 ^ e.width then some v else none

/-- The bits of a literal before the final bound. Integers must lie in `[-2^(w-1), 2^w)`, as MLIR
requires of a signless integer literal. -/
def literalRaw (e : ElemTy) (t : String) : Option Nat :=
  if t == "true" then some 1 else if t == "false" then some 0 else
  if t.startsWith "0x" || t.startsWith "0X" then (hexVal? (t.drop 2).toString.toList).bind (hexLit e)
  else match e with
    | .float n => floatLit n t.toList
    | _ => t.toInt?.bind fun v =>
      if -((2 : Int) ^ (e.width - 1)) ≤ v ∧ v < (2 : Int) ^ e.width then some (ofInt e.width v) else none

/-- The bits of a literal of element type `e`, exact for every supported type; `none` for a literal that
is not decoded exactly. `% 2 ^ 64` is the identity on every result (at most 64 bits) and bounds it for
proofs. -/
def literalBits (e : ElemTy) (t : String) : Option Nat := (literalRaw e t).map (· % 2 ^ 64)

/-! ### Tile helpers -/

/-- Total: a non-tile only reaches a tile position in ill-typed programs, which the type checker
rejects; the default keeps pure operations free of spurious failures. -/
def Val.tileD : Val → Tile
  | .tile t => t
  | _ => default

def asTile (v : Val) : PM Tile := pure v.tileD

def _root_.TIV.Ty.tileD : Ty → List Nat × ElemTy
  | .tile s e => (s, e)
  | _ => ([], .int 32)

def tyTile (t : Ty) : PM (List Nat × ElemTy) := pure t.tileD

def noPoison (what : String) (t : Tile) : PM Unit :=
  if t.lanes.any Lane.isPoison then ub s!"poison reached {what} (MD-2)" else pure ()

def scalarBits (what : String) (t : Tile) : PM Nat := do
  noPoison what t
  pure t.lanes[0]!.bits

/-- The bits of an `if` condition: a single non-poison lane (a scalar `tile<i1>` in well-typed
programs). -/
def condBit (t : Tile) : PM Nat :=
  if t.lanes.size = 1 then scalarBits "an if condition" t else ub "an if condition must be a scalar"

def lift2 (f : Nat → Nat → Lane) : Lane → Lane → Lane
  | .v a, .v b => f a b
  | _, _ => .poison

def zipLanes (a b : Tile) (f : Lane → Lane → Lane) : Array Lane :=
  (a.lanes.zip b.lanes).map fun (x, y) => f x y

def intBin (name flag : String) (w : Nat) (a b : Nat) : Lane :=
  let sa := toSigned w a
  let sb := toSigned w b
  let (rs, ru) : Int × Int := match name with
    | "addi" => (sa + sb, (a : Int) + b)
    | "subi" => (sa - sb, (a : Int) - b)
    | "muli" => (sa * sb, (a : Int) * b)
    | "andi" => (0, (a &&& b : Nat))
    | "ori" => (0, (a ||| b : Nat))
    | _ => (0, (a ^^^ b : Nat))
  let lo : Int := -(2 ^ (w - 1) : Int)
  let hi : Int := (2 ^ (w - 1) : Int)
  let sw := !(lo ≤ rs && rs < hi)
  let uw := !(0 ≤ ru && ru < (2 ^ w : Int))
  let bad := ((flag == "no_signed_wrap" || flag == "no_wrap") && sw) || ((flag == "no_unsigned_wrap" || flag == "no_wrap") && uw)
  if bad then .poison else .v (ofInt w ru)

def cmpPred (pred : String) (x y : Int) : Bool :=
  match pred with
  | "equal" => x == y | "not_equal" => x != y | "less_than" => x < y
  | "less_than_or_equal" => x ≤ y | "greater_than" => x > y | "greater_than_or_equal" => x ≥ y
  | _ => false

def interp (signed : Bool) (w x : Nat) : Int := if signed then toSigned w x else x

/-- Integer division with rounding mode (`zero`, `negative_inf`, `positive_inf`). -/
def divRound (mode : String) (p q : Int) : Int :=
  let t := p.tdiv q
  let r := p - t * q
  if r == 0 then t
  else if mode == "positive_inf" && (p < 0) == (q < 0) then t + 1
  else if mode == "negative_inf" && (p < 0) != (q < 0) then t - 1
  else t

/-! ### Memory -/

def rd (addr : Nat) (elem : ElemTy) (deps : List Nat) : M Nat := .read addr elem deps .ret
def wr (addr : Nat) (elem : ElemTy) (v : Nat) (deps : List Nat) : M Unit := .write addr elem v deps (.ret ())
def freshInst : M Nat := .fresh .ret
/-- An access with ordering attributes: the `attr` effect tags exactly the next access. -/
def rdA (a : MemAttr) (addr : Nat) (elem : ElemTy) (deps : List Nat) : M Nat := .attr a (.read addr elem deps .ret)
def wrA (a : MemAttr) (addr : Nat) (elem : ElemTy) (v : Nat) (deps : List Nat) : M Unit :=
  .attr a (.write addr elem v deps (.ret ()))
def unspecValue : M Nat := .unspec .ret

/-- A value read from memory as element type `e`: an `i1` byte reads as 0 or 1 (MD-7). -/
def i1Read (e : ElemTy) (r : Nat) : Nat := if e == .int 1 then (if r != 0 then 1 else 0) else r

theorem i1Read_zero (e : ElemTy) : i1Read e 0 = 0 := by unfold i1Read; split <;> rfl

theorem i1Read_ne (e : ElemTy) (r : Nat) (h : (e == .int 1) = false) : i1Read e r = r := by simp [i1Read, h]

/-- The writes of `store_ptr_tko`, lane by lane; the stored value is read only through
`v.lanes[i]!` (`Meta.storeLanes_ref`). -/
def laneActive (m : Option Tile) (i : Nat) : Bool :=
  match m with | some t => t.lanes[i]!.bits % 2 == 1 | none => true

def storeLane (p : Tile) (l : Lane) (pe : ElemTy) (deps : List Nat) (i : Nat) : M Unit :=
  match l with
  | .poison => liftM (ub "poison reached a stored value (MD-2)" : PM Unit)
  | .v x => wr p.lanes[i]!.bits pe (if pe == .int 1 then x % 2 else x) deps

def storeLanes (p v : Tile) (m : Option Tile) (pe : ElemTy) (deps : List Nat) : List Nat → M Unit
  | [] => pure ()
  | i :: is => do
    if laneActive m i then storeLane p v.lanes[i]! pe deps i
    storeLanes p v m pe deps is

/-- The lanes of `load_ptr_tko`: a read per active lane, else the padding lane or an unspecified value. -/
def loadPtrLanes (p : Tile) (m pad : Option Tile) (pe : ElemTy) (deps : List Nat) : List Nat → Array Lane → M (Array Lane)
  | [], acc => pure acc
  | i :: is, acc => do
    let l ← if laneActive m i then do
        let raw ← rd p.lanes[i]!.bits pe deps
        pure (Lane.v (if pe == .int 1 then (if raw != 0 then 1 else 0) else raw))
      else match pad with
        | some t => pure t.lanes[i]!
        | none => do let u ← unspecValue; pure (Lane.v u)
    loadPtrLanes p m pad pe deps is (acc.push l)

/-- The lanes of `load_view_tko`: a read per in-bounds element (an `i1` byte reads as 0 or 1, MD-7, as
through a pointer), else padding or an unspecified value. -/
def loadViewLanes (e : ElemTy) (pad : Option Nat) (deps : List Nat) : List (Option Nat) → Array Lane → M (Array Lane)
  | [], acc => pure acc
  | a :: as, acc => do
    let l ← match a with
      | some ad => do let r ← rd ad e deps; pure (Lane.v (i1Read e r))
      | none => match pad with
        | some b => pure (Lane.v b)
        | none => do let u ← unspecValue; pure (Lane.v u)
    loadViewLanes e pad deps as (acc.push l)

/-- The writes of `store_view_tko`: one per in-bounds element. -/
def storeViewLanes (v : Tile) (addrs : Array (Option Nat)) (e : ElemTy) (deps : List Nat) : List Nat → M Unit
  | [] => pure ()
  | i :: is => do
    match addrs[i]! with
    | some ad =>
      match v.lanes[i]! with
      | .poison => liftM (ub "poison reached a stored value (MD-2)" : PM Unit)
      | .v x => wr ad e x deps
    | none => pure ()
    storeViewLanes v addrs e deps is

/-! #### Ordered accesses: the weak helpers above with every access tagged by `a` -/

def storeLanesA (a : MemAttr) (p v : Tile) (m : Option Tile) (pe : ElemTy) (deps : List Nat) : List Nat → M Unit
  | [] => pure ()
  | i :: is => do
    if laneActive m i then
      match v.lanes[i]! with
      | .poison => liftM (ub "poison reached a stored value (MD-2)" : PM Unit)
      | .v x => wrA a p.lanes[i]!.bits pe (if pe == .int 1 then x % 2 else x) deps
    storeLanesA a p v m pe deps is

def loadPtrLanesA (a : MemAttr) (p : Tile) (m pad : Option Tile) (pe : ElemTy) (deps : List Nat) : List Nat → Array Lane → M (Array Lane)
  | [], acc => pure acc
  | i :: is, acc => do
    let l ← if laneActive m i then do
        let raw ← rdA a p.lanes[i]!.bits pe deps
        pure (Lane.v (if pe == .int 1 then (if raw != 0 then 1 else 0) else raw))
      else match pad with
        | some t => pure t.lanes[i]!
        | none => do let u ← unspecValue; pure (Lane.v u)
    loadPtrLanesA a p m pad pe deps is (acc.push l)

def loadViewLanesA (a : MemAttr) (e : ElemTy) (pad : Option Nat) (deps : List Nat) : List (Option Nat) → Array Lane → M (Array Lane)
  | [], acc => pure acc
  | x :: xs, acc => do
    let l ← match x with
      | some ad => do let r ← rdA a ad e deps; pure (Lane.v (i1Read e r))
      | none => match pad with
        | some b => pure (Lane.v b)
        | none => do let u ← unspecValue; pure (Lane.v u)
    loadViewLanesA a e pad deps xs (acc.push l)

def storeViewLanesA (a : MemAttr) (v : Tile) (addrs : Array (Option Nat)) (e : ElemTy) (deps : List Nat) : List Nat → M Unit
  | [] => pure ()
  | i :: is => do
    match addrs[i]! with
    | some ad =>
      match v.lanes[i]! with
      | .poison => liftM (ub "poison reached a stored value (MD-2)" : PM Unit)
      | .v x => wrA a ad e x deps
    | none => pure ()
    storeViewLanesA a v addrs e deps is

def tokenDeps : List Val → List Nat
  | [.token d] => d
  | _ => []

/-- The checks `load_ptr_tko` makes before reading, and its result type. -/
def loadPtrPre (oty : Ty) (p : Tile) (ms pads ds : List Val) :
    PM (Option Tile × Option Tile × ElemTy × List Nat × List Nat × ElemTy) := do
  noPoison "a memory address" p
  let m ← match ms with
    | [v] => do noPoison "a mask" v.tileD; pure (some v.tileD)
    | _ => pure none
  let pad ← match pads with
    | [v] => do noPoison "a padding value" v.tileD; pure (some v.tileD)
    | _ => pure none
  let .ptr pe _ := p.elem | ub "load from a non-pointer tile"
  let (shape, e) ← tyTile oty
  pure (m, pad, pe, tokenDeps ds, shape, e)

def loadPtrStep (oty : Ty) (p : Tile) (ms pads ds : List Val) : M (List Val) := do
  let (m, pad, pe, deps, shape, e) ← liftM (loadPtrPre oty p ms pads ds)
  let inst ← freshInst
  let lanes ← loadPtrLanes p m pad pe deps (List.range p.lanes.size) #[]
  return [.tile { shape, elem := e, lanes }, .token (inst :: deps)]

/-- The checks `store_ptr_tko` makes before writing: address and mask free of poison, pointer element. -/
def storePre (p : Tile) (ms ds : List Val) : PM (Option Tile × ElemTy × List Nat) := do
  noPoison "a memory address" p
  let m ← match ms with
    | [x] => do noPoison "a mask" x.tileD; pure (some x.tileD)
    | _ => pure none
  let .ptr pe _ := p.elem | ub "store to a non-pointer tile"
  pure (m, pe, tokenDeps ds)

/-- A store whose value has a poison lane where it writes is undefined (MD-2). It fails before it
allocates its instance or writes any lane, so a failing store leaves no partial trace (spec §5.5). -/
def storeValOk (p v : Tile) (m : Option Tile) : PM Unit :=
  if (List.range p.lanes.size).any (fun i => laneActive m i && v.lanes[i]!.isPoison) then
    ub "poison reached a stored value (MD-2)"
  else pure ()

def viewValOk (v : Tile) (addrs : Array (Option Nat)) : PM Unit :=
  if (List.range addrs.size).any (fun i => addrs[i]!.isSome && v.lanes[i]!.isPoison) then
    ub "poison reached a stored value (MD-2)"
  else pure ()

/-- `store_ptr_tko` of value tile `v` through pointer tile `p` (mask and token operand segments). -/
def storeStep (p v : Tile) (ms ds : List Val) : M (List Val) := do
  let (m, pe, deps) ← liftM (storePre p ms ds)
  liftM (storeValOk p v m)
  let inst ← freshInst
  storeLanes p v m pe deps (List.range p.lanes.size)
  return [.token (inst :: deps)]

/-- A gather/scatter view's element addresses (`Types.td`): along the sparse dimension, the element
indices of the index tile (stored in `idx` at that position); along the others, a contiguous block
from the element offset, which must lie in the tensor's extent. Out-of-range elements have no address;
an `inbounds` dimension must stay in range. -/
def gatherAddrs (pv : PartitionView) (sd : Nat) (idx : List Nat) (inb : List Bool) : PM (Array (Option Nat)) := do
  let tv := pv.tv
  let r := pv.tile.length
  let k := pv.tile[sd]!
  let off (d : Nat) : Nat := if d < sd then idx[d]! else idx[d + k - 1]!
  let sp (c : Nat) : Nat := idx[sd + c]!
  for d in [0:r] do
    -- the non-sparse indices must lie in the index space (the tensor's extent); the tile may run past it
    -- (Types.td, gather_scatter_view)
    if d != sd && off d ≥ tv.shape[d]! then ub "gather/scatter view index outside the index space"
    if inb.getD d false then
      if d == sd then
        if (List.range k).any (fun c => sp c ≥ tv.shape[d]!) then ub "inbounds guarantee violated"
      else if off d + pv.tile[d]! > tv.shape[d]! then ub "inbounds guarantee violated"
  let n := numel pv.tile
  return (Array.range n).map fun i =>
    let c := unflatten pv.tile i
    let tcoord := (List.range r).map fun d => if d == sd then sp c[d]! else off d + c[d]!
    if (tcoord.zip tv.shape).all (fun (x, s) => x < s) then
      some (tv.base + (tcoord.zip tv.strides).foldl (fun acc (x, st) => acc + x * st) 0 * tv.elem.size)
    else none

/-- The traversal step of view dimension `d`: the tile size for a partition view. -/
def viewStep (pv : PartitionView) (d : Nat) : Nat := if pv.steps.isEmpty then pv.tile[d]! else pv.steps[d]!

/-- Element addresses of a view tile; `none` for lanes outside the tensor view. -/
def viewAddrs (pv : PartitionView) (idx : List Nat) (inb : List Bool) : PM (Array (Option Nat)) := do
  if let some sd := pv.sparse then return ← gatherAddrs pv sd idx inb
  let tv := pv.tv
  let r := pv.tile.length
  for d in [0:r] do
    let dim := tv.shape[pv.dimMap[d]!]!
    let space := (dim + viewStep pv d - 1) / viewStep pv d
    if idx[d]! ≥ space then ub "partition view index outside the index space"
    if inb.getD d false && idx[d]! * viewStep pv d + pv.tile[d]! > dim then ub "inbounds guarantee violated"
  let n := numel pv.tile
  return (Array.range n).map fun i =>
    let c := unflatten pv.tile i
    let tcoord := (List.range tv.shape.length).map fun k =>
      match (List.range r).find? (fun d => pv.dimMap[d]! == k) with
      | some d => idx[d]! * viewStep pv d + c[d]!
      | none => 0
    if (tcoord.zip tv.shape).all (fun (x, s) => x < s) then
      some (tv.base + (tcoord.zip tv.strides).foldl (fun acc (x, st) => acc + x * st) 0 * tv.elem.size)
    else none

/-- View indices: scalars, and for a gather/scatter view the sparse dimension's index tile, flattened
in place. -/
def viewIdx (pv : PartitionView) (idxs : List Val) : PM (List Nat) :=
  if pv.sparse.isSome then do
    let ls ← idxs.mapM fun x => do noPoison "a view index" x.tileD; pure (x.tileD.lanes.toList.map Lane.bits)
    pure ls.flatten
  else idxs.mapM fun x => scalarBits "a view index" x.tileD

def inboundsOf (o : Op) (n : Nat) : List Bool :=
  match attrV o "inbounds" with
  | some v => ((v.splitOn ":").getD 1 "").splitOn "," |>.map (fun s => s.trimAscii.toString.startsWith "true") |>.take n
  | none => List.replicate n false

/-- A padding value's bits, exact for every format: in a low-precision format, -0.0 is the sign bit,
infinities are the all-ones exponent with a zero mantissa (IEEE-like formats only), and NaN is the
format's NaN pattern. Import admits only the padding values a format has (`Fragment.tyOk`). -/
def paddingRaw (pad : Option String) (e : ElemTy) : Option Nat :=
  let mini := match e with | .float n => miniOf n | _ => none
  match pad, mini with
  | none, _ => none
  | some "zero", _ => some 0
  | some "neg_zero", some f => some (2 ^ (f.eb + f.mb))
  | some "pos_inf", some f => some ((2 ^ f.eb - 1) * 2 ^ f.mb)
  | some "neg_inf", some f => some (2 ^ (f.eb + f.mb) + (2 ^ f.eb - 1) * 2 ^ f.mb)
  | some "nan", some f => some (((List.range (2 ^ f.width)).find? f.isNaN).getD 0)
  | some "neg_zero", none => some (encode e (-0.0))
  | some "nan", none => some (encode e (0.0 / 0.0))
  | some "pos_inf", none => some (encode e (1.0 / 0.0))
  | some "neg_inf", none => some (encode e (-1.0 / 0.0))
  | _, _ => some 0

/-- `paddingRaw`, bounded for proofs (`% 2 ^ 64` is the identity on every format's bits). -/
def paddingBits (pad : Option String) (e : ElemTy) : Option Nat := (paddingRaw pad e).map (· % 2 ^ 64)

/-! ### Assume predicates (MD-11: a false predicate is immediate undefined behavior) -/

def checkAssume (pred : String) (t : Tile) : PM Unit := do
  let w := t.elem.width
  let signed := match t.elem with | .int _ => true | _ => false
  let vals := t.lanes.toList.map (fun l => interp signed w l.bits)
  if pred.startsWith "#cuda_tile.bounded<" then
    let body := ((pred.drop "#cuda_tile.bounded<".length).toString.dropEnd 1).toString
    match body.splitOn "," |>.map (·.trimAscii.toString) with
    | [lo, hi] =>
      if lo != "?" then if vals.any (· < (lo.toInt?.getD 0)) then ub "assume bounded violated"
      if hi != "?" then if vals.any (· > (hi.toInt?.getD 0)) then ub "assume bounded violated"
    | _ => unsup s!"assume predicate {pred}"
  else if pred.startsWith "#cuda_tile.div_by<" then
    let nums := numbersIn pred
    match nums with
    | [d] => if vals.any (fun v => v % d != 0) then ub "assume div_by violated"
    | [d, every, along] =>
      let sh := t.shape
      for i in [0:t.lanes.size] do
        let c := unflatten sh i
        let pos := c[along.toNat]!
        let first := pos - pos % every.toNat
        let c0 := c.set along.toNat first
        let v0 := vals[flatten sh c0]!
        let step : Int := match t.elem with | .ptr p _ => p.size | _ => 1
        if v0 % d != 0 then ub "assume div_by violated"
        if vals[i]! != v0 + (pos - first : Nat) * step then ub "assume div_by (every/along) violated"
    | _ => unsup s!"assume predicate {pred}"
  else if pred.startsWith "#cuda_tile.same_elements<" then
    let groups := (numbersIn pred).map Int.toNat
    let sh := t.shape
    for i in [0:t.lanes.size] do
      let c := unflatten sh i
      let c0 := (c.zip groups).map fun (x, g) => if g == 0 then x else x - x % g
      if vals[i]! != vals[flatten sh c0]! then ub "assume same_elements violated"
  else unsup s!"assume predicate {pred}"

/-- `get_tensor_shape`: the tensor's extents as unsigned scalars; a dimension that does not fit the result
type is undefined behavior (Ops.td). -/
def tensorShapeStep (tv : TensorView) (outs : List Ty) : PM (List Val) := do
  if (tv.shape.zip outs).any (fun (s, t) => match t with | .tile _ e => decide (s ≥ 2 ^ e.width) | _ => false) then
    ub "get_tensor_shape: a dimension does not fit the result type"
  return (tv.shape.zip outs).map fun (s, t) => match t with
    | .tile _ e => .tile { shape := [], elem := e, lanes := #[.v (mask e.width s)] }
    | _ => .tile default

/-- `get_index_space_shape`: the view's index space, ceil(dim / traversal step) for partition and strided
views and the tensor's extent for a gather/scatter view (Types.td; `docs/fidelity.md`), as
unsigned scalars; a dimension that does not fit the result type is undefined behavior (Ops.td). -/
def indexShapeStep (pv : PartitionView) (outs : List Ty) : PM (List Val) := do
  let ext (d : Nat) : Nat :=
    let dim := pv.tv.shape[pv.dimMap[d]!]!
    if pv.sparse.isSome then dim else (dim + viewStep pv d - 1) / viewStep pv d
  if ((List.range pv.tile.length).zip outs).any (fun (d, t) => match t with
      | .tile _ e => decide (ext d ≥ 2 ^ e.width) | _ => false) then
    ub "get_index_space_shape: a dimension does not fit the result type"
  return ((List.range pv.tile.length).zip outs).map fun (d, t) => match t with
    | .tile _ e => .tile { shape := [], elem := e, lanes := #[.v (mask e.width (ext d))] }
    | _ => .tile default

/-- A multicast tensor view of `f16` or `bf16` elements, whose accesses carry extra preconditions (Types.td,
tensor_view): its packing dimension, the one dimension with a static element stride 1 (`none` when that
is not unique, which NVIDIA cannot compile). -/
def mcPack (ty : TensorViewTy) : Option (Option Nat) :=
  if ty.mc && (ty.elem == .float "f16" || ty.elem == .float "bf16") then
    let ss := ty.strides.getD []
    some (match (List.range ss.length).filter (fun i => ss[i]! == some 1) with
      | [p] => some p
      | _ => none)
  else none

/-- A multicast f16/bf16 partition view type whose tile extent in the packing dimension is odd: its
accesses are undefined behavior (Types.td). Static, from the type alone. -/
def mcTileOdd (p : PartitionViewTy) : Bool :=
  match mcPack p.tv with
  | some (some pk) =>
    let dm := p.dimMap.getD (List.range p.tile.length)
    (List.range p.tile.length).any (fun d => dm.getD d 0 == pk && p.tile[d]! % 2 != 0)
  | _ => false

/-- The checks of `assume` (MD-11). A tile: no poison operand, then the predicate on its elements. A tensor
view: only `div_by<d>`, on its base address (AttrDefs.td, DivBy). Other predicates on a view, and any
predicate on a partition view, are outside NVIDIA's rules for `assume`. -/
def assumeStep (pred : String) (v : Val) : PM Unit :=
  match v with
  | .tview tv =>
    match pred.startsWith "#cuda_tile.div_by<", numbersIn pred with
    | true, [d] => if tv.base % d.toNat != 0 then ub "assume div_by violated (tensor view base)" else pure ()
    | _, _ => unsup s!"assume predicate {pred} on a tensor view"
  | .pview _ => unsup "assume on a partition view"
  | _ => do
    let a ← asTile v
    noPoison "an assume operand" a
    checkAssume pred a

/-! ### Non-region operations -/

/-- Lane-wise application of a float operation (poison if any operand lane is poison). -/
def floatLanes (fm : FloatModel) (n : String) (ts : List Tile) : Tile :=
  let t0 := ts[0]!
  { t0 with lanes := (Array.range t0.lanes.size).map fun i =>
      let ls := ts.map (·.lanes[i]!)
      if ls.any Lane.isPoison then .poison else .v (fm.arith n t0.elem (ls.map Lane.bits)) }

/-- Strict reading of overflow flags (MD-2, `strict_ub`): some lane's flagged result is poison while its
unflagged result is not, so the flag itself is violated there. Lane by lane, so a poison lane elsewhere
(a poison operand, or an over-wide shift, MD-4) cannot hide a violation. -/
def flagViol (flagged plain : Array Lane) : Bool :=
  (flagged.zip plain).any fun (x, y) => x.isPoison && !y.isPoison

/-- The strict check's guard is false without an overflow flag. -/
theorem strict_none (b : Bool) : (b && ("none" != "none")) = false := by simp

/-- `shli` on one lane (MD-4: an amount at or above the width is poison; flags as for `muli`). -/
def shlLane (flag : String) (w x amt : Nat) : Lane :=
  if amt ≥ w then .poison else
  let full : Nat := x * 2 ^ amt
  let sfull : Int := toSigned w x * 2 ^ amt
  let uw := full ≥ 2 ^ w
  let sw := !(-(2 ^ (w - 1) : Int) ≤ sfull && sfull < (2 ^ (w - 1) : Int))
  if ((flag == "no_unsigned_wrap" || flag == "no_wrap") && uw) || ((flag == "no_signed_wrap" || flag == "no_wrap") && sw)
  then .poison else .v (mask w full)

/-- `trunci` on one lane. -/
def truncLane (flag : String) (wi w : Nat) : Lane → Lane
  | .poison => .poison
  | .v x =>
    let r := mask w x
    let nuw := r == x
    let nsw := toSigned w r == toSigned wi x
    if ((flag == "no_unsigned_wrap" || flag == "no_wrap") && !nuw) || ((flag == "no_signed_wrap" || flag == "no_wrap") && !nsw)
    then .poison else .v r

theorem truncLane_none (wi w x : Nat) : truncLane "none" wi w (.v x) = .v (mask w x) := by
  simp [truncLane]

/-- `negi` on one lane. -/
def negLane (flag : String) (w : Nat) : Lane → Lane
  | .v x =>
    let r := -(toSigned w x)
    if (flag == "no_signed_wrap" || flag == "no_wrap") && r ≥ (2 ^ (w - 1) : Int) then .poison else .v (ofInt w r)
  | .poison => .poison

def floatOpNames : List String :=
  ["addf", "subf", "mulf", "divf", "negf", "absf", "fma", "maxf", "minf", "exp", "exp2", "log", "log2",
   "sqrt", "rsqrt", "tanh", "tan", "sin", "cos", "sinh", "cosh", "ceil", "floor", "atan2", "fpowf"]

/-- A dense hex blob (`"0x…"`, the generic printer's form for large constants): little-endian element
bit patterns of `bytes` bytes each. -/
def hexBlob (t : String) (bytes : Nat) : Option (List Nat) := do
  let t := t.replace "\"" ""
  let hex ← (if t.startsWith "0x" || t.startsWith "0X" then some (t.drop 2).toString else none)
  let ds ← hex.toList.mapM hexDigit
  let bs := (List.range (ds.length / 2)).map fun i => ds[2 * i]! * 16 + ds[2 * i + 1]!
  if bytes == 0 || bs.length % bytes != 0 then none else
  some ((List.range (bs.length / bytes)).map fun i =>
    (List.range bytes).foldr (fun j acc => acc * 256 + bs[i * bytes + j]!) 0)

/-- Bytes per element in a dense hex blob: MLIR stores each element in its bit width rounded up to whole
bytes, so a TF32 element (19 bits) takes 3 bytes. -/
def blobBytes (e : ElemTy) : Nat := if e == .float "tf32" then 3 else max e.size 1

/-- The element bit patterns of a `dense<…>` attribute body: literals, or a hex blob (each element
decoded as a hex literal of the type). -/
def denseBits (e : ElemTy) (body : String) : Option (List Nat) :=
  let toks := scalarTokens body
  match toks with
  | [t] => if t.startsWith "\"0x" || t.startsWith "\"0X" then
      (hexBlob t (blobBytes e)).bind fun vs => vs.mapM fun v => (hexLit e v).map (· % 2 ^ 64)
    else (literalBits e t).map ([·])
  | _ => toks.mapM (literalBits e)

/-- The body of a `constant`'s `dense<…>` attribute. -/
def constBody (op : Op) : String :=
  match ((attrV op "value").getD "").splitOn "dense<" with
  | _ :: rest => ((("dense<".intercalate rest).splitOn ">").head?).getD ""
  | _ => ""

def constStep (op : Op) : PM (List Val) := do
  let outTy (k : Nat) : PM (List Nat × ElemTy) := tyTile (op.outs.getD k (.other "?"))
    let (shape, e) ← outTy 0
    let body := constBody op
    let bits ← match denseBits e body with
      | some b => pure b
      | none => unsup s!"constant literal {body.take 40}"
    let k := numel shape
    let bits := if bits.length == 1 then List.replicate k bits[0]! else bits
    if bits.length != k then unsup "constant shape mismatch"
    return [.tile { shape, elem := e, lanes := bits.toArray.map Lane.v }]

def pureStep (fm : FloatModel) (op : Op) (vals : List Val) : PM (List Val) := do
  let n := op.short
  let outTy (k : Nat) : PM (List Nat × ElemTy) := tyTile (op.outs.getD k (.other "?"))
  match n with
  | "constant" => constStep op
  | "iota" =>
    let (shape, e) ← outTy 0
    return [.tile (mkTile shape e (fun i => .v (mask e.width i)))]
  | "broadcast" =>
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    return [.tile (mkTile shape e fun i =>
      let c := unflatten shape i
      let src := (c.zip a.shape).map fun (x, d) => if d == 1 then 0 else x
      a.lanes[flatten a.shape src]!)]
  | "reshape" =>
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    return [.tile { shape, elem := e, lanes := a.lanes }]
  | "permute" =>
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let perm := ((attrV op "permutation").getD "" |>.splitOn ":" |>.getD 1 "" |> numbersIn).map Int.toNat
    return [.tile (mkTile shape e fun i =>
      let c := unflatten shape i
      let j := (List.range a.shape.length).map fun d => c[(perm.idxOf d)]!
      a.lanes[flatten a.shape j]!)]
  | "select" =>
    let c ← asTile vals[0]!
    let x ← asTile vals[1]!
    let y ← asTile vals[2]!
    -- select is pure: a poison condition lane yields a poison result lane (MD-2). A single-lane
    -- condition selects an operand whole, which equals the lane-wise result for well-typed programs.
    if c.lanes.size = 1 then
      match c.lanes[0]! with
      | .poison => return [.tile { x with lanes := x.lanes.map fun _ => .poison }]
      | .v b => return [if b % 2 == 1 then vals[1]! else vals[2]!]
    return [.tile { x with lanes := (Array.range x.lanes.size).map fun i =>
      match c.lanes[i]! with
      | .poison => .poison
      | .v b => if b % 2 == 1 then x.lanes[i]! else y.lanes[i]! }]
  | "addi" | "subi" | "muli" | "andi" | "ori" | "xori" =>
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let flag := (enumV op "overflow").getD "none"
    let w := a.elem.width
    let lanes := zipLanes a b (lift2 (intBin n flag w))
    if fm.strictUB && flag != "none" then
      if flagViol lanes (zipLanes a b (lift2 (intBin n "none" w))) then ub s!"{n} overflow (strict_ub)"
    return [.tile { a with lanes := lanes }]
  | "mini" | "maxi" =>
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let sg := isSigned op
    let w := a.elem.width
    return [.tile { a with lanes := zipLanes a b (lift2 fun x y =>
      let xi := interp sg w x
      let yi := interp sg w y
      .v (if (n == "mini") == (xi ≤ yi) then x else y)) }]
  | "divi" | "remi" =>
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    noPoison "a divisor" b
    let sg := isSigned op
    let w := a.elem.width
    let mode := (enumV op "rounding").getD "zero"
    let mut out : Array Lane := #[]
    for i in [0:a.lanes.size] do
      let q := interp sg w b.lanes[i]!.bits
      if q == 0 then ub s!"{n} by zero"
      match a.lanes[i]! with
      | .poison => out := out.push .poison
      | .v x =>
        let p := interp sg w x
        if n == "divi" && sg && p == -(2 ^ (w - 1) : Int) && q == -1 then ub "signed divi overflow"
        let r := if n == "divi" then divRound mode p q else p - p.tdiv q * q
        out := out.push (.v (ofInt w r))
    return [.tile { a with lanes := out }]
  | "cmpi" =>
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let sg := isSigned op
    let w := a.elem.width
    let pred := (enumV op "comparison_predicate").getD ""
    let (shape, e) ← outTy 0
    return [.tile { shape, elem := e, lanes := zipLanes a b (lift2 fun x y =>
      .v (if cmpPred pred (interp sg w x) (interp sg w y) then 1 else 0)) }]
  | "exti" =>
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let sg := isSigned op
    return [.tile { shape, elem := e, lanes := a.lanes.map fun l => match l with
      | .v x => .v (ofInt e.width (interp sg a.elem.width x))
      | .poison => .poison }]
  | "trunci" =>
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let flag := (enumV op "overflow").getD "none"
    let w := e.width
    let lanes := a.lanes.map (truncLane flag a.elem.width w)
    if fm.strictUB && flag != "none" then
      if flagViol lanes (a.lanes.map (truncLane "none" a.elem.width w)) then ub "trunci overflow (strict_ub)"
    return [.tile { shape, elem := e, lanes }]
  | "offset" =>
    let p ← asTile vals[0]!
    let off ← asTile vals[1]!
    let sz : Int := match p.elem with | .ptr q _ => q.size | _ => 1
    return [.tile { p with lanes := zipLanes p off (lift2 fun a d =>
      let disp := toSigned off.elem.width d * sz
      let r := (a : Int) + disp
      if r < 0 || r ≥ 2 ^ 64 || disp < -(2 ^ 63 : Int) || disp ≥ 2 ^ 63 then .poison else .v r.toNat) }]
  | "assume" =>
    assumeStep ((attrV op "predicate").getD "") vals[0]!
    return [vals[0]!]
  | "make_token" => return [.token []]
  | "join_tokens" => return [.token (vals.flatMap fun v => match v with | .token d => d | _ => [])]
  | "make_tensor_view" =>
    let segs := splitSegs (segsOf op) vals
    let base ← asTile (segs.getD 0 [])[0]!
    let b ← scalarBits "a view base" base
    let .tensorView ty := op.outs[0]! | unsup "make_tensor_view type"
    let dyn ← ((segs.getD 1 []) ++ (segs.getD 2 [])).mapM fun v => do
      let t ← asTile v
      let x ← scalarBits "a view shape or stride" t
      pure (interp false t.elem.width x)
    let mut di := 0
    let mut shape : List Nat := []
    for d in ty.dims do
      match d with
      | some s => shape := shape ++ [s]
      | none => shape := shape ++ [(dyn.getD di 0).toNat]; di := di + 1
    let mut strides : List Nat := []
    for d in ty.strides.getD [] do
      match d with
      | some s => strides := strides ++ [s]
      | none => strides := strides ++ [(dyn.getD di 0).toNat]; di := di + 1
    if shape.any (· == 0) || strides.any (· == 0) then ub "tensor_view shape and strides must be strictly positive"
    -- multicast f16/bf16 (Types.td, tensor_view): a 4-byte aligned base, an even extent in the packing
    -- dimension and even strides elsewhere. NVIDIA makes a violation undefined at the access; it is
    -- checked here, when the view is built (stricter only for a view that is never accessed).
    match mcPack ty with
    | some none => unsup "multicast f16/bf16 tensor view without a unique static unit stride"
    | some (some p) =>
      if b % 4 != 0 || shape.getD p 0 % 2 != 0 ||
          (List.range strides.length).any (fun i => i != p && strides[i]! % 2 != 0) then
        ub "multicast f16/bf16 tensor view: base alignment or packing preconditions violated"
    | none => pure ()
    return [.tview { base := b, elem := ty.elem, shape, strides }]
  | "make_partition_view" | "make_strided_view" | "make_gather_scatter_view" =>
    let .tview tv := vals[0]! | ub "a view of a non-view"
    let .partitionView p := op.outs[0]! | unsup "view type"
    if (n == "make_strided_view") != p.steps.isSome || (n == "make_gather_scatter_view") != p.sparse.isSome then
      unsup "view kind does not match the operation"
    if (p.steps.getD []).any (· == 0) then unsup "zero traversal stride"
    -- multicast f16/bf16: the tile extent mapped to the packing dimension is even (Types.td)
    if mcTileOdd p then ub "multicast f16/bf16 view: odd tile extent in the packing dimension"
    let pv : PartitionView := ⟨tv, p.tile, p.dimMap.getD (List.range p.tile.length), p.padding, p.steps.getD [], p.sparse⟩
    return [.pview pv]
  | "get_tensor_shape" =>
    let .tview tv := vals[0]! | ub "get_tensor_shape of a non-view"
    tensorShapeStep tv op.outs
  | "get_index_space_shape" =>
    let .pview pv := vals[0]! | ub "get_index_space_shape of a non-view"
    indexShapeStep pv op.outs
  | "ftof" =>
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    return [.tile { shape, elem := e, lanes := a.lanes.map fun l => match l with
      | .v x => .v (fm.conv a.elem e x) | .poison => .poison }]
  | "itof" =>
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let sg := isSigned op
    return [.tile { shape, elem := e, lanes := a.lanes.map fun l => match l with
      | .v x => .v (fm.ofInt e (interp sg a.elem.width x)) | .poison => .poison }]
  | "ftoi" =>
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let sg := isSigned op
    let w := e.width
    let (lo, hi) : Int × Int := if sg then (-(2 ^ (w - 1) : Int), (2 ^ (w - 1) : Int) - 1) else (0, (2 ^ w : Int) - 1)
    -- MD-15: NaN, infinity or a value outside the target's range is immediate undefined behavior.
    -- NVIDIA makes using such a result undefined; failing at the conversion is sound for every reading
    -- of "use" (it can only make a kernel less often defined).
    let conv (x : Nat) : Option Nat := match fm.toInt a.elem x with
      | some i => if lo ≤ i && i ≤ hi then some (ofInt w i) else none
      | none => none
    if a.lanes.any (fun l => match l with | .v x => (conv x).isNone | .poison => false) then
      ub "ftoi of NaN, infinity or a value outside the target's range (MD-15)"
    return [.tile { shape, elem := e, lanes := a.lanes.map fun l => match l with
      | .poison => .poison
      | .v x => .v ((conv x).getD 0) }]
  | "cmpf" =>
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let (shape, e) ← outTy 0
    let pred := (enumV op "comparison_predicate").getD ""
    return [.tile { shape, elem := e, lanes := zipLanes a b (lift2 fun x y => .v (if fm.cmp (cmpKey op pred) a.elem x y then 1 else 0)) }]
  | "mmaf_scaled" =>
    -- MD-15: one more uninterpreted function of the operands, accumulator and block scales
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let c ← asTile vals[2]!
    let sa ← asTile vals[3]!
    let sb ← asTile vals[4]!
    if [a, b, c, sa, sb].any (fun t => t.lanes.any Lane.isPoison) then
      return [.tile { c with lanes := c.lanes.map fun _ => .poison }]
    match a.shape, b.shape, sa.shape with
    | [m, k], [_, nn], [_, ks] =>
      if ks == 0 || k % ks != 0 then unsup "mmaf_scaled scale shape"
      let r := fm.mmaS a.elem sa.elem m k nn ks (a.lanes.map Lane.bits) (b.lanes.map Lane.bits) (c.lanes.map Lane.bits)
        (sa.lanes.map Lane.bits) (sb.lanes.map Lane.bits)
      return [.tile { c with lanes := r.map Lane.v }]
    | _, _, _ => unsup "mmaf_scaled operand shapes"
  | "mmaf" | "mmai" =>
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let c ← asTile vals[2]!
    if [a, b, c].any (fun t => t.lanes.any Lane.isPoison) then
      return [.tile { c with lanes := c.lanes.map fun _ => .poison }]
    match a.shape, b.shape with
    | [m, k], [_, nn] =>
      let r := fm.mma a.elem c.elem m k nn (a.lanes.map Lane.bits) (b.lanes.map Lane.bits) (c.lanes.map Lane.bits)
      return [.tile { c with lanes := r.map Lane.v }]
    | [bt, m, k], [_, _, nn] =>
      let out := (List.range bt).foldl (fun (out : Array Lane) q =>
        let r := fm.mma a.elem c.elem m k nn ((a.lanes.extract (q*m*k) ((q+1)*m*k)).map Lane.bits)
          ((b.lanes.extract (q*k*nn) ((q+1)*k*nn)).map Lane.bits) ((c.lanes.extract (q*m*nn) ((q+1)*m*nn)).map Lane.bits)
        out ++ r.map Lane.v) #[]
      return [.tile { c with lanes := out }]
    | _, _ => unsup "mma operand shapes"
  | "shli" =>
    -- MD-4: a shift amount (read unsigned) at or above the bit width is poison; overflow flags as for muli
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let flag := (enumV op "overflow").getD "none"
    let w := a.elem.width
    let lanes := zipLanes a b (lift2 (shlLane flag w))
    if fm.strictUB && flag != "none" then
      if flagViol lanes (zipLanes a b (lift2 (shlLane "none" w))) then ub "shli overflow (strict_ub)"
    return [.tile { a with lanes := lanes }]
  | "shri" =>
    -- MD-4: amount at or above the bit width is poison; `signed` fills with the sign bit
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let sg := isSigned op
    let w := a.elem.width
    return [.tile { a with lanes := zipLanes a b (lift2 fun x amt =>
      if amt ≥ w then .poison
      else if sg then .v (ofInt w (toSigned w x / (2 ^ amt : Int)))
      else .v (x / 2 ^ amt)) }]
  | "extract" =>
    -- subtile number `indices` of shape `outs[0]`; an out-of-range index makes the result poison (Pure op, MD-2)
    let src ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let idxT := (vals.drop 1).map Val.tileD
    let idx := idxT.map fun t => t.lanes[0]!
    let ok := idx.length == shape.length && !(idx.any Lane.isPoison) &&
      (List.range shape.length).all fun d => (idx[d]!.bits + 1) * shape[d]! ≤ src.shape.getD d 0
    return [.tile (mkTile shape e fun i =>
      if !ok then .poison else
      let c := unflatten shape i
      src.lanes[flatten src.shape ((List.range shape.length).map fun d => idx[d]!.bits * shape[d]! + c[d]!)]!)]
  | "insert" =>
    let sub ← asTile vals[0]!
    let dst ← asTile vals[1]!
    let idx := (vals.drop 2).map fun v => v.tileD.lanes[0]!
    let r := dst.shape.length
    let ok := idx.length == r && !(idx.any Lane.isPoison) &&
      (List.range r).all fun d => (idx[d]!.bits + 1) * sub.shape.getD d 0 ≤ dst.shape[d]!
    return [.tile { dst with lanes := (Array.range dst.lanes.size).map fun i =>
      if !ok then .poison else
      let c := unflatten dst.shape i
      let inside := (List.range r).all fun d =>
        idx[d]!.bits * sub.shape[d]! ≤ c[d]! && c[d]! < (idx[d]!.bits + 1) * sub.shape[d]!
      if inside then sub.lanes[flatten sub.shape ((List.range r).map fun d => c[d]! - idx[d]!.bits * sub.shape[d]!)]!
      else dst.lanes[i]! }]
  | "cat" =>
    let x ← asTile vals[0]!
    let y ← asTile vals[1]!
    let (shape, e) ← outTy 0
    let dim := ((attrV op "dim").map numbersIn |>.bind List.head?).getD 0 |>.toNat
    let dx := x.shape.getD dim 0
    return [.tile (mkTile shape e fun i =>
      let c := unflatten shape i
      if c[dim]! < dx then x.lanes[flatten x.shape c]!
      else y.lanes[flatten y.shape (c.set dim (c[dim]! - dx))]!)]
  | "fpowi" =>
    let x ← asTile vals[0]!
    let k ← asTile vals[1]!
    return [.tile { x with lanes := zipLanes x k (lift2 fun a b =>
      .v (fm.arith (floatKey op) x.elem [a, ofInt 64 (toSigned k.elem.width b)])) }]
  | "addf" | "subf" | "mulf" | "divf" | "negf" | "absf" | "fma" | "maxf" | "minf" | "exp" | "exp2" | "log"
  | "log2" | "sqrt" | "rsqrt" | "tanh" | "tan" | "sin" | "cos" | "sinh" | "cosh" | "ceil" | "floor" | "atan2"
  | "fpowf" =>
    -- float arithmetic: an uninterpreted function of the operation, its value attributes and the lane
    -- bits (MD-15, `floatKey`)
    return [.tile (floatLanes fm (floatKey op) (vals.map Val.tileD))]
  -- MD-25: no memory events; the result token carries the input token's dependencies. Placed last:
  -- under `decide_cbv`, every case ahead of the view operations makes their dispatch costlier.
  | "memory_fence_alias_tko" | "gdc_wait_tko" | "gdc_launch_dependents_tko" =>
    return [.token (vals.flatMap fun v => match v with | .token d => d | _ => [])]
  -- Operations added for the full semantics. Kept after every earlier case (see the note above).
  | "negi" =>
    let a ← asTile vals[0]!
    let flag := (enumV op "overflow").getD "none"
    let w := a.elem.width
    let lanes := a.lanes.map (negLane flag w)
    if fm.strictUB && flag != "none" then
      if flagViol lanes (a.lanes.map (negLane "none" w)) then ub "negi overflow (strict_ub)"
    return [.tile { a with lanes := lanes }]
  | "absi" =>
    -- the input is signed, the result unsigned, so |INT_MIN| = 2^(w-1) fits
    let a ← asTile vals[0]!
    let w := a.elem.width
    return [.tile { a with lanes := a.lanes.map fun l => match l with
      | .v x => .v (toSigned w x).natAbs
      | .poison => .poison }]
  | "mulhii" =>
    -- unsigned only: the high w bits of the 2w-bit product
    let a ← asTile vals[0]!
    let b ← asTile vals[1]!
    let w := a.elem.width
    return [.tile { a with lanes := zipLanes a b (lift2 fun x y => .v (x * y / 2 ^ w)) }]
  | "remf" => return [.tile (floatLanes fm (floatKey op) (vals.map Val.tileD))]
  | "bitcast" | "ptr_to_int" | "int_to_ptr" | "ptr_to_ptr" =>
    -- the bits are unchanged; only the element type changes (pointers are 64-bit addresses)
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    return [.tile { shape, elem := e, lanes := a.lanes }]
  | "pack" =>
    -- MD-27: each element's bytes, least significant first; a poison element gives poison bytes
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let nb := a.elem.size
    return [.tile { shape, elem := e, lanes := a.lanes.toList.flatMap (fun l => (List.range nb).map fun k =>
      match l with
      | .v x => Lane.v (x / 2 ^ (8 * k) % 256)
      | .poison => .poison) |>.toArray }]
  | "unpack" =>
    -- MD-27: inverse of `pack`; an element with a poison byte is poison
    let a ← asTile vals[0]!
    let (shape, e) ← outTy 0
    let nb := e.size
    let cnt := a.lanes.size / nb
    return [.tile { shape, elem := e, lanes := (List.range cnt).map (fun j =>
      let bs := (List.range nb).map fun k => a.lanes[j * nb + k]!
      if bs.any Lane.isPoison then Lane.poison
      else Lane.v ((List.range nb).foldl (fun acc k => acc + bs[k]!.bits * 2 ^ (8 * k)) 0)) |>.toArray }]
  | "assert" =>
    -- MD-27: a failed assertion signals the host and execution continues; the signal is outside
    -- the observation (final memory). A poison condition is a non-pure use (MD-2).
    let c ← asTile vals[0]!
    noPoison "an assert condition" c
    return []
  | "print_tko" =>
    -- MD-27: printed output is outside the observation; a token operation with no memory events.
    -- Printed operands are non-pure uses (MD-2).
    for v in vals do
      match v with
      | .tile t => noPoison "a printed operand" t
      | _ => pure ()
    return [.token (vals.flatMap fun v => match v with | .token d => d | _ => [])]
  | _ => unsup s!"operation cuda_tile.{n} has no semantics in TIV-Core-13.5"

def memOpNames : List String := ["load_ptr_tko", "store_ptr_tko", "load_view_tko", "store_view_tko",
  "atomic_cas_tko", "atomic_rmw_tko", "atomic_red_view_tko"]

/-- The checks `load_view_tko` makes before reading: view, indices, addresses, result type. -/
def loadViewPre (oty : Ty) (inb : Nat → List Bool) (vs idxs ds : List Val) :
    PM (PartitionView × Array (Option Nat) × List Nat × List Nat × ElemTy) := do
  let .pview pv := vs[0]! | ub "load_view_tko of a non-view"
  let idx ← viewIdx pv idxs
  let addrs ← viewAddrs pv idx (inb idx.length)
  let (shape, e) ← tyTile oty
  pure (pv, addrs, tokenDeps ds, shape, e)

def loadViewStep (oty : Ty) (inb : Nat → List Bool) (vs idxs ds : List Val) : M (List Val) := do
  let (pv, addrs, deps, shape, e) ← liftM (loadViewPre oty inb vs idxs ds)
  let inst ← freshInst
  let lanes ← loadViewLanes pv.tv.elem (paddingBits pv.padding pv.tv.elem) deps addrs.toList #[]
  return [.tile { shape, elem := e, lanes }, .token (inst :: deps)]

def storeViewPre (inb : Nat → List Bool) (vs idxs ds : List Val) : PM (PartitionView × Array (Option Nat) × List Nat) := do
  let .pview pv := vs[0]! | ub "store_view_tko to a non-view"
  let idx ← viewIdx pv idxs
  let addrs ← viewAddrs pv idx (inb idx.length)
  pure (pv, addrs, tokenDeps ds)

def storeViewStep (inb : Nat → List Bool) (v : Tile) (vs idxs ds : List Val) : M (List Val) := do
  let (pv, addrs, deps) ← liftM (storeViewPre inb vs idxs ds)
  liftM (viewValOk v addrs)
  let inst ← freshInst
  storeViewLanes v addrs pv.tv.elem deps (List.range addrs.size)
  return [.token (inst :: deps)]

/-! #### Orderings, scopes and atomics (spec §5.5) -/

/-- The integer value of an integer attribute (`2 : i32` ↦ 2). -/
def attrNat (op : Op) (k : String) : Option Nat :=
  (attrV op k).bind fun v => (numbersIn ((v.splitOn ":").head?.getD v)).head?.map Int.toNat

/-- `memory_ordering_semantics` (absent means weak) and `memory_scope` (`AttrDefs.td` numbering). -/
def memAttrOf (op : Op) : MemAttr :=
  { ord := match attrNat op "memory_ordering_semantics" with
      | some 1 => .relaxed | some 2 => .acquire | some 3 => .release | some 4 => .acqRel | _ => .weak
    scope := match attrNat op "memory_scope" with
      | some 0 => some .tlBlk | some 1 => some .device | some 2 => some .sys | _ => none }

/-- A weak access: v1's semantics applies unchanged. The common encodings (ordering absent or
`0 : i32`, no scope) are recognized without parsing, since `decide_cbv` evaluates this on every
dynamic memory operation and string parsing is costly there; otherwise the parsed attributes
decide. Both paths agree (`isWeakOp_eq`). -/
def isWeakOp (op : Op) : Bool :=
  match attrV op "memory_ordering_semantics", attrV op "memory_scope" with
  | none, none => true
  | some "0 : i32", none => true
  | _, _ => memAttrOf op == {}

theorem isWeakOp_eq (op : Op) : isWeakOp op = (memAttrOf op == {}) := by
  unfold isWeakOp memAttrOf attrNat
  split
  · rename_i h1 h2; simp only [h1, h2, Option.bind]; decide
  · rename_i h1 h2; simp only [h1, h2]; decide_cbv
  · rfl

def loadPtrStepA (a : MemAttr) (oty : Ty) (p : Tile) (ms pads ds : List Val) : M (List Val) := do
  let (m, pad, pe, deps, shape, e) ← liftM (loadPtrPre oty p ms pads ds)
  let inst ← freshInst
  let lanes ← loadPtrLanesA a p m pad pe deps (List.range p.lanes.size) #[]
  return [.tile { shape, elem := e, lanes }, .token (inst :: deps)]

def storeStepA (a : MemAttr) (p v : Tile) (ms ds : List Val) : M (List Val) := do
  let (m, pe, deps) ← liftM (storePre p ms ds)
  liftM (storeValOk p v m)
  let inst ← freshInst
  storeLanesA a p v m pe deps (List.range p.lanes.size)
  return [.token (inst :: deps)]

def loadViewStepA (a : MemAttr) (oty : Ty) (inb : Nat → List Bool) (vs idxs ds : List Val) : M (List Val) := do
  let (pv, addrs, deps, shape, e) ← liftM (loadViewPre oty inb vs idxs ds)
  let inst ← freshInst
  let lanes ← loadViewLanesA a pv.tv.elem (paddingBits pv.padding pv.tv.elem) deps addrs.toList #[]
  return [.tile { shape, elem := e, lanes }, .token (inst :: deps)]

def storeViewStepA (a : MemAttr) (inb : Nat → List Bool) (v : Tile) (vs idxs ds : List Val) : M (List Val) := do
  let (pv, addrs, deps) ← liftM (storeViewPre inb vs idxs ds)
  liftM (viewValOk v addrs)
  let inst ← freshInst
  storeViewLanesA a v addrs pv.tv.elem deps (List.range addrs.size)
  return [.token (inst :: deps)]

/-- Addresses of an atomic's active lanes, in lane order. -/
def activeAddrs (p : Tile) (m : Option Tile) : List Nat :=
  ((List.range p.lanes.size).filter (laneActive m)).map fun i => p.lanes[i]!.bits

/-- The checks an atomic makes before touching memory: pointers, mask and operands free of poison
(each is a non-pure use, MD-2), a pointer tile, and the input token. -/
def atomicPre (p : Tile) (opnds : List Tile) (ms ds : List Val) : PM (Option Tile × ElemTy × List Nat) := do
  noPoison "an atomic address" p
  for t in opnds do noPoison "an atomic operand" t
  let m ← match ms with
    | [x] => do noPoison "a mask" x.tileD; pure (some x.tileD)
    | _ => pure none
  let .ptr pe _ := p.elem | ub "atomic on a non-pointer tile"
  -- MD-22: an atomic with more than one active lane is UNSUPPORTED (this revision of the fragment)
  if (activeAddrs p m).length > 1 then unsup "atomic with more than one active lane (MD-22)"
  pure (m, pe, tokenDeps ds)

/-- `atomic_cas_tko` lanes (MD-22): per active lane, a read and a write sharing an RMW identifier;
the write stores `val` when the read equals `cmp` (bitwise), else the read value. A masked-out lane
touches no memory and returns `cmp`. -/
def casLanes (a : MemAttr) (p cmp val : Tile) (m : Option Tile) (pe : ElemTy) (deps : List Nat) : List Nat → Array Lane → M (Array Lane)
  | [], acc => pure acc
  | i :: is, acc => do
    if laneActive m i then
      let ad := p.lanes[i]!.bits
      let la := { a with rmw := some i }
      let x ← rdA la ad pe deps
      wrA la ad pe (if x == cmp.lanes[i]!.bits then val.lanes[i]!.bits else x) deps
      casLanes a p cmp val m pe deps is (acc.push (.v x))
    else casLanes a p cmp val m pe deps is (acc.push cmp.lanes[i]!)

def casStep (a : MemAttr) (p cmp val : Tile) (ms ds : List Val) : M (List Val) := do
  let (m, pe, deps) ← liftM (atomicPre p [cmp, val] ms ds)
  let inst ← freshInst
  let lanes ← casLanes a p cmp val m pe deps (List.range p.lanes.size) #[]
  return [.tile { cmp with lanes }, .token (inst :: deps)]

/-- The new value of an `atomic_rmw_tko` lane (`AtomicRMWMode`: AND 0, OR 1, XOR 2, ADD 3, ADDF 4,
MAX 5, MIN 6, UMAX 7, UMIN 8, XCHG 9). ADDF goes through the float model (MD-15). -/
def rmwValue (fm : FloatModel) (mode : Nat) (e : ElemTy) (x arg : Nat) : PM Nat :=
  let w := e.width
  match mode with
  | 0 => pure (x &&& arg)
  | 1 => pure (x ||| arg)
  | 2 => pure (x ^^^ arg)
  | 3 => pure (mask w (x + arg))
  | 4 => pure (fm.arith "addf" e [x, arg])
  | 5 => pure (if toSigned w x ≥ toSigned w arg then x else arg)
  | 6 => pure (if toSigned w x ≤ toSigned w arg then x else arg)
  | 7 => pure (if x ≥ arg then x else arg)
  | 8 => pure (if x ≤ arg then x else arg)
  | 9 => pure arg
  | k => unsup s!"atomic_rmw_tko mode {k}"

/-- `atomic_rmw_tko` lanes (MD-22): per active lane, a read and a write of `mode(x, arg)` sharing an
RMW identifier. A masked-out lane touches no memory and returns an unspecified value (MD-3). -/
def rmwLanes (fm : FloatModel) (a : MemAttr) (mode : Nat) (p arg : Tile) (m : Option Tile) (pe : ElemTy) (deps : List Nat) :
    List Nat → Array Lane → M (Array Lane)
  | [], acc => pure acc
  | i :: is, acc => do
    if laneActive m i then
      let ad := p.lanes[i]!.bits
      let la := { a with rmw := some i }
      let x ← rdA la ad pe deps
      let y ← liftM (rmwValue fm mode pe x arg.lanes[i]!.bits)
      wrA la ad pe y deps
      rmwLanes fm a mode p arg m pe deps is (acc.push (.v x))
    else do
      let u ← unspecValue
      rmwLanes fm a mode p arg m pe deps is (acc.push (.v u))

def rmwStep (fm : FloatModel) (a : MemAttr) (mode : Nat) (p arg : Tile) (ms ds : List Val) : M (List Val) := do
  let (m, pe, deps) ← liftM (atomicPre p [arg] ms ds)
  let inst ← freshInst
  let lanes ← rmwLanes fm a mode p arg m pe deps (List.range p.lanes.size) #[]
  return [.tile { arg with lanes }, .token (inst :: deps)]

/-- `atomic_red_view_tko` (MD-22): `atomic_rmw_tko` through a view, without the old values. The view's
element addresses become a pointer tile and its in-bounds lanes the mask; a poison value lane is
undefined where it is stored (as for `store_view_tko`), and other lanes are not read. -/
def redViewStep (fm : FloatModel) (a : MemAttr) (mode : Nat) (inb : Nat → List Bool) (v : Tile) (vs idxs ds : List Val) :
    M (List Val) := do
  let (pv, addrs, _) ← liftM (storeViewPre inb vs idxs ds)
  liftM (viewValOk v addrs)
  let p : Tile := { shape := [addrs.size], elem := .ptr pv.tv.elem none, lanes := addrs.map fun x => .v (x.getD 0) }
  let m : Tile := { shape := [addrs.size], elem := .int 1, lanes := addrs.map fun x => .v (if x.isSome then 1 else 0) }
  let v' : Tile := { v with lanes := (List.range addrs.size).toArray.map fun i => if addrs[i]!.isSome then v.lanes[i]! else .v 0 }
  let rs ← rmwStep fm a mode p v' [.tile m] ds
  return rs.drop 1

/-- Memory operations: the only operations with effects. -/
def memStep (_fm : FloatModel) (op : Op) (vals : List Val) : M (List Val) := do
  let n := op.short
  match n with
  | "load_ptr_tko" =>
    let segs := splitSegs (segsOf op) vals
    if isWeakOp op then
      loadPtrStep (op.outs.getD 0 (.other "?")) (segs.getD 0 [])[0]!.tileD (segs.getD 1 []) (segs.getD 2 []) (segs.getD 3 [])
    else
      loadPtrStepA (memAttrOf op) (op.outs.getD 0 (.other "?")) (segs.getD 0 [])[0]!.tileD (segs.getD 1 []) (segs.getD 2 []) (segs.getD 3 [])
  | "store_ptr_tko" =>
    let segs := splitSegs (segsOf op) vals
    if isWeakOp op then
      storeStep (segs.getD 0 [])[0]!.tileD (segs.getD 1 [])[0]!.tileD (segs.getD 2 []) (segs.getD 3 [])
    else
      storeStepA (memAttrOf op) (segs.getD 0 [])[0]!.tileD (segs.getD 1 [])[0]!.tileD (segs.getD 2 []) (segs.getD 3 [])
  | "load_view_tko" =>
    let segs := splitSegs (segsOf op) vals
    if isWeakOp op then
      loadViewStep (op.outs.getD 0 (.other "?")) (inboundsOf op) (segs.getD 0 []) (segs.getD 1 []) (segs.getD 2 [])
    else
      loadViewStepA (memAttrOf op) (op.outs.getD 0 (.other "?")) (inboundsOf op) (segs.getD 0 []) (segs.getD 1 []) (segs.getD 2 [])
  | "store_view_tko" =>
    let segs := splitSegs (segsOf op) vals
    if isWeakOp op then
      storeViewStep (inboundsOf op) (segs.getD 0 [])[0]!.tileD (segs.getD 1 []) (segs.getD 2 []) (segs.getD 3 [])
    else
      storeViewStepA (memAttrOf op) (inboundsOf op) (segs.getD 0 [])[0]!.tileD (segs.getD 1 []) (segs.getD 2 []) (segs.getD 3 [])
  | "atomic_cas_tko" =>
    -- operands: pointers, cmp, val, [mask], [token]
    let segs := splitSegs (segsOf op) vals
    casStep (memAttrOf op) (segs.getD 0 [])[0]!.tileD (segs.getD 1 [])[0]!.tileD (segs.getD 2 [])[0]!.tileD (segs.getD 3 []) (segs.getD 4 [])
  | "atomic_rmw_tko" =>
    -- operands: pointers, arg, [mask], [token]; attribute `mode`
    let segs := splitSegs (segsOf op) vals
    rmwStep _fm (memAttrOf op) ((attrNat op "mode").getD 99) (segs.getD 0 [])[0]!.tileD (segs.getD 1 [])[0]!.tileD (segs.getD 2 []) (segs.getD 3 [])
  | "atomic_red_view_tko" =>
    -- operands: view, indices, value, [token]; attribute `mode`
    let segs := splitSegs (segsOf op) vals
    redViewStep _fm (memAttrOf op) ((attrNat op "mode").getD 99) (inboundsOf op) (segs.getD 2 [])[0]!.tileD
      (segs.getD 0 []) (segs.getD 1 []) (segs.getD 3 [])
  | _ => unsup s!"{n} is not a memory operation"

/-! ### Elaborated kernels

A kernel is elaborated into an `STree`: the body in SSA form with every value an atom (a number),
every pure operation a `pure` node evaluated at its program position, every memory operation a `mem`
node, and `if`/`for`/`reduce` as nodes with sub-trees. The semantics of a kernel is the execution of
its tree (`exec`). Elaboration is static; a kernel it cannot elaborate is UNSUPPORTED. -/

/-- The parts of an operation that determine its meaning (SSA names and regions removed). -/
structure Sig where
  name : String
  attrs : Option (List Attr)
  disc : Option (List Attr)
  ins : List Ty
  outs : List Ty
  deriving Repr, BEq, DecidableEq, Inhabited

def Sig.toOp (s : Sig) : Op := .mk none s.name [] s.attrs [] s.disc s.ins s.outs

def sigOf : Op → Sig
  | .mk _ n _ a _ d i o => ⟨n, a, d, i, o⟩

inductive SCtrl where
  | next | ret | yld | cont | brk
  deriving Repr, BEq, DecidableEq, Inhabited

inductive STree where
  /-- end of a block: fall through, `return`, `yield` or `continue` with these atoms -/
  | done (c : SCtrl) (vals : List Nat)
  /-- pure operation; its `n` results are bound to atoms `res .. res+n-1` -/
  | pure (s : Sig) (args : List Nat) (res n : Nat) (k : STree)
  /-- memory operation -/
  | mem (s : Sig) (args : List Nat) (res n : Nat) (k : STree)
  /-- `get_tile_block_id` (`grid = false`) or `get_num_tile_blocks` (`grid = true`): 3 results -/
  | bid (grid : Bool) (res : Nat) (k : STree)
  /-- bind atoms `res ..` to the values of `srcs` (the results of an `if`) -/
  | mov (srcs : List Nat) (res : Nat) (k : STree)
  /-- `if` on atom `c`. Each branch already contains the rest of the enclosing block. -/
  | ite (c : Nat) (t e : STree)
  /-- `for`: bounds and step atoms, initial carried atoms, induction-variable atom (carried atoms
  follow it), body, results -/
  | loop (uns : Bool) (lb ub st : Nat) (init : List Nat) (iv : Nat) (body : STree) (res n : Nat) (k : STree)
  /-- `loop` (unbounded, exits through `break`): initial carried atoms, block-argument atoms,
  body, results -/
  | wloop (init : List Nat) (bargs : Nat) (body : STree) (res n : Nat) (k : STree)
  /-- `reduce`: operands, region argument atoms, combiner body, results -/
  | red (s : Sig) (args : List Nat) (bargs : List Nat) (body : STree) (res : Nat) (k : STree)
  deriving Repr, Inhabited, DecidableEq

abbrev AEnv := Nat → Val

def AEnv.get (ν : AEnv) (a : Nat) : Val := ν a

def AEnv.set (ν : AEnv) (a : Nat) (v : Val) : AEnv := fun x => if x = a then v else ν x

def bindN (ν : AEnv) (res : Nat) : List Val → AEnv
  | [] => ν
  | v :: vs => bindN (ν.set res v) (res + 1) vs

def scalarTile (e : ElemTy) (bits : Nat) : Val := .tile { shape := [], elem := e, lanes := #[.v bits] }

def bidVals (cx : Ctx) (g : Bool) : List Val :=
  (if g then [cx.grid, 1, 1] else [cx.blk, 0, 0]).map (scalarTile (.int 32))

/-- `for` iteration (MD-5, MD-14), shared by every execution of a loop. `bound` only has to exceed
the trip count; the test `iv ≥ hi` ends the loop. -/
def loopIter (body : Int → List Val → M (SCtrl × List Val)) (stp hi maxv : Int) :
    Nat → Int → List Val → M (List Val)
  | 0, _, carried => pure carried
  | n + 1, iv, carried =>
    if iv ≥ hi then pure carried else Eff.tick fun _ => do
      let (c, vs) ← body iv carried
      match c with
      | .cont =>
        if iv + stp > maxv then liftM (ub "for induction variable wraps (MD-5)" : PM Unit)
        loopIter body stp hi maxv n (iv + stp) vs
      | _ => liftM (ub "for body must end with continue" : PM (List Val))

/-- `loop` iteration: `some vs` when a `break` yields `vs`, `none` when the body returns. The bound
(`loopBound`, astronomically large) keeps the semantics a terminating function; a loop that has not
exited by then is UNSUPPORTED, which counts as undefined (MD-18). -/
def loopWhile (body : List Val → M (SCtrl × List Val)) : Nat → List Val → M (Option (List Val))
  | 0, _ => .fail .diverge
  | n + 1, carried => Eff.tick fun _ => do
    let (c, vs) ← body carried
    match c with
    | .cont => loopWhile body n vs
    | .brk => pure (some vs)
    | .ret => pure none
    | _ => liftM (ub "loop body must end with continue, break or return" : PM (Option (List Val)))

def loopBound : Nat := 2 ^ 64

/-- Bounds of a `for`: interpreted values, step, maximum and an iteration bound. -/
def forBounds (uns : Bool) (lb ub' st : Val) : PM (ElemTy × Int × Int × Int × Int × Nat) := do
  let lb ← asTile lb
  let ubt ← asTile ub'
  let stt ← asTile st
  let w := lb.elem.width
  let lo := interp (!uns) w (← scalarBits "a for bound" lb)
  let hi := interp (!uns) w (← scalarBits "a for bound" ubt)
  let stp := toSigned w (← scalarBits "a for step" stt)
  if stp ≤ 0 then ub "for step must be positive (MD-5)"
  let maxv : Int := if uns then 2 ^ w - 1 else 2 ^ (w - 1) - 1
  return (lb.elem, lo, hi, stp, maxv, ((hi - lo) / stp).toNat + 2)

/-- Fold the combiner over the elements of one output position (MD-16). Arguments are
interleaved [acc0, x0, acc1, x1, ...]. -/
def combFold (comb : List Val → M (SCtrl × List Val)) : List (List Val) → List Val → M (List Val)
  | [], accs => pure accs
  | e :: es, accs => do
    let (ctrl, vs) ← comb ((accs.zip e).flatMap fun (a, x) => [a, x])
    match ctrl with
    | .yld => combFold comb es vs
    | _ => liftM (ub "reduce region must yield" : PM (List Val))

def mapE (f : α → M β) : List α → M (List β)
  | [] => pure []
  | x :: xs => do
    let y ← f x
    let ys ← mapE f xs
    pure (y :: ys)

def laneOf : Option Val → Lane
  | some (.tile t) => t.lanes[0]!
  | _ => .poison

def reduceOut (ts : List Tile) (outShape : List Nat) (accss : List (List Val)) (i : Nat) : Val :=
  let t := ts[i]!
  let ls : Array Lane := (accss.map fun accs => laneOf accs[i]?).toArray
  .tile { shape := outShape, elem := t.elem, lanes := ls }

/-- The scalar element type names an attribute can spell after `:`. -/
def scalarTypeNames : List String :=
  ["i1", "i8", "i16", "i32", "i64", "f16", "bf16", "f32", "f64", "tf32", "f8E4M3FN", "f8E5M2", "f8E8M0FNU",
   "f8E5M3FNU", "f4E2M1FN"]

/-- The literals of `identities = [lit : T, …]`: every token except `:` and the type names (so `true` and
`false` are kept). -/
def reduceIds (op : Op) : List String :=
  scalarTokens (((((attrV op "identities").getD "").drop 1).toString.dropEnd 1).toString)
    |>.filter (fun t => t != ":" && !scalarTypeNames.contains t)

/-- `reduce` (MD-16): per output element, fold the combiner from the identities in the oracle's
order. -/
def reduceRun (op : Op) (vals : List Val) (comb : List Val → M (SCtrl × List Val)) : M (List Val) := do
  let ts := vals.map Val.tileD
  let dim := ((attrV op "dim").map numbersIn |>.bind List.head?).getD 0 |>.toNat
  let ids := reduceIds op
  let t0 := ts[0]!
  let len := t0.shape[dim]!
  let outShape := t0.shape.eraseIdx dim
  let order ← (Eff.order len Eff.ret : M (List Nat))
  let init : List Val := (ts.zip ids).map fun (t, id) => scalarTile t.elem ((literalBits t.elem id).getD 0)
  let accss ← mapE (fun p =>
    let pc := unflatten outShape p
    combFold comb (order.map fun k =>
      let ec := pc.insertIdx dim k
      ts.map fun t => Val.tile { shape := [], elem := t.elem, lanes := #[t.lanes[flatten t.shape ec]!] }) init)
    (List.range (numel outShape))
  return (List.range ts.length).map (reduceOut ts outShape accss)

/-- `scan` (MD-16, as for `reduce`): one oracle order of the scanned dimension; each element folds the
combiner from the identities over the elements up to it (from it, with `reverse`), in that order. -/
def scanRun (op : Op) (vals : List Val) (comb : List Val → M (SCtrl × List Val)) : M (List Val) := do
  let ts := vals.map Val.tileD
  let dim := ((attrV op "dim").map numbersIn |>.bind List.head?).getD 0 |>.toNat
  let rev := attrV op "reverse" == some "true"
  let ids := reduceIds op
  let t0 := ts[0]!
  let len := t0.shape[dim]!
  let order ← (Eff.order len Eff.ret : M (List Nat))
  let init : List Val := (ts.zip ids).map fun (t, id) => scalarTile t.elem ((literalBits t.elem id).getD 0)
  let accss ← mapE (fun p =>
    let pc := unflatten t0.shape p
    let j := pc[dim]!
    combFold comb ((order.filter fun k => if rev then decide (j ≤ k) else decide (k ≤ j)).map fun k =>
      let ec := pc.set dim k
      ts.map fun t => Val.tile { shape := [], elem := t.elem, lanes := #[t.lanes[flatten t.shape ec]!] }) init)
    (List.range (numel t0.shape))
  return (List.range ts.length).map (reduceOut ts t0.shape accss)

/-- `reduce` or `scan`. -/
def redRun (op : Op) (vals : List Val) (comb : List Val → M (SCtrl × List Val)) : M (List Val) :=
  if op.short == "scan" then scanRun op vals comb else reduceRun op vals comb

def exec (fm : FloatModel) (cx : Ctx) : STree → AEnv → M (SCtrl × List Val)
  | .done c as, ν => pure (c, as.map ν.get)
  | .bid g res k, ν => exec fm cx k (bindN ν res (bidVals cx g))
  | .pure s args res n k, ν =>
    match pureStep fm s.toOp (args.map ν.get) with
    | .ok rs => if rs.length = n then exec fm cx k (bindN ν res rs) else .fail (.ub "result count")
    | .error e => .fail e.pure
  | .mem s args res n k, ν => do
    let rs ← memStep fm s.toOp (args.map ν.get)
    if rs.length = n then exec fm cx k (bindN ν res rs) else liftM (ub "result count" : PM (SCtrl × List Val))
  | .mov srcs res k, ν => exec fm cx k (bindN ν res (srcs.map ν.get))
  | .ite c t e, ν => do
    let ct ← liftM (asTile (ν.get c))
    let b ← liftM (condBit ct)
    match b % 2 == 1 with
    | true => exec fm cx t ν
    | false => exec fm cx e ν
  | .loop uns lb ub' st init iv body res n k, ν => do
    let (e, lo, hi, stp, maxv, bound) ← liftM (forBounds uns (ν.get lb) (ν.get ub') (ν.get st))
    let vs ← loopIter (fun i carried =>
        if carried.length = init.length then exec fm cx body (bindN ν iv (scalarTile e (ofInt e.width i) :: carried))
        else .fail (.ub "loop arity"))
      stp hi maxv bound lo (init.map ν.get)
    if vs.length = n then exec fm cx k (bindN ν res vs) else .fail (.ub "loop arity")
  | .wloop init bargs body res n k, ν => do
    let r ← loopWhile (fun carried =>
        if carried.length = init.length then exec fm cx body (bindN ν bargs carried)
        else .fail (.ub "loop arity")) loopBound (init.map ν.get)
    match r with
    | none => pure (.ret, [])
    | some vs => if vs.length = n then exec fm cx k (bindN ν res vs) else .fail (.ub "loop arity")
  | .red s args bargs body res k, ν => do
    let vs ← redRun s.toOp (args.map ν.get) (fun xs =>
      if xs.length = bargs.length then exec fm cx body (bindN ν bargs.head! xs) else .fail (.ub "reduce arity"))
    if vs.length = s.outs.length then exec fm cx k (bindN ν res vs) else .fail (.ub "reduce arity")

/-! ### Elaboration -/

structure ElabSt where
  names : List (String × Nat) := []
  next : Nat := 0
  /-- `make_tensor_view` and `make_partition_view` ops by result name, for the multimem
  desugaring (MD-30) -/
  views : List (String × Op) := []

def ElabSt.lookup (σ : ElabSt) (n : String) : Option Nat := (σ.names.find? (·.1 == n)).map (·.2)

def ElabSt.fresh (σ : ElabSt) (names : List String) : ElabSt × Nat :=
  ({ σ with names := (names.zipIdx.map fun (nm, i) => (nm, σ.next + i)) ++ σ.names, next := σ.next + names.length }, σ.next)

def resultNames (o : Op) : List String :=
  match o.results with
  | none => []
  | some r => if r.count == 1 then [r.name] else (List.range r.count).map (fun k => s!"{r.name}#{k}")

def regionOps? (o : Op) (i : Nat) : Option (List (String × Ty) × List Op) :=
  (o.regions[i]?).bind fun r => match r with
    | .mk bs => bs.head?.map fun b => match b with | .mk _ args ops => (args, ops)

/-- Where control goes at the end of a block: the top of an entry, loop or reduce body, or back
into the enclosing block after an `if` (result atoms, scope and remaining operations). -/
inductive EK where
  | top
  | ifK (res : Nat) (σ : ElabSt) (rest : List Op) (up : EK)

/-- A multicast pointer type (`ptr<T, #cuda_tile.ptr_attr<multicast>>`, MD-30). -/
def isMcTy : Ty → Bool
  | .tile [] (.ptr _ (some a)) => (a.splitOn "multicast").length > 1
  | _ => false

/-- The elementwise combiner of a multimem load-reduce (MD-30), by `MultimemReductionKind`. -/
def mmCombine (kind : String) (t : Ty) : Option Sig :=
  let isF := match t with | .tile _ (.float _) => true | _ => false
  let a (k v : String) : Option (List Attr) := some [⟨k, some v⟩]
  let sg (nm : String) (ats : Option (List Attr)) : Sig := ⟨"cuda_tile." ++ nm, ats, none, [t, t], [t]⟩
  let sgn (u : Bool) := a "signedness" (if u then "#cuda_tile.signedness<unsigned>" else "#cuda_tile.signedness<signed>")
  match kind, isF with
  | "add", false => some (sg "addi" (a "overflow" "#cuda_tile.overflow<none>"))
  | "add", true => some (sg "addf" (a "rounding_mode" "#cuda_tile.rounding<nearest_even>"))
  | "min", false => some (sg "mini" (sgn false))
  | "max", false => some (sg "maxi" (sgn false))
  | "umin", false => some (sg "mini" (sgn true))
  | "umax", false => some (sg "maxi" (sgn true))
  | "min", true => some (sg "minf" none)
  | "max", true => some (sg "maxf" none)
  | "and", false => some (sg "andi" none)
  | "or", false => some (sg "ori" none)
  | "xor", false => some (sg "xori" none)
  | _, _ => none

/-- The `AtomicRMWMode` of a multimem reduction (MD-30). -/
def mmMode (kind : String) (isF : Bool) : Option Nat :=
  match kind, isF with
  | "add", false => some 3 | "add", true => some 4 | "max", false => some 5 | "min", false => some 6
  | "umax", false => some 7 | "umin", false => some 8 | "and", false => some 0 | "or", false => some 1
  | "xor", false => some 2 | _, _ => none

/-- A top-level `alloca` of the entry (MD-29): its result name, element type, and the per-block slice
length in elements (`num_elem` rounded up to the alignment). -/
structure AllocaDef where
  res : String
  elem : ElemTy
  stride : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def allocaDef? (o : Op) : Option AllocaDef := do
  if o.name != "cuda_tile.alloca" then none
  let res ← (resultNames o).head?
  let .tile [] (.ptr e _) := o.outs.getD 0 (.other "?") | none
  let num := ((attrV o "num_elem").map numbersIn |>.bind List.head?).getD 0 |>.toNat
  let align := ((attrV o "alignment").map numbersIn |>.bind List.head?).getD 0 |>.toNat
  let sz := e.size
  if sz == 0 || align == 0 || align % sz != 0 then none
  let bytes := ((max num 1) * sz + align - 1) / align * align
  pure ⟨res, e, bytes / sz⟩

/-- Elaborate a block's operations. The operations after an `if` are elaborated into each branch,
so `ite` nodes have no continuation. `fuel` bounds the recursion. -/
def elabOps : Nat → EK → ElabSt → List Op → Option STree
  | 0, _, _, _ => none
  | f + 1, κ, σ, [] => leave f κ false []
  | f + 1, κ, σ, op :: rest => do
    let args ← op.operands.mapM σ.lookup
    let names := resultNames op
    let (σ', res) := σ.fresh names
    match op.short with
    | "yield" => leave f κ true args
    | "continue" => some (.done .cont args)
    | "return" => some (.done .ret [])
    | "break" => some (.done .brk args)
    | "if" =>
      let c ← args.head?
      let κ' := EK.ifK res σ' rest κ
      let branch (i : Nat) : Option STree :=
        match regionOps? op i with
        | none => leave f κ' false []
        | some (_, ops) => elabOps f κ' σ ops
      let t ← branch 0
      let e ← branch 1
      some (.ite c t e)
    | "for" =>
      let (bargs, bops) ← regionOps? op 0
      let (σb, iv) := σ'.fresh (bargs.map (·.1))
      let body ← elabOps f .top σb bops
      let k ← elabOps f κ σ' rest
      match args with
      | lb :: ub' :: st :: init =>
        some (.loop (op.attr? "unsignedCmp").isSome lb ub' st init iv body res names.length k)
      | _ => none
    | "loop" =>
      let (bargs, bops) ← regionOps? op 0
      let (σb, b0) := σ'.fresh (bargs.map (·.1))
      let body ← elabOps f .top σb bops
      let k ← elabOps f κ σ' rest
      some (.wloop args b0 body res names.length k)
    | "reduce" =>
      let (bargs, bops) ← regionOps? op 0
      let (σb, b0) := σ'.fresh (bargs.map (·.1))
      let body ← elabOps f .top σb bops
      let k ← elabOps f κ σ' rest
      some (.red (sigOf op) args ((List.range bargs.length).map (b0 + ·)) body res k)
    | nm =>
      -- Operations added for the full semantics are tested here rather than as match arms: every string
      -- literal arm makes the kernel evaluation of this match slower (`decide_cbv` on Tier K
      -- certificates), and arms after the first few made it intractable.
      if nm == "scan" then do
        let (bargs, bops) ← regionOps? op 0
        let (σb, b0) := σ'.fresh (bargs.map (·.1))
        let body ← elabOps f .top σb bops
        let k ← elabOps f κ σ' rest
        some (.red (sigOf op) args ((List.range bargs.length).map (b0 + ·)) body res k)
      else if nm == "alloca" then do
        -- MD-29: block k's slice of the site's allocation, `blockId * stride` elements in
        let pa ← σ.lookup ("&" ++ (names.head?.getD ""))
        let a ← allocaDef? op
        let i32 : Ty := .tile [] (.int 32)
        let pty : Ty := .tile [] (.ptr a.elem none)
        let (σ1, b0) := σ'.fresh ["$alloca.bx", "$alloca.by", "$alloca.bz"]
        let (σ2, c) := σ1.fresh ["$alloca.stride"]
        let (σ3, pr) := σ2.fresh ["$alloca.disp"]
        let k ← elabOps f κ σ3 rest
        let cst : Sig := ⟨"cuda_tile.constant", some [⟨"value", some s!"dense<{a.stride}> : !cuda_tile.tile<i32>"⟩], none, [], [i32]⟩
        let mul : Sig := ⟨"cuda_tile.muli", none, none, [i32, i32], [i32]⟩
        let off : Sig := ⟨"cuda_tile.offset", none, none, [pty, i32], [pty]⟩
        some (.bid false b0 (.pure cst [] c 1 (.pure mul [b0, c] pr 1 (.pure off [pa, pr] res 1 k))))
      else if nm == "make_tensor_view" || nm == "make_partition_view" then do
        let k ← elabOps f κ { σ' with views := (names.headD "", op) :: σ'.views } rest
        some (.pure (sigOf op) args res names.length k)
      else if nm == "multimem_store_view_tko" || nm == "multimem_reduce_view_tko" || nm == "multimem_load_reduce_view_tko" then do
        -- MD-30: one access per replica, in a loop over r < R; replica r is the view rebuilt on the
        -- multicast pointer moved by r * D elements (hidden parameters `#R.p`, `#D.p`)
        let pv ← (σ.views.find? (·.1 == op.operands.headD "")).map (·.2)
        let tv ← (σ.views.find? (·.1 == pv.operands.headD "")).map (·.2)
        if tv.name != "cuda_tile.make_tensor_view" then none
        let bname := tv.operands.headD ""
        let ba ← σ.lookup bname
        let ra ← σ.lookup ("#R." ++ bname)
        let da ← σ.lookup ("#D." ++ bname)
        let tvArgs ← tv.operands.mapM σ.lookup
        let i32 : Ty := .tile [] (.int 32)
        let pty := tv.ins.headD (.other "?")
        let cst (v : Nat) : Sig := ⟨"cuda_tile.constant", some [⟨"value", some s!"dense<{v}> : !cuda_tile.tile<i32>"⟩], none, [], [i32]⟩
        let mul : Sig := ⟨"cuda_tile.muli", none, none, [i32, i32], [i32]⟩
        let off : Sig := ⟨"cuda_tile.offset", none, none, [pty, i32], [pty]⟩
        let keep := op.attrs.filter fun a => ["inbounds", "memory_ordering_semantics", "memory_scope"].contains a.key
        let seg (xs : List Nat) : Attr := ⟨"operandSegmentSizes", some ("array<i32: " ++ ", ".intercalate (xs.map toString) ++ ">")⟩
        let kind := (enumV op "reduction").getD "add"
        let segs := splitSegs (segsOf op) args
        let pvTy := op.ins.headD (.other "?")
        -- the replica view of iteration variable `iv`, then `inner`
        let replica (σb : ElabSt) (iv : Nat) (inner : ElabSt → Nat → Option STree) : Option STree := do
          let (σ1, d) := σb.fresh ["$mm.d"]
          let (σ2, q) := σ1.fresh ["$mm.q"]
          let (σ3, tv') := σ2.fresh ["$mm.tv"]
          let (σ4, pv') := σ3.fresh ["$mm.pv"]
          let t ← inner σ4 pv'
          some (.pure mul [iv, da] d 1 (.pure off [ba, d] q 1 (.pure (sigOf tv) (q :: tvArgs.drop 1) tv' 1
            (.pure (sigOf pv) [tv'] pv' 1 t))))
        let (σc, c0) := σ'.fresh ["$mm.c0", "$mm.c1", "$mm.t0"]
        let c1 := c0 + 1
        let t0 := c0 + 2
        let k ← elabOps f κ σc rest
        let tokInit (tok : List Nat) (t : STree) : STree := match tok with
          | [a] => .mov [a] t0 t
          | _ => .pure ⟨"cuda_tile.make_token", none, none, [], [.token]⟩ [] t0 1 t
        match op.short with
        | "load_reduce_view_tko" | "multimem_load_reduce_view_tko" =>
          let idx := segs.getD 1 []
          let tok := segs.getD 2 []
          let tileTy := op.outs.headD (.other "?")
          let comb ← mmCombine kind tileTy
          let idxTys := (op.ins.drop 1).take idx.length
          let ld (ntok : Nat) : Sig := ⟨"cuda_tile.load_view_tko", some (keep ++ [seg [1, idx.length, ntok]]), none,
            [pvTy] ++ idxTys ++ (if ntok == 1 then [.token] else []), [tileTy, .token]⟩
          -- replica 0 through the view itself, then replicas 1 .. R-1 combined in order
          let (σl, y0) := σc.fresh ["$mm.y0", "$mm.k0"]
          let (σb, iv) := σl.fresh ["$mm.iv", "$mm.acc", "$mm.tok"]
          let body ← replica σb iv fun σ4 pv' =>
            let (σ5, y) := σ4.fresh ["$mm.y", "$mm.k"]
            let (_, z) := σ5.fresh ["$mm.z"]
            some (.mem (ld 1) ([pv'] ++ idx ++ [iv + 2]) y 2 (.pure comb [iv + 1, y] z 1 (.done .cont [z, y + 1])))
          some (.pure (cst 0) [] c0 1 (.pure (cst 1) [] c1 1 (.pure (cst 0) [] t0 1
            (.mem (ld tok.length) ([args.headD 0] ++ idx ++ tok) y0 2
              (.loop false c1 ra c1 [y0, y0 + 1] iv body res 2 k)))))
        | _ =>
          let isRed := op.short == "multimem_reduce_view_tko"
          let x ← (segs.getD 1 []).head?
          let idx := segs.getD 2 []
          let tok := segs.getD 3 []
          let tileTy := op.ins.getD 1 (.other "?")
          let idxTys := (op.ins.drop 2).take idx.length
          let isF := match tileTy with | .tile _ (.float _) => true | _ => false
          let mode ← if isRed then mmMode kind isF else some 0
          let st : Sig := if isRed then
              ⟨"cuda_tile.atomic_red_view_tko", some (keep ++ [⟨"mode", some s!"{mode} : i32"⟩, seg [1, idx.length, 1, 1]]), none,
                [pvTy] ++ idxTys ++ [tileTy, .token], [.token]⟩
            else ⟨"cuda_tile.store_view_tko", some (keep ++ [seg [1, 1, idx.length, 1]]), none,
                [tileTy, pvTy] ++ idxTys ++ [.token], [.token]⟩
          let (σb, iv) := σc.fresh ["$mm.iv", "$mm.tok"]
          let body ← replica σb iv fun σ4 pv' =>
            let (_, t') := σ4.fresh ["$mm.t"]
            let ops := if isRed then [pv'] ++ idx ++ [x, iv + 1] else [x, pv'] ++ idx ++ [iv + 1]
            some (.mem st ops t' 1 (.done .cont [t']))
          some (.pure (cst 0) [] c0 1 (.pure (cst 1) [] c1 1 (tokInit tok
            (.loop false c0 ra c1 [t0] iv body res 1 k))))
      else
      if !op.regions.isEmpty then none else
      let k ← elabOps f κ σ' rest
      if nm == "get_global" then
        match σ.lookup ((attrV op "name").getD "") with
        | some a => some (.mov [a] res k)
        | none => none
      else if nm == "alloca" then none
      else if nm == "get_tile_block_id" then some (.bid false res k)
      else if nm == "get_num_tile_blocks" then some (.bid true res k)
      else if memOpNames.contains nm then some (.mem (sigOf op) args res names.length k)
      else some (.pure (sigOf op) args res names.length k)
where
  /-- leave a block, with `yield` (`y`) or by falling through -/
  leave : Nat → EK → Bool → List Nat → Option STree
    | _, .top, y, vals => some (.done (if y then .yld else .next) vals)
    | f, .ifK res σ rest up, _, vals => (elabOps f up σ rest).map (.mov vals res)

/-! ### Launches -/

inductive LArg where
  | ptr (alloc offset : Nat)
  | int (bits : Nat)
  deriving Repr

structure Launch where
  grid : Nat
  allocs : List (ElemTy × List Nat × Bool)   -- element type, initial bit patterns, writable
  args : List LArg

/-- Allocation layout (matches `scripts/tilesem`): bases start at 0x10000, spaced by at least 256
bytes and aligned to 256. -/
def layout (as : List (ElemTy × List Nat × Bool)) : Array Alloc :=
  (as.foldl (fun (acc : Array Alloc × Nat) (e, vals, wr) =>
    let base := acc.2
    let next := base + max (e.size * vals.length) 1 + 256
    (acc.1.push { base, elem := e, data := vals.toArray, writable := wr }, (next + 255) / 256 * 256)) (#[], 0x10000)).1

/-- The result of running a kernel: the outcome and the final state (trace included even on UB). -/
abbrev Outcome := Except Fail Unit × HS

def entryOf (root : Op) : Option Op :=
  let rec go : Nat → List Op → Option Op
    | 0, _ => none
    | _ + 1, [] => none
    | k + 1, o :: rest =>
      if o.name == "cuda_tile.entry" then some o
      else match go k ((o.regions.flatMap (·.blocks)).flatMap (·.ops)) with
        | some e => some e
        | none => go k rest
  go 64 [root]

/-- A module global (`global`): its symbol, element type, initial bit patterns and writability
(`constant` globals are read-only). -/
structure GlobalDef where
  name : String
  elem : ElemTy
  bits : List Nat
  writable : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

def elemOfName (n : String) : Option ElemTy := match n with
  | "i1" => some (.int 1) | "i8" => some (.int 8) | "i16" => some (.int 16) | "i32" => some (.int 32) | "i64" => some (.int 64)
  | "f16" => some (.float "f16") | "bf16" => some (.float "bf16") | "f32" => some (.float "f32") | "f64" => some (.float "f64")
  | "tf32" => some (.float "tf32")
  | "f8E4M3FN" | "f8E5M2" | "f8E8M0FNU" | "f8E5M3FNU" => some (.float n)
  | _ => none

/-- The items of the module containing the entry. -/
def moduleItems (root : Op) : List Op :=
  let rec go : Nat → List Op → List Op
    | 0, _ => []
    | _ + 1, [] => []
    | k + 1, o :: rest =>
      if o.name == "cuda_tile.module" then (o.regions.flatMap (·.blocks)).flatMap (·.ops)
      else match go k ((o.regions.flatMap (·.blocks)).flatMap (·.ops)) with
        | [] => go k rest
        | l => l
  go 64 [root]

/-- A `global`'s definition from its generic form (`value = dense<...> : !cuda_tile.tile<NxE>`). -/
def globalDef? (o : Op) : Option GlobalDef := do
  let name := ((attrV o "sym_name").getD "").replace "\"" ""
  let v ← attrV o "value"
  let body := match v.splitOn "dense<" with
    | _ :: rest => ((("dense<".intercalate rest).splitOn ">").head?).getD ""
    | _ => ""
  let ty := ((v.splitOn "tile<").getLast?.getD "").takeWhile (· != '>') |>.toString
  let parts := ty.splitOn "x"
  let elem ← elemOfName ((parts.getLast?).getD ty)
  let shape ← parts.dropLast.mapM String.toNat?
  let bits ← denseBits elem body
  -- a splat initializes every element (as `constant`); otherwise one literal per element
  let k := numel shape
  let bits := if bits.length == 1 then List.replicate k bits[0]! else bits
  if bits.length != k then none
  pure { name, elem, bits, writable := (o.attr? "constant").isNone }

/-- The module's `global` operations. -/
def globalOps (root : Op) : List Op := (moduleItems root).filter (·.name == "cuda_tile.global")

def globalDefs (root : Op) : List GlobalDef := (globalOps root).filterMap globalDef?

/-- The module globals' attributes (all of a global's definition: symbol, initializer and type,
alignment, visibility, constancy). -/
def globalAttrs (root : Op) : List (List Attr × List Attr) := (globalOps root).map fun o => (o.attrs, o.disc)

/-- The entry's top-level `alloca`s. -/
def allocaDefs (root : Op) : List AllocaDef :=
  match entryOf root with
  | none => []
  | some e => match regionOps? e 0 with
    | none => []
    | some (_, ops) => ops.filterMap allocaDef?

/-- The attributes of the entry's top-level `alloca`s (element count, alignment, and the rest). -/
def allocaAttrs (root : Op) : List (List Attr) :=
  match entryOf root with
  | none => []
  | some e => match regionOps? e 0 with
    | none => []
    | some (_, ops) => (ops.filter (·.name == "cuda_tile.alloca")).map (·.attrs)

/-- An elaborated kernel: entry parameter types and the body tree (parameters are atoms 0..n-1). -/
structure Kernel where
  params : List Ty
  body : STree

/-- Module globals are pointer parameters after the entry's own (their allocations' contents and
writability are fixed by the contract, `Contract.withGlobals`); `get_global @g` reads `@g`'s. -/
def elabKernel (root : Op) : Option Kernel := do
  let e ← entryOf root
  let (ps, ops) ← regionOps? e 0
  let gs := globalDefs root
  let ads := allocaDefs root
  let mcs := (ps.filter (isMcTy ·.2)).map (·.1)
  let (σ, _) := ({} : ElabSt).fresh (ps.map (·.1) ++ gs.map ("@" ++ ·.name) ++ ads.map ("&" ++ ·.res) ++
    mcs.flatMap (fun p => ["#R." ++ p, "#D." ++ p]))
  let t ← elabOps 100000 .top σ ops
  return { params := ps.map (·.2) ++ gs.map (fun g => .tile [] (.ptr g.elem none)) ++
    ads.map (fun a => .tile [] (.ptr a.elem none)) ++ mcs.flatMap (fun _ => [.tile [] (.int 32), .tile [] (.int 32)]), body := t }

/-- The entry parameters' values. A parameter without an argument (a malformed launch) reads as
integer 0, so every scalar tile parameter holds a value of its declared type (`Meta.paramVals_fit`). -/
def paramVals (K : Kernel) (L : Launch) : List Val :=
  let allocs := layout L.allocs
  K.params.mapIdx fun i t => match L.args.getD i (.int 0), t with
    | .ptr i off, .tile _ e =>
      let addr := allocs[i]!.base + off * (match e with | .ptr p _ => p.size | _ => 1)
      scalarTile e (match e with | .int w => mask w addr | _ => addr)
    | .int b, .tile _ e => scalarTile e (mask e.width b)
    | _, _ => .tile default

def runBlocks (fm : FloatModel) (K : Kernel) (L : Launch) : Nat → M Unit
  | 0 => pure ()
  | k + 1 => do
    runBlocks fm K L k
    Eff.setBlk k (.ret ())
    let (ctrl, _) ← exec fm { blk := k, grid := L.grid } K.body (bindN (fun _ => default) 0 (paramVals K L))
    match ctrl with
    | .ret | .next => pure ()
    | _ => liftM (ub "entry body ended with a loop terminator" : PM Unit)

/-- The effect tree of a launch. -/
def program (fm : FloatModel) (root : Op) (L : Launch) : M Unit :=
  match elabKernel root with
  | none => liftM (unsup "kernel outside TIV-Core-13.5 (elaboration failed)" : PM Unit)
  | some K => runBlocks fm K L L.grid

def Launch.initState (L : Launch) : HS := { allocs := layout L.allocs }

def run (fm : FloatModel) (o : Oracle) (root : Op) (L : Launch) : Outcome :=
  handle o (program fm root L) L.initState

/-! ### The specification objects of §5.1 -/

def Launch.init (L : Launch) : Nat → Nat := initAt (layout L.allocs)

/-- Observation: final element values of every allocation, determined by the trace (MD-8). -/
def obsMem (L : Launch) (tr : List Event) : List (List Nat) :=
  (layout L.allocs).toList.map fun a => (List.range a.data.size).map fun i => seqValue tr L.init (a.base + i * a.elem.size)

/-- Executable final memory (from the handler's memory map). Equal to `obsMem` (`Meta.memory_eq_obsMem`). -/
def Outcome.memory (L : Launch) (r : Outcome) : List (List Nat) :=
  (layout L.allocs).toList.map fun a => (List.range a.data.size).map fun i =>
    let x := a.base + i * a.elem.size
    r.2.mem.getD x (L.init x)

/-- An execution (fixed by an oracle) is legal when its reads are consistent (MD-17). -/
def LegalExecution (fm : FloatModel) (P : Op) (L : Launch) (o : Oracle) : Prop :=
  ConsistentRF (run fm o P L).2.trace.toList L.init

/-- Every legal execution completes (no immediate undefined behavior, nothing outside the fragment)
and is race-free. UNSUPPORTED executions count as undefined, which is conservative. -/
def Defined (fm : FloatModel) (P : Op) (L : Launch) : Prop :=
  ∀ o, LegalExecution fm P L o →
    (run fm o P L).1 = .ok () ∧ RaceFree (run fm o P L).2.trace.toList

/-- Final memories of legal executions that complete. -/
def Observations (fm : FloatModel) (P : Op) (L : Launch) : List (List Nat) → Prop :=
  fun mem => ∃ o, LegalExecution fm P L o ∧ (run fm o P L).1 = .ok () ∧
    obsMem L (run fm o P L).2.trace.toList = mem

end TIV.Sem
