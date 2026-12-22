import TIV.Meta.Ref

/-! # The attention reference (A.6)

The float computation of `cutile_AttentionFMHA_0` on head 0 of a 1 x 16 x 64 x 64 launch with
scale 0.125 and causal offset 0, as reference expressions over shared definitions: the scores
`S = Q Kᵀ`, the scaled row maxima, the unnormalized probabilities, the row sums and `acc = P V`.
Used by the specification certificate (`proofs/certs/spec_AttentionFMHA_0_O3.lean`) and by the
exact-arithmetic theorem (`Meta/Exact.lean`). -/

namespace TIV.Meta.Attn

open TIV.Sem TIV.Meta.Par

def ef16 : ElemTy := .float "f16"
def ef32 : ElemTy := .float "f32"
def NEGINF : Nat := 0xFF800000
def SCALE : Nat := 0x3E000000
def LOG2E : Nat := (literalBits ef32 "1.44269502").getD 0
/-- The softmax scale in base 2: the kernel's `scale * log2 e`. -/
def QS : Ex := .ar "mulf" ef32 [.lit SCALE, .lit LOG2E]
/-- The causal mask added to score (r, s). -/
def maskE (r s : Nat) : Ex := .lit (if s ≤ r then 0 else NEGINF)
/-- The masked score (r, s); `S = Q K^T` is shared definition 0. -/
def sE (r s : Nat) : Ex := .ar "addf" ef32 [.mo 0 (r * 64 + s), maskE r s]
/-- The row maximum, scaled (definition `1 + r`). -/
def mE (r : Nat) : Ex :=
  .ar "maxf" ef32 [.lit NEGINF, .ar "mulf" ef32 [.sum "maxf" ef32 NEGINF ((List.range 64).map (sE r)), QS]]
/-- The unnormalized probability (r, s) (definition `65 + 64 r + s`). -/
def pE (r s : Nat) : Ex := .ar "exp2+ftz" ef32 [.ar "fma" ef32 [sE r s, QS, .ar "negf" ef32 [.ref (1 + r)]]]
/-- The rescaling factor of the online softmax from its initial state. -/
def alphaE (r : Nat) : Ex := .ar "exp2+ftz" ef32 [.ar "subf" ef32 [.lit NEGINF, .ref (1 + r)]]
/-- The row sum (definition `4161 + r`). -/
def lE (r : Nat) : Ex :=
  .ar "fma" ef32 [.lit 0, alphaE r, .sum "addf" ef32 0 ((List.range 64).map fun s => .ref (65 + r * 64 + s))]
/-- The operands of `S = Q Kᵀ`: Q row-major, K transposed (lane `(d, s)` is `K[s][d]`), zero accumulator. -/
def sA : List Ex := (List.range 4096).map (.inp 0)
def sB : List Ex := (List.range 4096).map fun q => .inp 1 ((q % 64) * 64 + q / 64)
def sC : List Ex := (List.range 4096).map fun _ => .lit 0
/-- The operands of `acc = f16(P) V + 0 · alpha`. -/
def pA : List Ex := (List.range 4096).map fun q => .cv ef32 ef16 (.ref (65 + q))
def pB : List Ex := (List.range 4096).map (.inp 2)
def pC : List Ex := (List.range 4096).map fun q => .ar "mulf" ef32 [.lit 0, alphaE (q / 64)]
/-- Shared definitions: S, the row maxima, the probabilities, the row sums, and acc = P V. -/
def D : List Ex :=
  [.mmd ef16 ef32 64 64 64 sA sB sC] ++
  (List.range 64).map mE ++ (List.range 4096).map (fun q => pE (q / 64) (q % 64)) ++ (List.range 64).map lE ++
  [.mmd ef16 ef32 64 64 64 pA pB pC]
/-- The output element (r, d) of head 0. -/
def oE (q : Nat) : Ex := .cv ef32 ef16 (.ar "divf+#cuda_tile.rounding<approx>+ftz" ef32 [.mo 4225 q, .ref (4161 + q / 64)])
/-- The reference memory: Q, K, V unchanged; O is the attention output on head 0 and unchanged elsewhere. -/
def REF : List (List Ex) :=
  [(List.range 65536).map (.inp 0), (List.range 65536).map (.inp 1), (List.range 65536).map (.inp 2),
   (List.range 65536).map fun i => if i < 4096 then oE i else .inp 3 i]

end TIV.Meta.Attn
