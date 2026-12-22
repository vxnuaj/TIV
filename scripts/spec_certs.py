"""Prove that NVIDIA's -O3 output of a real kernel meets a mathematical specification.

For each kernel, the generated certificate proves in Lean:
  * the -O0 source P meets the specification S on every launch the kernel's contract admits, for
    every float model (`Meta.Par.meets_param`: one run under the term float model, inverted through
    `Den`);
  * the checker accepts (P, Q) for the -O3 output Q, so Q refines P (`Meta.check_refines`);
  * hence Q meets S (`Meta.Spec.meets_of_refines`, the composition theorem).

The facts are checked by evaluation: `decide_cbv` (Tier K) first, then `native_decide` (Tier N).

Usage:  .venv/bin/python -I scripts/spec_certs.py [VectorAddition_0 Transpose_0 ...]
Writes proofs/certs/spec_<kernel>_O3.lean and experiments/specs/results.json.
"""
import json
import pathlib
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import acceptance_certs as pc  # noqa: E402  (run_capped: 8 GB cap, kill on timeout)
import os  # noqa: E402
pc.MEMORY_MB = int(os.environ.get("SPEC_MEMORY_MB", "8192"))
LIMIT = int(os.environ.get("SPEC_LIMIT", "3600"))

TP = str(ROOT / "lean" / ".lake" / "build" / "bin" / "tiv")
SRC = ROOT / "experiments" / "out" / "realistic"
CONTRACTS = ROOT / "experiments" / "contracts" / "realistic"
OUT = ROOT / "experiments" / "specs"


def tp(*a):
    return subprocess.run([TP, *map(str, a)], capture_output=True, text=True, check=True).stdout.strip()


def ref_kernel(doc, ref, **kw):
    """A kernel specified by reference expressions `REF` over shared definitions `D` (Meta/Ref.lean):
    the table is built from them, and the per-kernel proof is the generic `ev_mem` plus one
    evaluation."""
    return dict(
        doc=doc, tiers=("N",), defs=ref,
        spec="fun fm L m => F2 (F2 (Ev fm (contents L) D)) REF m",
        tab="buildTab D REF",
        term="refT TAB D REF",
        post="""/-- Every shared definition and reference expression is encoded in the table. -/
theorem ref_ok : refOK TAB D REF = true := by native_decide""",
        inv="""  exact ev_ref ref_ok hm""", **kw)


# Per kernel: the specification (a Lean `Spec`), the expected term memory `T`, and the proof that
# every memory `T` denotes satisfies the specification.
KERNELS = {
    "VectorAddition_0": dict(
        doc="Inputs A and B are unchanged, and output element i is the float model's `addf` of A[i] and B[i].",
        spec="""fun fm L m => m = [(List.range 16).map (contents L 0), (List.range 16).map (contents L 1),
    (List.range 16).map fun i => fm.arith "addf" (.float "f32") [contents L 0 i, contents L 1 i]]""",
        tab="""(List.range 16).map fun i => Call.arith "addf" (.float "f32") [atom 0 i, atom 1 i]""",
        term="""[(List.range 16).map (atom 0), (List.range 16).map (atom 1), (List.range 16).map fun i => enc (0 + i) 0]""",
        inv="""  simp only [T] at hm
  unfold S
  cases hm with
  | cons h0 hm => cases hm with
    | cons h1 hm => cases hm with
      | cons h2 hm =>
        cases hm
        have r : ∀ k ∈ List.range 16, k < 2 ^ 64 := fun k hk => by have := List.mem_range.mp hk; omega
        have hl : ∀ k ∈ List.range 16, k < 2 ^ 64 ∧ 0 + k < 2 ^ 64 ∧
            TAB[0 + k]? = some (.arith "addf" (.float "f32") [atom 0 k, atom 1 k]) := fun k hk => by
          have := List.mem_range.mp hk
          exact ⟨by omega, by omega, by simp [TAB, List.getElem?_map, List.getElem?_range this]⟩
        rw [den_atoms_inv (σ := id) (by decide) r h0, den_atoms_inv (σ := id) (by decide) r h1,
          den_binop_inv (by decide) (by decide) hl h2]
        rfl"""),
    "Transpose_0": dict(
        doc="Input A is unchanged, and output B is A transposed: for the 128 x 128 row-major matrices, B[r][c] = A[c][r] (bit-exact; no float operation is involved).",
        spec="""fun _ L m => m = [(List.range 16384).map (contents L 0),
    (List.range 16384).map fun k => contents L 0 ((k % 128) * 128 + k / 128)]""",
        term="""[(List.range 16384).map (atom 0), (List.range 16384).map fun k => atom 0 ((k % 128) * 128 + k / 128)]""",
        inv="""  simp only [T] at hm
  unfold S
  cases hm with
  | cons h0 hm => cases hm with
    | cons h1 hm =>
      cases hm
      have r : ∀ k ∈ List.range 16384, k < 2 ^ 64 := fun k hk => by have := List.mem_range.mp hk; omega
      have r' : ∀ k ∈ List.range 16384, (k % 128) * 128 + k / 128 < 2 ^ 64 := fun k hk => by
        have := List.mem_range.mp hk; omega
      rw [den_atoms_inv (σ := id) (by decide) r h0, den_atoms_inv (by decide) r' h1]
      rfl"""),
    "MatMul_1": dict(
        mm=True,
        doc="Inputs A and B (16 x 16, f16) are unchanged, and output element (r, c) is the float model's f32-to-f16 conversion of lane (r, c) of its `mma` (f16 operands, f32 accumulator, 128 x 64 by 64 x 256) on A zero-padded to 128 x 64, B zero-padded to 64 x 256, and a zero accumulator: the kernel's tiling of C = A B, for every float model whose `mma` returns m * n results.",
        defs="""/-- The tiles the kernel multiplies: A zero-padded to 128 x 64, and B to 64 x 256. -/
def Apad (L : Launch) : Array Nat :=
  ((List.range 8192).map fun q => if q / 64 < 16 ∧ q % 64 < 16 then contents L 0 ((q / 64) * 16 + q % 64) else 0).toArray

def Bpad (L : Launch) : Array Nat :=
  ((List.range 16384).map fun q => if q / 256 < 16 ∧ q % 256 < 16 then contents L 1 ((q / 256) * 16 + q % 256) else 0).toArray

/-- The same tiles in the term run. -/
def A1 : Array Nat :=
  ((List.range 8192).map fun q => if q / 64 < 16 ∧ q % 64 < 16 then atom 0 ((q / 64) * 16 + q % 64) else 0).toArray

def B1 : Array Nat :=
  ((List.range 16384).map fun q => if q / 256 < 16 ∧ q % 256 < 16 then atom 1 ((q / 256) * 16 + q % 256) else 0).toArray""",
        tab="""Call.mma ⟨.float "f16", .float "f32", 128, 64, 256, A1, B1, Array.replicate 32768 0⟩ ::
    (List.range 32768).map fun j => Call.conv (.float "f32") (.float "f16") (enc 0 j)""",
        spec="""fun fm L m => m = [(List.range 256).map (contents L 0), (List.range 256).map (contents L 1),
    (List.range 256).map fun q => fm.conv (.float "f32") (.float "f16")
      ((fm.mma (.float "f16") (.float "f32") 128 64 256 (Apad L) (Bpad L) (Array.replicate 32768 0))[(q / 16) * 256 + q % 16]!)]""",
        term="""[(List.range 256).map (atom 0), (List.range 256).map (atom 1),
    (List.range 256).map fun q => enc (1 + ((q / 16) * 256 + q % 16)) 0]""",
        inv="""  simp only [T] at hm
  unfold S
  cases hm with
  | cons h0 hm => cases hm with
    | cons h1 hm => cases hm with
      | cons h2 hm =>
        cases hm
        have r : ∀ k ∈ List.range 256, k < 2 ^ 64 := fun k hk => by have := List.mem_range.mp hk; omega
        rw [den_atoms_inv (σ := id) (by decide) r h0, den_atoms_inv (σ := id) (by decide) r h1]
        have hout := f2_map_inv (l := List.range 256)
          (g := fun q => fm.conv (.float "f32") (.float "f16")
            ((fm.mma (.float "f16") (.float "f32") 128 64 256 (Apad L) (Bpad L) (Array.replicate 32768 0))[(q / 16) * 256 + q % 16]!))
          (fun q hq y hy => by
            have hq' := List.mem_range.mp hq
            have hjb : (q / 16) * 256 + q % 16 < 32768 := by omega
            have hc : TAB[1 + ((q / 16) * 256 + q % 16)]? = some (.conv (.float "f32") (.float "f16") (enc 0 ((q / 16) * 256 + q % 16))) := by
              rw [show 1 + ((q / 16) * 256 + q % 16) = ((q / 16) * 256 + q % 16) + 1 by omega]
              unfold TAB
              rw [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range hjb]
              rfl
            obtain ⟨y', hd, rfl⟩ := den_conv_inv hc (by omega) hy
            obtain ⟨A2, B2, C2, hA, hB, hC, rfl⟩ := den_mma_inv (t := ⟨.float "f16", .float "f32", 128, 64, 256, A1, B1,
              Array.replicate 32768 0⟩) rfl (by decide) (by omega) hd
            have eA : A2 = Apad L := by
              have := den_pad_inv (l := List.range 8192) (P := fun q => q / 64 < 16 ∧ q % 64 < 16) (g := fun q => (q / 64) * 16 + q % 64)
                (j := 0) (by decide) (fun k hk _ => by have := List.mem_range.mp hk; omega) (by simpa [A1] using hA)
              rw [array_eq_of_toList this]; rfl
            have eB : B2 = Bpad L := by
              have := den_pad_inv (l := List.range 16384) (P := fun q => q / 256 < 16 ∧ q % 256 < 16) (g := fun q => (q / 256) * 16 + q % 256)
                (j := 1) (by decide) (fun k hk _ => by have := List.mem_range.mp hk; omega) (by simpa [B1] using hB)
              rw [array_eq_of_toList this]; rfl
            have eC : C2 = Array.replicate 32768 0 := by
              rw [Array.toList_replicate] at hC
              have := den_zeros_inv hC
              rw [array_eq_of_toList this, List.toArray_replicate]
            simp only [eA, eB, eC]) h2
        rw [hout]
        rfl"""),
    "LayerNorm_0": ref_kernel(
        doc="LayerNorm backward (the weight and bias gradients): inputs A and B (16 x 16, f32) are unchanged, and output element c of each gradient is the bf16 conversion of a sum of column c of its input, padded to 32 rows with zeros, with each entry first added to the accumulator's +0, in any order of the 32 rows.",
        # The specification is generated from a Python reference by scripts/ref2lean.py (A.7):
        # experiments/specs/refs/layernorm_bwd_dwdb.py -> .lean.
        ref=(ROOT / "experiments" / "specs" / "refs" / "layernorm_bwd_dwdb.lean").read_text().rstrip()),
    "LayerNorm_2": ref_kernel(
        doc="LayerNorm forward on a 16 x 16 bf16 input X with bf16 weight W and bias B and eps = 1e-5 (f32 bits 0x3727C5AC): for each row r, Mean[r] is the f32 sum of the row (padded with zeros to 1024 lanes, in any order) divided by 16; Rstd[r] is 1 / sqrt(the sum of (X[r][k] - Mean[r])^2 over the row (zeros past column 16), divided by 16, plus eps); and Y[r][k] is the bf16 conversion of fma((X[r][k] - Mean[r]) * Rstd[r], W[k], B[k]). Every operation is the float model's own; X, W and B are unchanged.",
        ref="""def ef32 : ElemTy := .float "f32"
def ebf16 : ElemTy := .float "bf16"
/-- eps = 1e-5 and 1.0, as f32 bits. -/
def EPS : Nat := 0x3727C5AC
def ONE : Nat := 0x3F800000

/-- Lane `k` of row `r` of X converted to f32 (zero past the 16 columns). -/
def xk (r k : Nat) : Ex := .cv ebf16 ef32 (if k < 16 then .inp 0 (r * 16 + k) else .lit 0)
/-- The row mean: the sum over the 1024 lanes of the loop's +0 accumulation, divided by 16. -/
def meanE (r : Nat) : Ex :=
  .ar "divf" ef32 [.sum "addf" ef32 0 ((List.range 1024).map fun k => .ar "addf" ef32 [.lit 0, xk r k]), .ofI ef32 16]
/-- The reciprocal standard deviation, using the row's mean (shared definition `2 r`). -/
def rstdE (r : Nat) : Ex :=
  .ar "divf" ef32 [.lit ONE, .ar "sqrt" ef32 [.ar "addf" ef32 [.ar "divf" ef32 [.sum "addf" ef32 0
    ((List.range 1024).map fun k => .ar "addf" ef32 [.lit 0, .ar "fpowi" ef32
      [if k < 16 then .ar "subf" ef32 [xk r k, .ref (2 * r)] else .lit 0, .lit 2]]), .ofI ef32 16], .lit EPS]]]
/-- Shared definitions: row `r`'s mean is `2 r` and its rstd is `2 r + 1`. -/
def D : List Ex := (List.range 16).flatMap fun r => [meanE r, rstdE r]
/-- Output element `(r, k)`. -/
def yE (r k : Nat) : Ex :=
  .cv ef32 ebf16 (.ar "fma" ef32 [.ar "mulf" ef32 [.ar "subf" ef32 [xk r k, .ref (2 * r)], .ref (2 * r + 1)],
    .cv ebf16 ef32 (.inp 1 k), .cv ebf16 ef32 (.inp 2 k)])
/-- The reference memory: X, W, B unchanged, then Y, Mean, Rstd. -/
def REF : List (List Ex) :=
  [(List.range 256).map (.inp 0), (List.range 16).map (.inp 1), (List.range 16).map (.inp 2),
   (List.range 256).map (fun q => yE (q / 16) (q % 16)),
   (List.range 16).map (fun r => .ref (2 * r)), (List.range 16).map (fun r => .ref (2 * r + 1))]"""),
    "AttentionFMHA_0": ref_kernel(
        doc="Causal attention (FlashAttention form) on head 0 of 1 x 16 x 64 x 64 f16 Q, K, V with scale 0.125: Q, K, V are unchanged, O outside head 0 is unchanged, and O[r][d] (r, d < 64) is the f16 conversion of acc[r][d] / l[r], where S = mma(Q, K^T, 0), m[r] = max(-inf, max over s of (S[r][s] + mask) * qs), p[r][s] = exp2(fma(S[r][s] + mask, qs, -m[r])), l[r] = fma(0, exp2(-inf - m[r]), sum over s of p[r][s]), acc = mma(f16(p), V, 0 * exp2(-inf - m[r])), mask = 0 if s <= r else -inf, and qs = 0.125 * 1.44269502 (the float model's own multiply). Every operation is the float model's own; maxima and sums in any order.",
        mm=True,
        extra=r"""
/-- **NVIDIA's -O3 output computes causal softmax attention under exact arithmetic.** For every
float model with an exact reading `E` (Meta/Exact.lean) and finite inputs Q, K, V, every final
memory of `Q` on an admitted launch has output element `(r, d)` of head 0 equal to
`Σ_{s ≤ r} 2^(qs S[r][s]) V[s][d] / Σ_{s ≤ r} 2^(qs S[r][s])`, `S = Q Kᵀ`, `qs = scale · log2 e`. -/
theorem result_exact (fm : FloatModel) (hn : MmaN fm) (X : ExField) (E : ExactM fm X) (sc lg : X.F)
    (hsc : E.φ Attn.SCALE = some sc) (hlg : E.φ Attn.LOG2E = some lg) :
    Spec.Meets fm Q (fun L => C.admitsLaunch L = true) (fun _ L m =>
      (∀ j i, j < 3 → (E.φ (contents L j i)).isSome) → ∀ q, q < 4096 →
        E.φ ((m.getD 3 [])[q]!) = some (X.div
          (X.sum (List.range (q / 64 + 1)) fun s =>
            X.mul (X.exp2 (X.mul (Attn.Sv E (c := contents L) (q / 64) s) (X.mul sc lg)))
              (Attn.qv E (c := contents L) 2 (s * 64 + q % 64)))
          (X.sum (List.range (q / 64 + 1)) fun s => X.exp2 (X.mul (Attn.Sv E (c := contents L) (q / 64) s) (X.mul sc lg))))) :=
  Spec.meets_mono (result fm hn) fun L _ _ hS hin _ hq => Attn.attention_mem_exact E hin sc lg hsc hlg hS hq
""",
        ref="""/-- The reference lives in the library (`Meta/AttnRef.lean`), shared with the exact-arithmetic theorem. -/
def D : List Ex := TIV.Meta.Attn.D
def REF : List (List Ex) := TIV.Meta.Attn.REF"""),
    # NVIDIA TileGym's MLA decoding kernel (split-KV form), one tile block
    "MLA_prefill": ref_kernel(
        doc="Causal multi-head latent attention prefill (TileGym `_prefill_mla_kernel`, grid 2) for head 0 of 16, 128 queries and 128 keys in two 64-row tiles, head dimension 128, position-embedding dimension 64, scale 1/sqrt(192); heads 1 to 15 overlap head 0 in memory (head stride 8), which the kernel never reads. Q, QPE, K, KPE and V are unchanged, and O[r][d] for query row r of head 0 is the bf16 conversion of acc[r][d] / l[r] (the float model's approximate `divf` with flush to zero), the online-softmax result over the key tiles t <= r / 64 with the causal mask (masked scores -1e6): with qs = scale * 1.44269502, s = Q K^T + QPE KPE^T, m' = maxf(m, qs * max_c s), p = exp2(fma(s, qs, -m')), l' = fma(l, exp2(m - m'), sum_c p), acc' = bf16(p) V + acc * exp2(m - m'), from acc = 0, l = 1, m = -inf; `exp2` is the model's with flush to zero. Every other O element is unchanged. Maxima and sums in any order.",
        mm=True,
        p0=ROOT / "experiments/out/tilegym/_prefill_mla_kernel_Kt2_A4bf16_1s1_7v8l0_8t1_ai16_p16_A4bf16_1s1_7v8l0_8t1_ai16_p16_A4bf16_1s1_7v8l0_8t1_ai16_p16_A4bf16_3s1_7v8l0_8i16t1_p16_A4bf16_1_2586c91cea.O0.generic.mlir",
        q3=ROOT / "experiments/out/tilegym/_prefill_mla_kernel_Kt2_A4bf16_1s1_7v8l0_8t1_ai16_p16_A4bf16_1s1_7v8l0_8t1_ai16_p16_A4bf16_1s1_7v8l0_8t1_ai16_p16_A4bf16_3s1_7v8l0_8i16t1_p16_A4bf16_1_2586c91cea.O3.generic.mlir",
        ref=(ROOT / "experiments" / "specs" / "refs" / "mla_prefill_ref.lean").read_text().rstrip()),
    "MLA_decode": ref_kernel(
        doc="Multi-head latent attention decoding (TileGym `_naive_absorb_mla_transpose_kernel`, block 0 of 4 KV splits) on 16 heads with latent dimension 512, position-embedding dimension 64, 128 keys and scale 0.125: Q, QPE, K, V and KPE are unchanged, and for head h, Out[h][0][d] is the f16 conversion of acc[d][h] / l[h] and L[h][0] is m[h] + log2 l[h], where qk[n][h] = sum_j KPE[n][j] QPE[h][j] + sum_d K[n][d] Q[h][d], m[h] = max(-inf, qs * max_n qk[n][h]), p[n][h] = exp2(fma(qk[n][h], qs, -m[h])), l[h] = sum_n fma(1, exp2(-inf - m[h]), p[n][h]), acc[d][h] = sum_n V[n][d] f16(p[n][h]) + 0 * exp2(-inf - m[h]), and qs = 0.125 * 1.44269502; the other splits of Out and L are unchanged. Every operation is the float model's own (the kernel's approximate division is the model's `divf`); maxima and sums in any order.",
        mm=True,
        p0=ROOT / "experiments/out/tilegym/_naive_absorb_mla_transpose_kernel_Kt2_A3f16_1s1_3v8l0_4t1_6i16_p16_A3f16_1s1_3v8l0_4t1_6i16_p16_A3f16_1s1_3v8l0_4t1_6i16_p16_A3f16_1s1_3v8l0_4t1_6i16_2884ef4798.O0.generic.mlir",
        q3=ROOT / "experiments/out/tilegym/_naive_absorb_mla_transpose_kernel_Kt2_A3f16_1s1_3v8l0_4t1_6i16_p16_A3f16_1s1_3v8l0_4t1_6i16_p16_A3f16_1s1_3v8l0_4t1_6i16_p16_A3f16_1s1_3v8l0_4t1_6i16_2884ef4798.O3.generic.mlir",
        ref=(ROOT / "experiments" / "specs" / "refs" / "mla_decode_ref.lean").read_text().rstrip()),
}


def cert(name, k, P, Q, C, tactic):
    mm = "true" if k.get("mm") else "false"
    tab = k.get("tab", "[]")
    hyp = " (hn : MmaN fm)" if k.get("mm") else ""
    hmm = "(fun _ => hn)" if k.get("mm") else "(fun h => absurd h (by decide))"
    return f"""-- TIV specification certificate. Generated by scripts/spec_certs.py; do not edit.
import TIV

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

namespace TIV.Spec8.{name}

open TIV TIV.Sem TIV.Check TIV.Meta TIV.Meta.Par

/-- The source (-O0). -/
def P : Op := {P}

/-- NVIDIA's -O3 output. -/
def Q : Op := {Q}

/-- The kernel's contract, as validated against the schema. -/
def C : TIV.Contract.Contract := {C}

/-- The contract's one argument list. -/
def args0 : List LArg := (argCands C).headD []

/-- The term launch: every admitted launch has this one (`termLaunch_admits`). -/
def LT : Launch := termLaunch (zeroLaunch C args0)

{k.get("defs", "")}

/-- **The specification.** {k["doc"]} -/
def S : Spec.Spec := {k["spec"]}

/-- The term run's float-call table (empty when the kernel makes no float calls). -/
def TAB : List Call := {tab}

/-- The term run's expected final memory. -/
def T : List (List Nat) := {k["term"]}

{k.get("post", "")}

def runOK (b : Bool) : Bool :=
  match elabKernel P, handle termOracle (program (termModel b TAB) P LT) LT.initState with
  | some K, (.ok (), s) => (pchk {mm} K.body (argLv (bindN (fun _ => default) 0 (paramVals K LT)))).isSome && raceFreeFast s.trace.toList && memList LT s == T
  | _, _ => false

def facts : Bool :=
  boundedC C && (argCands C).length == 1 && decide (C.allocs.length ≤ 2 ^ 32) && C.allocs.all (·.count ≤ 2 ^ 64) &&
    noBoolB LT && check P Q

theorem facts_ok : facts = true := by {tactic}

/-- The term run under both readings of undefined behavior. The reading is a runtime value here,
so neither run is cached as a closed term while the other runs. -/
theorem runs_ok : [true, false].all runOK = true := by {tactic}

theorem one_args {{l : List (List LArg)}} (h : l.length = 1) : l = [l.headD []] := by
  match l, h with
  | [a], _ => rfl

theorem spec_of_term (fm : FloatModel) (L : Launch) (m : List (List Nat)) (hm : F2 (F2 (Den fm (contents L) TAB)) T m) :
    S fm L m := by
{k["inv"]}

/-- The source meets the specification on every admitted launch, for every float model. -/
theorem source_meets (fm : FloatModel){hyp} : Spec.Meets fm P (fun L => C.admitsLaunch L = true) S := by
  have hf := facts_ok
  simp only [facts, Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨⟨⟨⟨hb, hone⟩, hcl⟩, hcc⟩, hnb⟩, hck⟩ := hf
  have hrs := runs_ok
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hrs
  obtain ⟨hrt, hrf⟩ := hrs
  have hrun : runOK fm.strictUB = true := by cases fm.strictUB <;> assumption
  unfold runOK at hrun
  split at hrun
  · rename_i K s hK hT
    simp only [Bool.and_eq_true, beq_iff_eq] at hrun
    obtain ⟨⟨hp, hrace⟩, hmem⟩ := hrun
    refine meets_param (τ := TAB) S _ P K hK {mm} {hmm} fun L hL => ?_
    obtain ⟨hj, hl⟩ := admits_bounds C ⟨of_decide_eq_true hcl, hcc⟩ hL
    have hLT : termLaunch L = LT := termLaunch_admits C hb args0 (one_args hone) hL
    refine ⟨hj, hl, by rw [hLT]; exact noBool_of hnb, by rw [hLT]; exact hp, s, by rw [hLT]; exact hT, raceFreeFast_sound _ hrace, fun m hm => ?_⟩
    rw [hLT, hmem] at hm
    exact spec_of_term fm L m hm
  · cases hrun

/-- **NVIDIA's -O3 output meets the specification** on every admitted launch, for every float
model: the composition of `source_meets` with the checker's refinement theorem. -/
theorem result (fm : FloatModel){hyp} : Spec.Meets fm Q (fun L => C.admitsLaunch L = true) S := by
  have hf := facts_ok
  simp only [facts, Bool.and_eq_true] at hf
  exact Spec.meets_of_refines (check_refines P Q hf.2 fm _) (source_meets fm{" hn" if k.get("mm") else ""})
{k.get("extra", "")}
end TIV.Spec8.{name}
"""


def main():
    names = sys.argv[1:] or list(KERNELS)
    OUT.mkdir(parents=True, exist_ok=True)
    prev = OUT / "results.json"
    results = json.loads(prev.read_text()) if prev.exists() else {}
    for name in names:
        k = KERNELS[name]
        p0 = k.get("p0", SRC / f"cutile_{name}.O0.generic.mlir")
        q3 = k.get("q3", SRC / f"cutile_{name}.O3.generic.mlir")
        P, Q = tp("emit", p0), tp("emit", q3)
        C = tp("emit-contract", CONTRACTS / f"{name}.json", p0)
        row = {}
        for tier, tac in (("K", "decide_cbv"), ("N", "native_decide")):
            if tier not in k.get("tiers", ("K", "N")):
                continue
            f = ROOT / "proofs" / "certs" / f"spec_{name}_O3.lean"
            f.write_text(cert(name, k, P, Q, C, tac) + f"\n#print axioms TIV.Spec8.{name}.result\n")
            t0 = time.time()
            ok, log = pc.run_capped(["lake", "-d", "lean", "lean", str(f)], LIMIT)
            secs = round(time.time() - t0)
            ax = log[log.find("depends on axioms"):][:400] if "depends on axioms" in log else None
            good = ok and ax is not None and "sorry" not in ax
            row[f"tier_{tier}"] = {"ok": good, "seconds": secs, "axioms": ax, "log": None if good else log[-1500:]}
            print(name, tier, good, secs, "s", flush=True)
            if good:
                f.write_text(cert(name, k, P, Q, C, tac))
                row["tier"] = tier
                break
        results[name] = row
    prev.write_text(json.dumps(results, indent=1) + "\n")


if __name__ == "__main__":
    main()
