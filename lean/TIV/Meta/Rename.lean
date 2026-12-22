/-
Runs related up to a renaming of instance ids (contended locks, step d).

With a contended lock a tile block's run makes a data-dependent number of failed spin iterations.
Instance ids come from one global counter (`HS.fresh`), so every later event's id shifts and tokens
gain the failed iterations' ids. This file relates two runs of one effect tree "up to renaming":

* `Ren`: a map `ρ` from run-1 ids to run-2 ids, and the extra ids `F1`, `F2` of each run (the failed
  iterations), which have no counterpart;
* `TokR`: tokens related modulo extras;
* `EvR`, `TrR`: matched events agree in everything but the value, ids map by `ρ`; the traces are an
  order-preserving alignment; before a matched event either run may have extra events, the failed
  iterations of a spin loop (`SpinX`: failed compare-and-swap lanes on the matched event's lock word);
* `SRR`, `RelR`: related states and the lockstep relation, which extends `ρ` as both runs allocate ids,
  and allows run 2 to diverge (its extra iterations may exhaust the loop bound).

Instance ids only ever flow into event ids and dependency lists, so every property of a run that is
stated through ids up to an order-preserving renaming transfers.
-/
import TIV.Meta.DataIndepA

namespace TIV.Meta.Ren

open TIV TIV.Sem TIV.Meta

/-- A renaming of run-1 ids to run-2 ids, and the extra ids of each run. -/
structure Ren where
  ρ : Nat → Nat
  F1 : Nat → Prop
  F2 : Nat → Prop
  /-- the ids allocated so far by each run (the domain of the renaming) -/
  N1 : Nat
  N2 : Nat

/-- Tokens of allocated ids, related modulo extras. -/
def TokR (r : Ren) (d1 d2 : List Nat) : Prop :=
  ((∀ y ∈ d1, y < r.N1) ∧ ∀ x ∈ d2, x < r.N2) ∧
  (∀ y ∈ d1, ¬ r.F1 y → r.ρ y ∈ d2) ∧ (∀ x ∈ d2, ¬ r.F2 x → ∃ y ∈ d1, ¬ r.F1 y ∧ r.ρ y = x)

/-- Matched events: everything but the value agrees, ids up to `ρ`. -/
def EvR (r : Ren) (e1 e2 : Event) : Prop :=
  e1.blk = e2.blk ∧ r.ρ e1.inst = e2.inst ∧ e1.kind = e2.kind ∧ e1.addr = e2.addr ∧ TokR r e1.deps e2.deps ∧
    e1.ord = e2.ord ∧ e1.scope = e2.scope ∧ e1.rmw = e2.rmw ∧ ¬ r.F1 e1.inst ∧ ¬ r.F2 e2.inst

/-- A compare-and-swap's written value with compare value 0: `n` when it read 0, else what it read. -/
def casF (n x : Nat) : Nat := if x = 0 then n else x

def lastVal (l : List Event) : Nat := (l.getLast?.map Event.val).getD 0

/-- The value link of a matched atomic write (the lock protocol): an acquire is a compare-and-swap
against 0 with one new value in both runs, of the value each run's read (the previous event) read;
a release writes one value in both runs. -/
def WL (l1 l2 : List Event) (e1 e2 : Event) : Prop :=
  e1.kind = .write → e1.rmw.isSome = true →
    (∃ p1 p2, l1.getLast? = some p1 ∧ l2.getLast? = some p2 ∧ p1.kind = .read ∧ p2.kind = .read ∧
      p1.inst = e1.inst ∧ p2.inst = e2.inst ∧ p1.rmw = e1.rmw ∧ p2.rmw = e2.rmw ∧ p1.addr = e1.addr ∧ p2.addr = e2.addr ∧
      p1.ord = e1.ord ∧ p2.ord = e2.ord ∧ p1.deps = e1.deps ∧ p2.deps = e2.deps) ∧
    (e1.ord = .acquire → ∃ n, e1.val = casF n (lastVal l1) ∧ e2.val = casF n (lastVal l2)) ∧
    (e1.ord = .release → e1.val = e2.val)

/-- Extra events: failed compare-and-swap lanes (read a nonzero value and wrote it back, one
instance each) with the address, block, ordering, scope and RMW tag of `e`, at extra ids of `F`. -/
def SpinX (F : Nat → Prop) (ex : List Event) (e : Event) : Prop :=
  ∃ ps : List (Event × Event), ex = ps.flatMap (fun p => [p.1, p.2]) ∧ (∀ p ∈ ps,
    F p.1.inst ∧ p.2.inst = p.1.inst ∧ p.1.kind = .read ∧ p.2.kind = .write ∧ p.1.val ≠ 0 ∧ p.2.val = p.1.val ∧
    p.1.addr = e.addr ∧ p.2.addr = e.addr ∧ p.1.blk = e.blk ∧ p.2.blk = e.blk ∧ p.1.ord = e.ord ∧ p.2.ord = e.ord ∧
    p.1.scope = e.scope ∧ p.2.scope = e.scope ∧ p.1.rmw = e.rmw ∧ p.2.rmw = e.rmw) ∧
    ps.Pairwise (fun q q' => q.1.inst ≠ q'.1.inst) ∧ (ps ≠ [] → e.kind = .read ∧ e.ord = .acquire)

theorem spinX_nil (F : Nat → Prop) (e : Event) : SpinX F [] e := ⟨[], rfl, by simp, .nil, fun h => absurd rfl h⟩

theorem spinX_mono {F F' : Nat → Prop} (h : ∀ i, F i → F' i) {ex : List Event} {e : Event} (hx : SpinX F ex e) : SpinX F' ex e := by
  obtain ⟨ps, he, hp, hd, hr⟩ := hx
  exact ⟨ps, he, fun p hm => let q := hp p hm; ⟨h _ q.1, q.2⟩, hd, hr⟩

/-- A matched lock acquire (an acquire-ordered lane-0 compare-and-swap read) did not read 1: the spin
loop it ends exited because its compare-and-swap did not find the lock taken. -/
def AK (e : Event) : Prop := e.kind = .read → e.rmw = some 0 → e.ord = .acquire → e.val ≠ 1

/-- Aligned traces: matched events in order; before a matched event, either run may have extra
events (failed iterations of a spin loop on the matched event's lock word). -/
inductive TrR (r : Ren) : List Event → List Event → Prop
  | nil : TrR r [] []
  | step {l1 l2 ex1 ex2 e1 e2} : TrR r l1 l2 → SpinX r.F1 ex1 e1 → SpinX r.F2 ex2 e2 → EvR r e1 e2 →
      WL (l1 ++ ex1) (l2 ++ ex2) e1 e2 → AK e1 ∧ AK e2 → TrR r (l1 ++ ex1 ++ [e1]) (l2 ++ ex2 ++ [e2])

/-- `r'` extends `r`: the map is unchanged on `r`'s domain, and new extras lie above it. -/
def RenExt (r r' : Ren) : Prop :=
  r.N1 ≤ r'.N1 ∧ r.N2 ≤ r'.N2 ∧ (∀ i < r.N1, r'.ρ i = r.ρ i) ∧
    (∀ i, r.F1 i → r'.F1 i) ∧ (∀ i, r'.F1 i → r.F1 i ∨ r.N1 ≤ i) ∧
    (∀ i, r.F2 i → r'.F2 i) ∧ (∀ i, r'.F2 i → r.F2 i ∨ r.N2 ≤ i)

theorem renExt_refl (r : Ren) : RenExt r r :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ h => h, fun _ h => Or.inl h, fun _ h => h, fun _ h => Or.inl h⟩

theorem renExt_trans {r r' r'' : Ren} (h : RenExt r r') (h' : RenExt r' r'') : RenExt r r'' := by
  obtain ⟨n1, n2, a1, b1, c1, d1, e1⟩ := h
  obtain ⟨m1, m2, a2, b2, c2, d2, e2⟩ := h'
  refine ⟨by omega, by omega, fun i hi => by rw [a2 i (by omega), a1 i hi], fun i hi => b2 i (b1 i hi),
    fun i hi => ?_, fun i hi => d2 i (d1 i hi), fun i hi => ?_⟩
  · rcases c2 i hi with h | h
    · exact c1 i h
    · exact Or.inr (by omega)
  · rcases e2 i hi with h | h
    · exact e1 i h
    · exact Or.inr (by omega)

theorem tokR_ext {r r' : Ren} (h : RenExt r r') {d1 d2 : List Nat} (hd : TokR r d1 d2) : TokR r' d1 d2 := by
  obtain ⟨n1, n2, a, b, c, d, e⟩ := h
  obtain ⟨⟨b1, b2⟩, h1, h2⟩ := hd
  refine ⟨⟨fun y hy => by have := b1 y hy; omega, fun x hx => by have := b2 x hx; omega⟩, fun y hy hf => ?_, fun x hx hf => ?_⟩
  · rw [a y (b1 y hy)]; exact h1 y hy fun h' => hf (b y h')
  · obtain ⟨y, hy, hn, he⟩ := h2 x hx fun h' => hf (d x h')
    refine ⟨y, hy, fun h' => ?_, by rw [a y (b1 y hy)]; exact he⟩
    rcases c y h' with h'' | h''
    · exact hn h''
    · have := b1 y hy; omega

/-! ### Values -/

def isTok : Val → Bool
  | .token _ => true
  | _ => false

/-- Related values: tainted values similar (same shape, element type and poison pattern, for tiles),
untainted ones equal non-tokens; at any taint, two tokens related modulo extras. -/
def VR (r : Ren) (t : Bool) (v1 v2 : Val) : Prop :=
  (if t then Sim v1 v2 else v1 = v2 ∧ isTok v1 = false) ∨ ∃ d1 d2, v1 = .token d1 ∧ v2 = .token d2 ∧ TokR r d1 d2

theorem vr_ext {r r' : Ren} (h : RenExt r r') {t : Bool} {v1 v2 : Val} (hv : VR r t v1 v2) : VR r' t v1 v2 := by
  rcases hv with hv | ⟨d1, d2, rfl, rfl, hd⟩
  · exact Or.inl hv
  · exact Or.inr ⟨d1, d2, rfl, rfl, tokR_ext h hd⟩

theorem vr_true {r : Ren} {t : Bool} {v1 v2 : Val} (h : VR r t v1 v2) : VR r true v1 v2 := by
  rcases h with h | h
  · left; cases t
    · simp only [Bool.false_eq_true, ite_false] at h; simp only [ite_true]; exact Or.inl h.1
    · exact h
  · exact Or.inr h

theorem vr_mono {r : Ren} {t t' : Bool} (h : VR r t v1 v2) (hle : t = true → t' = true) : VR r t' v1 v2 := by
  cases t'
  · cases t
    · exact h
    · exact absurd (hle rfl) (by simp)
  · exact vr_true h

/-! ### States -/

/-- Related states. -/
structure SRR (r : Ren) (s1 s2 : HS) : Prop where
  n1 : r.N1 = s1.next
  n2 : r.N2 = s2.next
  allocs : s1.allocs.toList.map Alloc.shape = s2.allocs.toList.map Alloc.shape
  blk : s1.blk = s2.blk
  /-- the attribute register is empty between accesses (attributes are set and consumed by one access) -/
  attr1 : s1.attr = {}
  attr2 : s2.attr = {}
  cur : r.ρ s1.cur = s2.cur
  curF : ¬ r.F1 s1.cur ∧ ¬ r.F2 s2.cur
  /-- the map is strictly monotone on run-1 non-extra ids, into run-2 non-extra ids -/
  mono : ∀ a b, a < b → b < s1.next → ¬ r.F1 a → ¬ r.F1 b → r.ρ a < r.ρ b
  im : ∀ a < s1.next, ¬ r.F1 a → r.ρ a < s2.next ∧ ¬ r.F2 (r.ρ a)
  fb1 : ∀ i, r.F1 i → i < s1.next
  fb2 : ∀ i, r.F2 i → i < s2.next
  tb1 : ∀ e ∈ s1.trace.toList, e.inst < s1.next ∧ ∀ d ∈ e.deps, d < e.inst
  tb2 : ∀ e ∈ s2.trace.toList, e.inst < s2.next ∧ ∀ d ∈ e.deps, d < e.inst
  tr : TrR r s1.trace.toList s2.trace.toList

/-- Related states in which both runs have allocated their current instance. -/
def SRRc (r : Ren) (s1 s2 : HS) : Prop := SRR r s1 s2 ∧ s1.cur < s1.next ∧ s2.cur < s2.next

theorem evR_ext {r r' : Ren} (h : RenExt r r') {e1 e2 : Event} (he : EvR r e1 e2)
    (b1 : e1.inst < r.N1) (b2 : e2.inst < r.N2) : EvR r' e1 e2 := by
  obtain ⟨hb, hi, hk, ha, hd, ho, hs, hr, hf1, hf2⟩ := he
  refine ⟨hb, by rw [h.2.2.1 _ b1]; exact hi, hk, ha, tokR_ext h hd, ho, hs, hr, fun h' => ?_, fun h' => ?_⟩
  · rcases h.2.2.2.2.1 _ h' with h'' | h''
    · exact hf1 h''
    · omega
  · rcases h.2.2.2.2.2.2 _ h' with h'' | h''
    · exact hf2 h''
    · omega

theorem trR_ext {r r' : Ren} (h : RenExt r r') :
    ∀ {l1 l2 : List Event}, TrR r l1 l2 → (∀ e ∈ l1, e.inst < r.N1) → (∀ e ∈ l2, e.inst < r.N2) → TrR r' l1 l2
  | _, _, .nil, _, _ => .nil
  | _, _, .step ht hx1 hx2 he hw hak, b1, b2 =>
    .step (trR_ext h ht (fun e hm => b1 e (by simp [hm])) (fun e hm => b2 e (by simp [hm])))
      (spinX_mono h.2.2.2.1 hx1) (spinX_mono h.2.2.2.2.2.1 hx2)
      (evR_ext h he (b1 _ (by simp)) (b2 _ (by simp))) hw hak

/-! ### The lockstep relation -/

/-- Run 2 diverged (MD-26) in state `s2'` while run 1 went on to `s1'`: run 2's trace is aligned with
a prefix of run 1's, followed by failed compare-and-swap lanes copying a later matched event of run 1
(an unfinished spin loop). -/
def DivR (r : Ren) (s1' s2' : HS) : Prop :=
  ∃ l1 ex1 e1 rest l2 ex, s1'.trace.toList = l1 ++ ex1 ++ e1 :: rest ∧ SpinX r.F1 ex1 e1 ∧ TrR r l1 l2 ∧
    SpinX r.F2 ex e1 ∧ ex ≠ [] ∧ s2'.trace.toList = l2 ++ ex

theorem divR_extend {r : Ren} {s1 s1' s2 : HS} (h : DivR r s1 s2) (he : ∃ q, s1'.trace.toList = s1.trace.toList ++ q) :
    DivR r s1' s2 := by
  obtain ⟨l1, ex1, e1, rest, l2, ex, h1, h2, h3, h4, h6, h5⟩ := h
  obtain ⟨q, hq⟩ := he
  exact ⟨l1, ex1, e1, rest ++ q, l2, ex, by rw [hq, h1]; simp, h2, h3, h4, h6, h5⟩

variable (o1 o2 : Oracle)

/-- From related states, a successful run 1 is matched by a successful run 2, or run 2 diverges
(with its trace related to a prefix of run 1's). -/
def RelR (r : Ren) (R : Ren → α → β → Prop) (t1 : Eff α) (t2 : Eff β) : Prop :=
  ∀ s1 s2, SRR r s1 s2 → ∀ a1 s1', handle o1 t1 s1 = (.ok a1, s1') →
    (∃ r' s2', handle o2 t2 s2 = (.error .diverge, s2') ∧ RenExt r r' ∧ DivR r' s1' s2') ∨
    ∃ r' a2 s2', handle o2 t2 s2 = (.ok a2, s2') ∧ RenExt r r' ∧ R r' a1 a2 ∧ SRR r' s1' s2'

/-- The same from states that have allocated their current instance. -/
def RelRc (r : Ren) (R : Ren → α → β → Prop) (t1 : Eff α) (t2 : Eff β) : Prop :=
  ∀ s1 s2, SRRc r s1 s2 → ∀ a1 s1', handle o1 t1 s1 = (.ok a1, s1') →
    (∃ r' s2', handle o2 t2 s2 = (.error .diverge, s2') ∧ RenExt r r' ∧ DivR r' s1' s2') ∨
    ∃ r' a2 s2', handle o2 t2 s2 = (.ok a2, s2') ∧ RenExt r r' ∧ R r' a1 a2 ∧ SRRc r' s1' s2'

variable {o1 o2}

theorem handle_next_le (o : Oracle) (t : Eff α) (s : HS) : s.next ≤ (handle o t s).2.next := by
  induction t generalizing s with
  | ret | fail => simp [handle]
  | fresh k ih => simp only [handle]; exact Nat.le_trans (by simp [HS.fresh]) (ih _ _)
  | read a e d k ih =>
    simp only [handle]; split
    · exact Nat.le_refl _
    · exact ih _ (s.pushRead (s.readEv a d) (o.answer s (s.readEv a d)))
  | write a e v d k ih =>
    simp only [handle]; split
    · exact Nat.le_refl _
    · exact ih (s.pushWrite a v d)
  | unspec k ih => simp only [handle]; exact ih _ { s with nunspec := s.nunspec + 1 }
  | order n k ih => simp only [handle]; exact ih _ { s with nreduce := s.nreduce + 1 }
  | setBlk b k ih => simp only [handle]; exact ih { s with blk := b }
  | attr b_a k ih => simp only [handle]; exact ih { s with attr := b_a }
  | tick k ih => simp only [handle]; exact ih _ _

theorem handle_cur_lt (o : Oracle) (t : Eff α) (s : HS) (h : s.cur < s.next) :
    (handle o t s).2.cur < (handle o t s).2.next := by
  induction t generalizing s with
  | ret | fail => simpa [handle] using h
  | fresh k ih => simp only [handle]; exact ih _ _ (by simp [HS.fresh])
  | read a e d k ih =>
    simp only [handle]; split
    · exact h
    · exact ih _ (s.pushRead (s.readEv a d) (o.answer s (s.readEv a d))) h
  | write a e v d k ih =>
    simp only [handle]; split
    · exact h
    · exact ih (s.pushWrite a v d) h
  | unspec k ih => simp only [handle]; exact ih _ { s with nunspec := s.nunspec + 1 } h
  | order n k ih => simp only [handle]; exact ih _ { s with nreduce := s.nreduce + 1 } h
  | setBlk b k ih => simp only [handle]; exact ih { s with blk := b } h
  | attr b_a k ih => simp only [handle]; exact ih { s with attr := b_a } h
  | tick k ih => simp only [handle]; exact ih _ _ h

theorem relR_pure {r : Ren} {R : Ren → α → β → Prop} {a : α} {b : β} (h : R r a b) :
    RelR o1 o2 r R (pure a) (pure b) := by
  intro s1 s2 hs a1 s1' h1
  simp only [pure, handle] at h1; cases h1
  exact Or.inr ⟨r, b, s2, rfl, renExt_refl _, h, hs⟩

theorem relR_bind {r : Ren} {R : Ren → α → β → Prop} {S : Ren → γ → δ → Prop} {t1 : Eff α} {t2 : Eff β}
    {f1 : α → Eff γ} {f2 : β → Eff δ} (h : RelR o1 o2 r R t1 t2)
    (hf : ∀ r' a b, RenExt r r' → R r' a b → RelR o1 o2 r' S (f1 a) (f2 b)) :
    RelR o1 o2 r S (t1 >>= f1) (t2 >>= f2) := by
  intro s1 s2 hs c1 s1' h1
  rw [handle_bind] at h1
  split at h1
  · rename_i a s1m hm
    rcases h s1 s2 hs a s1m hm with ⟨r', s2', hd, hext, hdv⟩ | ⟨r', b, s2m, h2, hext, hab, hs'⟩
    · refine Or.inl ⟨r', s2', by rw [handle_bind, hd], hext, divR_extend hdv ?_⟩
      have := handle_ext o1 (f1 a) s1m; rw [h1] at this; exact this
    · rcases hf r' a b hext hab s1m s2m hs' c1 s1' h1 with ⟨r'', s2', hd, hext', hdv⟩ | ⟨r'', c2, s2', h3, hext', hc, hs''⟩
      · exact Or.inl ⟨r'', s2', by rw [handle_bind, h2]; exact hd, renExt_trans hext hext', hdv⟩
      · exact Or.inr ⟨r'', c2, s2', by rw [handle_bind, h2]; exact h3, renExt_trans hext hext', hc, hs''⟩
  · cases h1

theorem relRc_bind {r : Ren} {R : Ren → α → β → Prop} {S : Ren → γ → δ → Prop} {t1 : Eff α} {t2 : Eff β}
    {f1 : α → Eff γ} {f2 : β → Eff δ} (h : RelRc o1 o2 r R t1 t2)
    (hf : ∀ r' a b, RenExt r r' → R r' a b → RelRc o1 o2 r' S (f1 a) (f2 b)) :
    RelRc o1 o2 r S (t1 >>= f1) (t2 >>= f2) := by
  intro s1 s2 hs c1 s1' h1
  rw [handle_bind] at h1
  split at h1
  · rename_i a s1m hm
    rcases h s1 s2 hs a s1m hm with ⟨r', s2', hd, hext, hdv⟩ | ⟨r', b, s2m, h2, hext, hab, hs'⟩
    · refine Or.inl ⟨r', s2', by rw [handle_bind, hd], hext, divR_extend hdv ?_⟩
      have := handle_ext o1 (f1 a) s1m; rw [h1] at this; exact this
    · rcases hf r' a b hext hab s1m s2m hs' c1 s1' h1 with ⟨r'', s2', hd, hext', hdv⟩ | ⟨r'', c2, s2', h3, hext', hc, hs''⟩
      · exact Or.inl ⟨r'', s2', by rw [handle_bind, h2]; exact hd, renExt_trans hext hext', hdv⟩
      · exact Or.inr ⟨r'', c2, s2', by rw [handle_bind, h2]; exact h3, renExt_trans hext hext', hc, hs''⟩
  · cases h1

/-- A general relation holds from states that have allocated their current instance. -/
theorem relRc_of_relR {r : Ren} {R : Ren → α → β → Prop} {t1 : Eff α} {t2 : Eff β}
    (h : RelR o1 o2 r R t1 t2) : RelRc o1 o2 r R t1 t2 := by
  intro s1 s2 hs a1 s1' h1
  rcases h s1 s2 hs.1 a1 s1' h1 with hd | ⟨r', a2, s2', h2, hext, hr, hs'⟩
  · exact Or.inl hd
  · refine Or.inr ⟨r', a2, s2', h2, hext, hr, hs', ?_, ?_⟩
    · have := handle_cur_lt o1 t1 s1 hs.2.1; rw [h1] at this; exact this
    · have := handle_cur_lt o2 t2 s2 hs.2.2; rw [h2] at this; exact this

theorem relR_lift {r : Ren} {R : Ren → α → β → Prop} {x1 : PM α} {x2 : PM β}
    (h : ∀ a, x1 = .ok a → ∃ b, x2 = .ok b ∧ R r a b) : RelR o1 o2 r R (liftM x1) (liftM x2) := by
  intro s1 s2 hs a1 s1' h1
  rw [handle_lift] at h1
  cases hx : x1 with
  | ok a =>
    rw [hx] at h1; cases h1
    obtain ⟨b, hb, hr⟩ := h _ hx
    exact Or.inr ⟨r, b, s2, by rw [handle_lift, hb], renExt_refl _, hr, hs⟩
  | error e => rw [hx] at h1; cases h1

theorem relR_fail {r : Ren} {R : Ren → α → β → Prop} {e : Fail} {t2 : Eff β} : RelR o1 o2 r R (.fail e) t2 := by
  intro s1 s2 _ a1 s1' h1; simp [handle] at h1

theorem relRc_fail {r : Ren} {R : Ren → α → β → Prop} {e : Fail} {t2 : Eff β} : RelRc o1 o2 r R (.fail e) t2 := by
  intro s1 s2 _ a1 s1' h1; simp [handle] at h1

theorem relR_mono {r : Ren} {R R' : Ren → α → β → Prop} {t1 : Eff α} {t2 : Eff β} (h : RelR o1 o2 r R t1 t2)
    (hR : ∀ r' a b, R r' a b → R' r' a b) : RelR o1 o2 r R' t1 t2 := by
  intro s1 s2 hs a1 s1' h1
  rcases h s1 s2 hs a1 s1' h1 with hd | ⟨r', a2, s2', h2, hext, hr, hs'⟩
  · exact Or.inl hd
  · exact Or.inr ⟨r', a2, s2', h2, hext, hR _ _ _ hr, hs'⟩

theorem relRc_mono {r : Ren} {R R' : Ren → α → β → Prop} {t1 : Eff α} {t2 : Eff β} (h : RelRc o1 o2 r R t1 t2)
    (hR : ∀ r' a b, R r' a b → R' r' a b) : RelRc o1 o2 r R' t1 t2 := by
  intro s1 s2 hs a1 s1' h1
  rcases h s1 s2 hs a1 s1' h1 with hd | ⟨r', a2, s2', h2, hext, hr, hs'⟩
  · exact Or.inl hd
  · exact Or.inr ⟨r', a2, s2', h2, hext, hR _ _ _ hr, hs'⟩

/-! ### Effects -/

/-- The renaming after both runs allocate an id. -/
def Ren.fresh (r : Ren) : Ren :=
  { r with ρ := fun i => if i = r.N1 then r.N2 else r.ρ i, N1 := r.N1 + 1, N2 := r.N2 + 1 }

theorem renExt_fresh (r : Ren) : RenExt r r.fresh :=
  ⟨by simp [Ren.fresh], by simp [Ren.fresh], fun i hi => by simp [Ren.fresh, Nat.ne_of_lt hi],
    fun _ h => h, fun _ h => Or.inl h, fun _ h => h, fun _ h => Or.inl h⟩

theorem srr_fresh {r : Ren} {s1 s2 : HS} (hs : SRR r s1 s2) : SRRc r.fresh s1.fresh s2.fresh := by
  have hn1 := hs.n1; have hn2 := hs.n2
  refine ⟨⟨by simp [Ren.fresh, HS.fresh, hn1], by simp [Ren.fresh, HS.fresh, hn2], hs.allocs, hs.blk, hs.attr1, hs.attr2, by simp [Ren.fresh, HS.fresh, hn1, hn2], ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by simp [HS.fresh], by simp [HS.fresh]⟩
  · have := hs.fb1 _ h; simp [HS.fresh] at this
  · have := hs.fb2 _ h; simp [HS.fresh] at this
  · intro a b hab hb ha' hb'
    simp only [HS.fresh] at hb
    simp only [Ren.fresh]
    have ha1 : a ≠ r.N1 := by omega
    rw [if_neg ha1]
    by_cases hb1 : b = r.N1
    · rw [if_pos hb1, hn2]; exact (hs.im a (by omega) ha').1
    · rw [if_neg hb1]; exact hs.mono a b hab (by omega) ha' hb'
  · intro a ha hf
    simp only [HS.fresh] at ha ⊢
    simp only [Ren.fresh]
    by_cases h1 : a = r.N1
    · rw [if_pos h1, hn2]; exact ⟨by omega, fun h => by have := hs.fb2 _ h; omega⟩
    · rw [if_neg h1]; have := hs.im a (by omega) hf; exact ⟨by omega, this.2⟩
  · intro i hi; have := hs.fb1 i hi; simp [HS.fresh]; omega
  · intro i hi; have := hs.fb2 i hi; simp [HS.fresh]; omega
  · intro e he; have := hs.tb1 e he; simp only [HS.fresh]; exact ⟨by omega, this.2⟩
  · intro e he; have := hs.tb2 e he; simp only [HS.fresh]; exact ⟨by omega, this.2⟩
  · exact trR_ext (renExt_fresh r) hs.tr (fun e he => by rw [hn1]; exact (hs.tb1 e he).1)
      (fun e he => by rw [hn2]; exact (hs.tb2 e he).1)

theorem relR_fresh {r : Ren} {R : Ren → α → β → Prop} {k1 : Nat → Eff α} {k2 : Nat → Eff β}
    (h : RelRc o1 o2 r.fresh R (k1 r.N1) (k2 r.N2)) : RelR o1 o2 r R (.fresh k1) (.fresh k2) := by
  intro s1 s2 hs a1 s1' h1
  simp only [handle] at h1 ⊢
  rw [← hs.n1] at h1; rw [← hs.n2]
  rcases h _ _ (srr_fresh hs) a1 s1' h1 with ⟨r', s2', hd, hext, hdv⟩ | ⟨r', a2, s2', h2, hext, hr, hs'⟩
  · exact Or.inl ⟨r', s2', hd, renExt_trans (renExt_fresh r) hext, hdv⟩
  · exact Or.inr ⟨r', a2, s2', h2, renExt_trans (renExt_fresh r) hext, hr, hs'.1⟩

/-- Filtering related tokens at the current instances keeps them related. -/
theorem tokR_filter {r : Ren} {s1 s2 : HS} (hs : SRRc r s1 s2) {d1 d2 : List Nat} (hd : TokR r d1 d2) :
    TokR r (d1.filter (· < s1.cur)) (d2.filter (· < s2.cur)) := by
  obtain ⟨⟨b1, b2⟩, h1, h2⟩ := hd
  have hc := hs.1.cur
  have hlt := hs.2.1
  have hn1 := hs.1.n1
  refine ⟨⟨fun y hy => b1 y (List.mem_filter.mp hy).1, fun x hx => b2 x (List.mem_filter.mp hx).1⟩,
    fun y hy hf => ?_, fun x hx hf => ?_⟩
  · obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
    simp only [decide_eq_true_eq] at hy2
    refine List.mem_filter.mpr ⟨h1 y hy1 hf, ?_⟩
    simp only [decide_eq_true_eq]; rw [← hc]
    exact hs.1.mono y s1.cur hy2 hlt hf hs.1.curF.1
  · obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    simp only [decide_eq_true_eq] at hx2
    obtain ⟨y, hy, hn, he⟩ := h2 x hx1 hf
    refine ⟨y, List.mem_filter.mpr ⟨hy, ?_⟩, hn, he⟩
    simp only [decide_eq_true_eq]
    apply Classical.byContradiction; intro hge
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge) with hgt | heq
    · have := hs.1.mono s1.cur y hgt (by rw [← hn1]; exact b1 y hy) hs.1.curF.1 hn
      rw [hc, he] at this; omega
    · rw [← heq, hc] at he; omega

theorem srr_push {r : Ren} {s1 s2 : HS} (hs : SRRc r s1 s2) (e1 e2 : Event) (he : EvR r e1 e2)
    (hw : WL s1.trace.toList s2.trace.toList e1 e2) (hak : AK e1 ∧ AK e2)
    (hi1 : e1.inst = s1.cur) (hi2 : e2.inst = s2.cur) (hd1 : ∀ d ∈ e1.deps, d < e1.inst) (hd2 : ∀ d ∈ e2.deps, d < e2.inst)
    (m1 m2 : Std.HashMap Nat Nat) :
    SRRc r { s1 with mem := m1, trace := s1.trace.push e1, attr := {} } { s2 with mem := m2, trace := s2.trace.push e2, attr := {} } := by
  obtain ⟨hs, hc1, hc2⟩ := hs
  refine ⟨⟨hs.n1, hs.n2, hs.allocs, hs.blk, rfl, rfl, hs.cur, hs.curF, hs.mono, hs.im, hs.fb1, hs.fb2,
    ?_, ?_, ?_⟩, hc1, hc2⟩
  · intro e h; simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact hs.tb1 e h
    · subst h; exact ⟨by rw [hi1]; exact hc1, hd1⟩
  · intro e h; simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact hs.tb2 e h
    · subst h; exact ⟨by rw [hi2]; exact hc2, hd2⟩
  · simp only [Array.toList_push]
    have := TrR.step hs.tr (spinX_nil _ e1) (spinX_nil _ e2) he (by simpa using hw) hak
    simpa using this

theorem evR_event {r : Ren} {s1 s2 : HS} (hs : SRRc r s1 s2) (a : MemAttr) (k : Kind) (ad v1 v2 : Nat) {d1 d2 : List Nat}
    (hd : TokR r d1 d2) : EvR r ({ s1 with attr := a }.event k ad v1 d1) ({ s2 with attr := a }.event k ad v2 d2) :=
  ⟨by simp [HS.event, hs.1.blk], by simp [HS.event, hs.1.cur], rfl, rfl, by simpa [HS.event] using tokR_filter hs hd,
    rfl, rfl, rfl, hs.1.curF.1, hs.1.curF.2⟩

theorem srrc_attr {r : Ren} {s1 s2 : HS} (hs : SRRc r s1 s2) (a : MemAttr) :
    { s1 with attr := a } = { s1 with attr := a } ∧ s1 = { s1 with attr := {} } ∧ s2 = { s2 with attr := {} } := by
  refine ⟨rfl, ?_, ?_⟩
  · have := hs.1.attr1; cases s1; simp_all
  · have := hs.1.attr2; cases s2; simp_all

/-- An access tagged `a` (`a = {}`: a weak access) from related states. -/
theorem relRc_readA {r : Ren} {R : Ren → α → β → Prop} (a : MemAttr) (hna : ¬ (a.rmw = some 0 ∧ a.ord = .acquire))
    {addr : Nat} {e : ElemTy} {d1 d2 : List Nat}
    {k1 : Nat → Eff α} {k2 : Nat → Eff β} (hd : TokR r d1 d2) (h : ∀ v1 v2, RelRc o1 o2 r R (k1 v1) (k2 v2)) :
    RelRc o1 o2 r R (.attr a (.read addr e d1 k1)) (.attr a (.read addr e d2 k2)) := by
  intro s1 s2 hs a1 s1' h1
  simp only [handle] at h1 ⊢
  rw [← access_congr hs.1.allocs]
  cases hacc : access s1.allocs addr e false with
  | some err => simp only [hacc] at h1; cases h1
  | none =>
    simp only [hacc] at h1 ⊢
    let t1 : HS := { s1 with attr := a }
    let t2 : HS := { s2 with attr := a }
    have he := evR_event hs a .read addr (o1.answer t1 (t1.readEv addr d1)) (o2.answer t2 (t2.readEv addr d2)) hd
    have hp := srr_push hs _ _ he (fun h => by simp [HS.event] at h)
      ⟨fun _ hr ho => absurd ⟨by simpa [HS.event] using hr, by simpa [HS.event] using ho⟩ hna,
        fun _ hr ho => absurd ⟨by simpa [HS.event] using hr, by simpa [HS.event] using ho⟩ hna⟩
      rfl rfl (event_deps _ _ _ _ _) (event_deps _ _ _ _ _) s1.mem s2.mem
    exact h _ _ (t1.pushRead (t1.readEv addr d1) (o1.answer t1 (t1.readEv addr d1)))
      (t2.pushRead (t2.readEv addr d2) (o2.answer t2 (t2.readEv addr d2))) hp a1 s1' h1

theorem relRc_writeA {r : Ren} {R : Ren → α → β → Prop} (a : MemAttr) {addr : Nat} {e : ElemTy} {v1 v2 : Nat} {d1 d2 : List Nat}
    {k1 : Eff α} {k2 : Eff β} (hd : TokR r d1 d2)
    (hw : ∀ s1 s2 : HS, SRRc r s1 s2 → WL s1.trace.toList s2.trace.toList ({ s1 with attr := a }.event .write addr v1 d1)
      ({ s2 with attr := a }.event .write addr v2 d2))
    (h : RelRc o1 o2 r R k1 k2) :
    RelRc o1 o2 r R (.attr a (.write addr e v1 d1 k1)) (.attr a (.write addr e v2 d2 k2)) := by
  intro s1 s2 hs a1 s1' h1
  simp only [handle] at h1 ⊢
  rw [← access_congr hs.1.allocs]
  cases hacc : access s1.allocs addr e true with
  | some err => simp only [hacc] at h1; cases h1
  | none =>
    simp only [hacc] at h1 ⊢
    let t1 : HS := { s1 with attr := a }
    let t2 : HS := { s2 with attr := a }
    have he := evR_event hs a .write addr v1 v2 hd
    exact h _ _ (srr_push hs _ _ he (hw s1 s2 hs) ⟨fun h => by simp [HS.event] at h, fun h => by simp [HS.event] at h⟩
      rfl rfl (event_deps _ _ _ _ _) (event_deps _ _ _ _ _)
      (s1.mem.insert addr v1) (s2.mem.insert addr v2)) a1 s1' h1

theorem relRc_read {r : Ren} {R : Ren → α → β → Prop} {addr : Nat} {e : ElemTy} {d1 d2 : List Nat}
    {k1 : Nat → Eff α} {k2 : Nat → Eff β} (hd : TokR r d1 d2) (h : ∀ v1 v2, RelRc o1 o2 r R (k1 v1) (k2 v2)) :
    RelRc o1 o2 r R (.read addr e d1 k1) (.read addr e d2 k2) := by
  intro s1 s2 hs a1 s1' h1
  have e1 : handle o1 (.read addr e d1 k1) s1 = handle o1 (.attr {} (.read addr e d1 k1)) s1 := by
    show _ = handle o1 (.read addr e d1 k1) { s1 with attr := {} }; rw [← (srrc_attr hs {}).2.1]
  have e2 : handle o2 (.read addr e d2 k2) s2 = handle o2 (.attr {} (.read addr e d2 k2)) s2 := by
    show _ = handle o2 (.read addr e d2 k2) { s2 with attr := {} }; rw [← (srrc_attr hs {}).2.2]
  rw [e1] at h1; rw [e2]
  exact relRc_readA {} (by simp) hd h s1 s2 hs a1 s1' h1

theorem relRc_write {r : Ren} {R : Ren → α → β → Prop} {addr : Nat} {e : ElemTy} {v1 v2 : Nat} {d1 d2 : List Nat}
    {k1 : Eff α} {k2 : Eff β} (hd : TokR r d1 d2) (h : RelRc o1 o2 r R k1 k2) :
    RelRc o1 o2 r R (.write addr e v1 d1 k1) (.write addr e v2 d2 k2) := by
  intro s1 s2 hs a1 s1' h1
  have e1 : handle o1 (.write addr e v1 d1 k1) s1 = handle o1 (.attr {} (.write addr e v1 d1 k1)) s1 := by
    show _ = handle o1 (.write addr e v1 d1 k1) { s1 with attr := {} }; rw [← (srrc_attr hs {}).2.1]
  have e2 : handle o2 (.write addr e v2 d2 k2) s2 = handle o2 (.attr {} (.write addr e v2 d2 k2)) s2 := by
    show _ = handle o2 (.write addr e v2 d2 k2) { s2 with attr := {} }; rw [← (srrc_attr hs {}).2.2]
  rw [e1] at h1; rw [e2]
  exact relRc_writeA {} hd (fun _ _ _ _ h => by simp [HS.event] at h) h s1 s2 hs a1 s1' h1

theorem relR_unspec {r : Ren} {R : Ren → α → β → Prop} {k1 : Nat → Eff α} {k2 : Nat → Eff β}
    (h : ∀ v1 v2, RelR o1 o2 r R (k1 v1) (k2 v2)) : RelR o1 o2 r R (.unspec k1) (.unspec k2) := by
  intro s1 s2 hs a1 s1' h1
  simp only [handle] at h1 ⊢
  exact h _ _ { s1 with nunspec := s1.nunspec + 1 } { s2 with nunspec := s2.nunspec + 1 }
    ⟨hs.n1, hs.n2, hs.allocs, hs.blk, hs.attr1, hs.attr2, hs.cur, hs.curF, hs.mono, hs.im,
    hs.fb1, hs.fb2, hs.tb1, hs.tb2, hs.tr⟩ a1 s1' h1

theorem relRc_unspec {r : Ren} {R : Ren → α → β → Prop} {k1 : Nat → Eff α} {k2 : Nat → Eff β}
    (h : ∀ v1 v2, RelRc o1 o2 r R (k1 v1) (k2 v2)) : RelRc o1 o2 r R (.unspec k1) (.unspec k2) := by
  intro s1 s2 hs a1 s1' h1
  simp only [handle] at h1 ⊢
  obtain ⟨hs, c1, c2⟩ := hs
  exact h _ _ { s1 with nunspec := s1.nunspec + 1 } { s2 with nunspec := s2.nunspec + 1 }
    ⟨⟨hs.n1, hs.n2, hs.allocs, hs.blk, hs.attr1, hs.attr2, hs.cur, hs.curF, hs.mono, hs.im,
    hs.fb1, hs.fb2, hs.tb1, hs.tb2, hs.tr⟩, c1, c2⟩ a1 s1' h1

theorem relR_order {r : Ren} {R : Ren → α → β → Prop} {n : Nat} {k1 : List Nat → Eff α} {k2 : List Nat → Eff β}
    (h : ∀ l1 l2, l1.Perm (List.range n) → l2.Perm (List.range n) → RelR o1 o2 r R (k1 l1) (k2 l2)) :
    RelR o1 o2 r R (.order n k1) (.order n k2) := by
  intro s1 s2 hs a1 s1' h1
  simp only [handle] at h1 ⊢
  exact h _ _ (orderOf_perm _ _ _) (orderOf_perm _ _ _) { s1 with nreduce := s1.nreduce + 1 } { s2 with nreduce := s2.nreduce + 1 } ⟨hs.n1, hs.n2, hs.allocs, hs.blk, hs.attr1, hs.attr2, hs.cur, hs.curF, hs.mono, hs.im, hs.fb1, hs.fb2, hs.tb1, hs.tb2, hs.tr⟩ a1 s1' h1

theorem relR_setBlk {r : Ren} {R : Ren → α → β → Prop} {b : Nat} {k1 : Eff α} {k2 : Eff β}
    (h : RelR o1 o2 r R k1 k2) : RelR o1 o2 r R (.setBlk b k1) (.setBlk b k2) := by
  intro s1 s2 hs a1 s1' h1
  simp only [handle] at h1 ⊢
  exact h { s1 with blk := b } { s2 with blk := b } ⟨hs.n1, hs.n2, hs.allocs, rfl, hs.attr1, hs.attr2, hs.cur, hs.curF, hs.mono, hs.im,
    hs.fb1, hs.fb2, hs.tb1, hs.tb2, hs.tr⟩ a1 s1' h1

theorem relR_tick {r : Ren} {R : Ren → α → β → Prop} {k1 : Unit → Eff α} {k2 : Unit → Eff β}
    (h : RelR o1 o2 r R (k1 ()) (k2 ())) : RelR o1 o2 r R (.tick k1) (.tick k2) := by
  intro s1 s2 hs a1 s1' h1
  simp only [handle] at h1 ⊢
  exact h _ _ hs a1 s1' h1

theorem relRc_pure {r : Ren} {R : Ren → α → β → Prop} {a : α} {b : β} (h : R r a b) :
    RelRc o1 o2 r R (pure a) (pure b) := relRc_of_relR (relR_pure h)

theorem relRc_lift {r : Ren} {R : Ren → α → β → Prop} {x1 : PM α} {x2 : PM β}
    (h : ∀ a, x1 = .ok a → ∃ b, x2 = .ok b ∧ R r a b) : RelRc o1 o2 r R (liftM x1) (liftM x2) :=
  relRc_of_relR (relR_lift h)

/-! ### Lanes -/

theorem relRc_rd {r : Ren} {addr : Nat} {e : ElemTy} {d1 d2 : List Nat} (hd : TokR r d1 d2) :
    RelRc o1 o2 r (fun _ _ _ => True) (rd addr e d1) (rd addr e d2) :=
  relRc_read hd fun _ _ => relRc_pure trivial

theorem relRc_rdA {r : Ren} {a : MemAttr} (ha : a.rmw = none) {addr : Nat} {e : ElemTy} {d1 d2 : List Nat} (hd : TokR r d1 d2) :
    RelRc o1 o2 r (fun _ _ _ => True) (rdA a addr e d1) (rdA a addr e d2) :=
  relRc_readA a (by simp [ha]) hd fun _ _ => relRc_pure trivial

theorem relRc_wr {r : Ren} {addr : Nat} {e : ElemTy} {x1 x2 : Nat} {d1 d2 : List Nat} (hd : TokR r d1 d2) :
    RelRc o1 o2 r (fun _ _ _ => True) (wr addr e x1 d1) (wr addr e x2 d2) :=
  relRc_write hd (relRc_pure trivial)

/-- A plain (non-atomic) ordered write. -/
theorem relRc_wrA {r : Ren} {a : MemAttr} (ha : a.rmw = none) {addr : Nat} {e : ElemTy} {x1 x2 : Nat} {d1 d2 : List Nat}
    (hd : TokR r d1 d2) : RelRc o1 o2 r (fun _ _ _ => True) (wrA a addr e x1 d1) (wrA a addr e x2 d2) :=
  relRc_writeA a hd (fun _ _ _ _ h => by simp [HS.event, ha] at h) (relRc_pure trivial)

theorem relRc_unspecValue {r : Ren} : RelRc o1 o2 r (fun _ _ _ => True) unspecValue unspecValue :=
  relRc_unspec fun _ _ => relRc_pure trivial

theorem relRc_ub {r : Ren} {R : Ren → α → β → Prop} {m : String} {t2 : Eff β} :
    RelRc o1 o2 r R (liftM (ub m : PM α)) t2 := by
  intro s1 s2 _ a1 s1' h1; rw [handle_lift] at h1; simp [ub] at h1

/-- A lane step: related lanes have one poison pattern. -/
abbrev LP : Ren → Lane → Lane → Prop := fun _ l1 l2 => l1.isPoison = l2.isPoison
abbrev AP : Ren → Array Lane → Array Lane → Prop := fun _ a b => pat a = pat b

theorem loadPtrLanes_relR (p : Tile) (m pad : Option Tile) (pe : ElemTy) {d1 d2 : List Nat} :
    ∀ (is : List Nat) (r : Ren), TokR r d1 d2 → ∀ (acc1 acc2 : Array Lane), pat acc1 = pat acc2 →
      RelRc o1 o2 r AP (loadPtrLanes p m pad pe d1 is acc1) (loadPtrLanes p m pad pe d2 is acc2) := by
  intro is
  induction is with
  | nil => intro r _ acc1 acc2 h; exact relRc_pure h
  | cons i is ih =>
    intro r hd acc1 acc2 h
    simp only [loadPtrLanes]
    have step : ∀ r', RenExt r r' → ∀ l1 l2 : Lane, l1.isPoison = l2.isPoison →
        RelRc o1 o2 r' AP (loadPtrLanes p m pad pe d1 is (acc1.push l1)) (loadPtrLanes p m pad pe d2 is (acc2.push l2)) :=
      fun r' he l1 l2 hl => ih r' (tokR_ext he hd) _ _ (by rw [pat_push, pat_push, h, hl])
    split
    · exact relRc_bind (relRc_rd hd) fun r' _ _ he _ =>
        relRc_bind (relRc_pure (R := LP) rfl) fun r'' l1 l2 he' hl => step r'' (renExt_trans he he') l1 l2 hl
    · split
      · exact relRc_bind (relRc_pure (R := LP) rfl) fun r' l1 l2 he hl => step r' he l1 l2 hl
      · exact relRc_bind relRc_unspecValue fun r' _ _ he _ =>
          relRc_bind (relRc_pure (R := LP) rfl) fun r'' l1 l2 he' hl => step r'' (renExt_trans he he') l1 l2 hl

theorem loadPtrLanesA_relR (a : MemAttr) (ha : a.rmw = none) (p : Tile) (m pad : Option Tile) (pe : ElemTy) {d1 d2 : List Nat} :
    ∀ (is : List Nat) (r : Ren), TokR r d1 d2 → ∀ (acc1 acc2 : Array Lane), pat acc1 = pat acc2 →
      RelRc o1 o2 r AP (loadPtrLanesA a p m pad pe d1 is acc1) (loadPtrLanesA a p m pad pe d2 is acc2) := by
  intro is
  induction is with
  | nil => intro r _ acc1 acc2 h; exact relRc_pure h
  | cons i is ih =>
    intro r hd acc1 acc2 h
    simp only [loadPtrLanesA]
    have step : ∀ r', RenExt r r' → ∀ l1 l2 : Lane, l1.isPoison = l2.isPoison →
        RelRc o1 o2 r' AP (loadPtrLanesA a p m pad pe d1 is (acc1.push l1)) (loadPtrLanesA a p m pad pe d2 is (acc2.push l2)) :=
      fun r' he l1 l2 hl => ih r' (tokR_ext he hd) _ _ (by rw [pat_push, pat_push, h, hl])
    split
    · exact relRc_bind (relRc_rdA ha hd) fun r' _ _ he _ =>
        relRc_bind (relRc_pure (R := LP) rfl) fun r'' l1 l2 he' hl => step r'' (renExt_trans he he') l1 l2 hl
    · split
      · exact relRc_bind (relRc_pure (R := LP) rfl) fun r' l1 l2 he hl => step r' he l1 l2 hl
      · exact relRc_bind relRc_unspecValue fun r' _ _ he _ =>
          relRc_bind (relRc_pure (R := LP) rfl) fun r'' l1 l2 he' hl => step r'' (renExt_trans he he') l1 l2 hl

theorem loadViewLanes_relR (e : ElemTy) (pad : Option Nat) {d1 d2 : List Nat} :
    ∀ (as : List (Option Nat)) (r : Ren), TokR r d1 d2 → ∀ (acc1 acc2 : Array Lane), pat acc1 = pat acc2 →
      RelRc o1 o2 r AP (loadViewLanes e pad d1 as acc1) (loadViewLanes e pad d2 as acc2) := by
  intro as
  induction as with
  | nil => intro r _ acc1 acc2 h; exact relRc_pure h
  | cons x as ih =>
    intro r hd acc1 acc2 h
    simp only [loadViewLanes]
    have step : ∀ r', RenExt r r' → ∀ l1 l2 : Lane, l1.isPoison = l2.isPoison →
        RelRc o1 o2 r' AP (loadViewLanes e pad d1 as (acc1.push l1)) (loadViewLanes e pad d2 as (acc2.push l2)) :=
      fun r' he l1 l2 hl => ih r' (tokR_ext he hd) _ _ (by rw [pat_push, pat_push, h, hl])
    split
    · exact relRc_bind (relRc_rd hd) fun r' _ _ he _ =>
        relRc_bind (relRc_pure (R := LP) rfl) fun r'' l1 l2 he' hl => step r'' (renExt_trans he he') l1 l2 hl
    · split
      · exact relRc_bind (relRc_pure (R := LP) rfl) fun r' l1 l2 he hl => step r' he l1 l2 hl
      · exact relRc_bind relRc_unspecValue fun r' _ _ he _ =>
          relRc_bind (relRc_pure (R := LP) rfl) fun r'' l1 l2 he' hl => step r'' (renExt_trans he he') l1 l2 hl

theorem loadViewLanesA_relR (a : MemAttr) (ha : a.rmw = none) (e : ElemTy) (pad : Option Nat) {d1 d2 : List Nat} :
    ∀ (as : List (Option Nat)) (r : Ren), TokR r d1 d2 → ∀ (acc1 acc2 : Array Lane), pat acc1 = pat acc2 →
      RelRc o1 o2 r AP (loadViewLanesA a e pad d1 as acc1) (loadViewLanesA a e pad d2 as acc2) := by
  intro as
  induction as with
  | nil => intro r _ acc1 acc2 h; exact relRc_pure h
  | cons x as ih =>
    intro r hd acc1 acc2 h
    simp only [loadViewLanesA]
    have step : ∀ r', RenExt r r' → ∀ l1 l2 : Lane, l1.isPoison = l2.isPoison →
        RelRc o1 o2 r' AP (loadViewLanesA a e pad d1 as (acc1.push l1)) (loadViewLanesA a e pad d2 as (acc2.push l2)) :=
      fun r' he l1 l2 hl => ih r' (tokR_ext he hd) _ _ (by rw [pat_push, pat_push, h, hl])
    split
    · exact relRc_bind (relRc_rdA ha hd) fun r' _ _ he _ =>
        relRc_bind (relRc_pure (R := LP) rfl) fun r'' l1 l2 he' hl => step r'' (renExt_trans he he') l1 l2 hl
    · split
      · exact relRc_bind (relRc_pure (R := LP) rfl) fun r' l1 l2 he hl => step r' he l1 l2 hl
      · exact relRc_bind relRc_unspecValue fun r' _ _ he _ =>
          relRc_bind (relRc_pure (R := LP) rfl) fun r'' l1 l2 he' hl => step r'' (renExt_trans he he') l1 l2 hl

abbrev UT : Ren → Unit → Unit → Prop := fun _ _ _ => True

theorem storeLanes_relR (p v1 v2 : Tile) (m : Option Tile) (pe : ElemTy) {d1 d2 : List Nat} (hv : pat v1.lanes = pat v2.lanes) :
    ∀ (is : List Nat) (r : Ren), TokR r d1 d2 →
      RelRc o1 o2 r UT (storeLanes p v1 m pe d1 is) (storeLanes p v2 m pe d2 is) := by
  intro is
  induction is with
  | nil => intro r _; exact relRc_pure trivial
  | cons i is ih =>
    intro r hd
    simp only [storeLanes]
    split
    · refine relRc_bind (R := UT) ?_ fun r' _ _ he _ => ih r' (tokR_ext he hd)
      simp only [storeLane]
      rcases lane_cases (pat_get hv i) with ⟨h1, h2⟩ | ⟨x1, x2, h1, h2⟩
      · rw [h1]; exact relRc_ub
      · rw [h1, h2]; exact relRc_wr hd
    · first
      | exact ih r hd
      | exact relRc_bind (relRc_pure (R := UT) (a := ()) (b := ()) trivial) fun r' _ _ he _ => ih r' (tokR_ext he hd)

theorem storeLanesA_relR (a : MemAttr) (ha : a.rmw = none) (p v1 v2 : Tile) (m : Option Tile) (pe : ElemTy) {d1 d2 : List Nat}
    (hv : pat v1.lanes = pat v2.lanes) :
    ∀ (is : List Nat) (r : Ren), TokR r d1 d2 →
      RelRc o1 o2 r UT (storeLanesA a p v1 m pe d1 is) (storeLanesA a p v2 m pe d2 is) := by
  intro is
  induction is with
  | nil => intro r _; exact relRc_pure trivial
  | cons i is ih =>
    intro r hd
    simp only [storeLanesA]
    split
    · rcases lane_cases (pat_get hv i) with ⟨h1, h2⟩ | ⟨x1, x2, h1, h2⟩
      · rw [h1, h2]; exact relRc_bind (R := UT) relRc_ub fun r' _ _ he _ => ih r' (tokR_ext he hd)
      · rw [h1, h2]; exact relRc_bind (relRc_wrA ha hd) fun r' _ _ he _ => ih r' (tokR_ext he hd)
    · first
      | exact ih r hd
      | exact relRc_bind (relRc_pure (R := UT) (a := ()) (b := ()) trivial) fun r' _ _ he _ => ih r' (tokR_ext he hd)

theorem storeViewLanes_relR (v1 v2 : Tile) (addrs : Array (Option Nat)) (e : ElemTy) {d1 d2 : List Nat}
    (hv : pat v1.lanes = pat v2.lanes) :
    ∀ (is : List Nat) (r : Ren), TokR r d1 d2 →
      RelRc o1 o2 r UT (storeViewLanes v1 addrs e d1 is) (storeViewLanes v2 addrs e d2 is) := by
  intro is
  induction is with
  | nil => intro r _; exact relRc_pure trivial
  | cons i is ih =>
    intro r hd
    simp only [storeViewLanes]
    split
    · rcases lane_cases (pat_get hv i) with ⟨h1, h2⟩ | ⟨x1, x2, h1, h2⟩
      · rw [h1, h2]; exact relRc_bind (R := UT) relRc_ub fun r' _ _ he _ => ih r' (tokR_ext he hd)
      · rw [h1, h2]; exact relRc_bind (relRc_wr hd) fun r' _ _ he _ => ih r' (tokR_ext he hd)
    · first
      | exact ih r hd
      | exact relRc_bind (relRc_pure (R := UT) (a := ()) (b := ()) trivial) fun r' _ _ he _ => ih r' (tokR_ext he hd)

theorem storeViewLanesA_relR (a : MemAttr) (ha : a.rmw = none) (v1 v2 : Tile) (addrs : Array (Option Nat)) (e : ElemTy) {d1 d2 : List Nat}
    (hv : pat v1.lanes = pat v2.lanes) :
    ∀ (is : List Nat) (r : Ren), TokR r d1 d2 →
      RelRc o1 o2 r UT (storeViewLanesA a v1 addrs e d1 is) (storeViewLanesA a v2 addrs e d2 is) := by
  intro is
  induction is with
  | nil => intro r _; exact relRc_pure trivial
  | cons i is ih =>
    intro r hd
    simp only [storeViewLanesA]
    split
    · rcases lane_cases (pat_get hv i) with ⟨h1, h2⟩ | ⟨x1, x2, h1, h2⟩
      · rw [h1, h2]; exact relRc_bind (R := UT) relRc_ub fun r' _ _ he _ => ih r' (tokR_ext he hd)
      · rw [h1, h2]; exact relRc_bind (relRc_wrA ha hd) fun r' _ _ he _ => ih r' (tokR_ext he hd)
    · first
      | exact ih r hd
      | exact relRc_bind (relRc_pure (R := UT) (a := ()) (b := ()) trivial) fun r' _ _ he _ => ih r' (tokR_ext he hd)

/-! ### Atomic lanes -/

theorem lastVal_push (tr : Array Event) (e : Event) : lastVal (tr.push e).toList = e.val := by
  simp [lastVal]

/-- An atomic lane's read then write, related: the written values are `f1`, `f2` of the values read,
linked as `WL` requires. -/
theorem relRc_pair {r : Ren} {R : Ren → α → β → Prop} (a : MemAttr) (hna : ¬ (a.rmw = some 0 ∧ a.ord = .acquire))
    {ad : Nat} {pe : ElemTy} {d1 d2 : List Nat}
    (hd : TokR r d1 d2) (f1 f2 : Nat → Nat)
    (hw : ∀ x1 x2, a.rmw.isSome = true → (a.ord = .acquire → ∃ n, f1 x1 = casF n x1 ∧ f2 x2 = casF n x2) ∧
      (a.ord = .release → f1 x1 = f2 x2))
    {k1 : Nat → Eff α} {k2 : Nat → Eff β} (h : ∀ x1 x2, RelRc o1 o2 r R (k1 x1) (k2 x2)) :
    RelRc o1 o2 r R (.attr a (.read ad pe d1 fun x => .attr a (.write ad pe (f1 x) d1 (k1 x))))
      (.attr a (.read ad pe d2 fun x => .attr a (.write ad pe (f2 x) d2 (k2 x)))) := by
  intro s1 s2 hs a1 s1' h1
  simp only [handle] at h1 ⊢
  rw [← access_congr hs.1.allocs]
  cases hacc : access s1.allocs ad pe false with
  | some err => simp only [hacc] at h1; cases h1
  | none =>
    simp only [hacc] at h1 ⊢
    let t1 : HS := { s1 with attr := a }
    let t2 : HS := { s2 with attr := a }
    let x1 := o1.answer t1 (t1.readEv ad d1)
    let x2 := o2.answer t2 (t2.readEv ad d2)
    have he := evR_event hs a .read ad x1 x2 hd
    have hp := srr_push hs _ _ he (fun h => by simp [HS.event] at h)
      ⟨fun _ hr ho => absurd ⟨by simpa [HS.event] using hr, by simpa [HS.event] using ho⟩ hna,
        fun _ hr ho => absurd ⟨by simpa [HS.event] using hr, by simpa [HS.event] using ho⟩ hna⟩
      rfl rfl (event_deps _ _ _ _ _) (event_deps _ _ _ _ _) s1.mem s2.mem
    -- the write, from the states after the read
    let u1 := t1.pushRead (t1.readEv ad d1) x1
    let u2 := t2.pushRead (t2.readEv ad d2) x2
    have hu : SRRc r u1 u2 := hp
    have hal1 : u1.allocs = s1.allocs := rfl
    have hal2 : u2.allocs = s2.allocs := rfl
    change handle o1 (.attr a (.write ad pe (f1 x1) d1 (k1 x1))) u1 = (.ok a1, s1') at h1
    change (∃ r' s2', handle o2 (.attr a (.write ad pe (f2 x2) d2 (k2 x2))) u2 = (.error .diverge, s2') ∧ RenExt r r' ∧
      DivR r' s1' s2') ∨ ∃ r' a2 s2',
      handle o2 (.attr a (.write ad pe (f2 x2) d2 (k2 x2))) u2 = (.ok a2, s2') ∧ RenExt r r' ∧ R r' a1 a2 ∧ SRRc r' s1' s2'
    simp only [handle] at h1 ⊢
    rw [← access_congr hu.1.allocs]
    cases hacc' : access u1.allocs ad pe true with
    | some err => simp only [hacc'] at h1; cases h1
    | none =>
      simp only [hacc'] at h1 ⊢
      have he' := evR_event hu a .write ad (f1 x1) (f2 x2) hd
      have hwl : WL u1.trace.toList u2.trace.toList ({ u1 with attr := a }.event .write ad (f1 x1) d1)
          ({ u2 with attr := a }.event .write ad (f2 x2) d2) := by
        intro _ hr
        have hr' : a.rmw.isSome = true := by simpa [HS.event] using hr
        have hl1 : lastVal u1.trace.toList = x1 := lastVal_push _ _
        have hl2 : lastVal u2.trace.toList = x2 := lastVal_push _ _
        obtain ⟨ha, hr⟩ := hw x1 x2 hr'
        refine ⟨⟨{ t1.readEv ad d1 with val := x1 }, { t2.readEv ad d2 with val := x2 },
          by simp [u1, HS.pushRead], by simp [u2, HS.pushRead], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          fun hord => ?_, fun hord => ?_⟩
        · obtain ⟨n, h1, h2⟩ := ha (by simpa [HS.event] using hord)
          exact ⟨n, by simp [HS.event, h1, hl1], by simp [HS.event, h2, hl2]⟩
        · simpa [HS.event] using hr (by simpa [HS.event] using hord)
      exact h x1 x2 _ _ (srr_push hu _ _ he' hwl ⟨fun h => by simp [HS.event] at h, fun h => by simp [HS.event] at h⟩
        rfl rfl (event_deps _ _ _ _ _) (event_deps _ _ _ _ _)
        (u1.mem.insert ad (f1 x1)) (u2.mem.insert ad (f2 x2))) a1 s1' h1

/-- The written value of a compare-and-swap lane. -/
def casW (c v : Nat) (x : Nat) : Nat := if (x == c) = true then v else x

theorem casW_casF {v x : Nat} : casW 0 v x = casF v x := by
  unfold casW casF; by_cases h : x = 0 <;> simp [h]

theorem casLanes_relR (a : MemAttr) (hrel : a.ord ≠ .release) (hacq : a.ord ≠ .acquire) (p cmp val : Tile) (m : Option Tile)
    (pe : ElemTy) {d1 d2 : List Nat} :
    ∀ (is : List Nat) (r : Ren), TokR r d1 d2 → ∀ (acc1 acc2 : Array Lane), pat acc1 = pat acc2 →
      RelRc o1 o2 r AP (casLanes a p cmp val m pe d1 is acc1) (casLanes a p cmp val m pe d2 is acc2) := by
  intro is
  induction is with
  | nil => intro r _ acc1 acc2 h; exact relRc_pure h
  | cons i is ih =>
    intro r hd acc1 acc2 h
    simp only [casLanes]
    split
    · show RelRc o1 o2 r AP
        (.attr { a with rmw := some i } (.read p.lanes[i]!.bits pe d1 fun x =>
          .attr { a with rmw := some i } (.write p.lanes[i]!.bits pe (casW cmp.lanes[i]!.bits val.lanes[i]!.bits x) d1
            (casLanes a p cmp val m pe d1 is (acc1.push (.v x))))))
        (.attr { a with rmw := some i } (.read p.lanes[i]!.bits pe d2 fun x =>
          .attr { a with rmw := some i } (.write p.lanes[i]!.bits pe (casW cmp.lanes[i]!.bits val.lanes[i]!.bits x) d2
            (casLanes a p cmp val m pe d2 is (acc2.push (.v x))))))
      exact relRc_pair { a with rmw := some i } (fun h => hacq h.2) hd (casW cmp.lanes[i]!.bits val.lanes[i]!.bits)
        (casW cmp.lanes[i]!.bits val.lanes[i]!.bits) (fun x1 x2 _ => ⟨fun hord => absurd hord hacq, fun hord => absurd hord hrel⟩)
        fun x1 x2 => ih r hd (acc1.push (.v x1)) (acc2.push (.v x2)) (by rw [pat_push, pat_push, h]; rfl)
    · exact ih r hd _ _ (by rw [pat_push, pat_push, h])

/-- The value an `atomic_rmw_tko` lane writes, when its mode is supported. -/
def rmwF (fm : FloatModel) (mode : Nat) (e : ElemTy) (x arg : Nat) : Nat :=
  match rmwValue fm mode e x arg with
  | .ok y => y
  | .error _ => 0

theorem rmwValue_cases (fm : FloatModel) (mode : Nat) (e : ElemTy) (arg : Nat) :
    (∀ x, rmwValue fm mode e x arg = .ok (rmwF fm mode e x arg)) ∨ (∀ x y, rmwValue fm mode e x arg ≠ .ok y) := by
  unfold rmwF
  match mode with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => left; intro x; simp [rmwValue, pure, Except.pure]
  | k + 10 => right; intro x y; simp [rmwValue, unsup]

theorem rmwF_xchg (fm : FloatModel) (e : ElemTy) (x arg : Nat) : rmwF fm 9 e x arg = arg := by
  simp [rmwF, rmwValue, pure, Except.pure]

theorem rmwLanes_relR (fm : FloatModel) (a : MemAttr) (mode : Nat) (hacq : a.ord ≠ .acquire)
    (hrel : a.ord = .release → mode = 9) (p arg : Tile) (m : Option Tile) (pe : ElemTy) {d1 d2 : List Nat} :
    ∀ (is : List Nat) (r : Ren), TokR r d1 d2 → ∀ (acc1 acc2 : Array Lane), pat acc1 = pat acc2 →
      RelRc o1 o2 r AP (rmwLanes fm a mode p arg m pe d1 is acc1) (rmwLanes fm a mode p arg m pe d2 is acc2) := by
  intro is
  induction is with
  | nil => intro r _ acc1 acc2 h; exact relRc_pure h
  | cons i is ih =>
    intro r hd acc1 acc2 h
    simp only [rmwLanes]
    split
    · rcases rmwValue_cases fm mode pe arg.lanes[i]!.bits with hok | hno
      · have e1 : ∀ (d : List Nat) (acc : Array Lane), (fun x => (liftM (rmwValue fm mode pe x arg.lanes[i]!.bits) : M Nat) >>= fun y =>
            wrA { a with rmw := some i } p.lanes[i]!.bits pe y d >>= fun _ => rmwLanes fm a mode p arg m pe d is (acc.push (.v x))) =
            fun x => .attr { a with rmw := some i } (.write p.lanes[i]!.bits pe (rmwF fm mode pe x arg.lanes[i]!.bits) d
              (rmwLanes fm a mode p arg m pe d is (acc.push (.v x)))) := by
          intro d acc; funext x; rw [hok x]; rfl
        show RelRc o1 o2 r AP (.attr { a with rmw := some i } (.read p.lanes[i]!.bits pe d1 fun x =>
            (liftM (rmwValue fm mode pe x arg.lanes[i]!.bits) : M Nat) >>= fun y =>
            wrA { a with rmw := some i } p.lanes[i]!.bits pe y d1 >>= fun _ => rmwLanes fm a mode p arg m pe d1 is (acc1.push (.v x))))
          (.attr { a with rmw := some i } (.read p.lanes[i]!.bits pe d2 fun x =>
            (liftM (rmwValue fm mode pe x arg.lanes[i]!.bits) : M Nat) >>= fun y =>
            wrA { a with rmw := some i } p.lanes[i]!.bits pe y d2 >>= fun _ => rmwLanes fm a mode p arg m pe d2 is (acc2.push (.v x))))
        rw [e1 d1 acc1, e1 d2 acc2]
        refine relRc_pair { a with rmw := some i } (fun h => hacq h.2) hd (fun x => rmwF fm mode pe x arg.lanes[i]!.bits)
          (fun x => rmwF fm mode pe x arg.lanes[i]!.bits) (fun x1 x2 _ => ⟨fun hord => absurd hord hacq, fun hord => ?_⟩)
          fun x1 x2 => ih r hd (acc1.push (.v x1)) (acc2.push (.v x2)) (by rw [pat_push, pat_push, h]; rfl)
        have := hrel hord; subst this
        simp only [rmwF_xchg]
      · -- an unsupported mode fails in run 1
        intro s1 s2 _ a1 s1' h1
        exfalso
        rw [handle_bind] at h1
        revert h1
        cases hr : handle o1 (rdA { a with rmw := some i } p.lanes[i]!.bits pe d1) s1 with
        | mk res st =>
          cases res with
          | error e => simp
          | ok x =>
            simp only
            rw [handle_bind, handle_lift]
            cases hv : rmwValue fm mode pe x arg.lanes[i]!.bits with
            | error e => simp
            | ok y => exact absurd hv (hno x y)
    · exact relRc_bind relRc_unspecValue fun r' u1 u2 he _ =>
        ih r' (tokR_ext he hd) (acc1.push (.v u1)) (acc2.push (.v u2)) (by rw [pat_push, pat_push, h]; rfl)

/-! ### Memory steps -/

theorem loadPtrPre_deps (oty : Ty) (p : Tile) (ms pads ds : List Val) :
    loadPtrPre oty p ms pads ds = (fun t => (t.1, t.2.1, t.2.2.1, tokenDeps ds, t.2.2.2.2)) <$> loadPtrPre oty p ms pads [] := by
  unfold loadPtrPre
  simp only [bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
  repeat' split
  all_goals (try subst_vars)
  all_goals simp_all [tokenDeps, ub, unsup]
  all_goals (subst_vars; simp)
theorem storePre_deps (p : Tile) (ms ds : List Val) :
    storePre p ms ds = (fun t => (t.1, t.2.1, tokenDeps ds)) <$> storePre p ms [] := by
  unfold storePre
  simp only [bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
  repeat' split
  all_goals (try subst_vars)
  all_goals simp_all [tokenDeps, ub, unsup]
  all_goals (subst_vars; simp)
theorem loadViewPre_deps (oty : Ty) (inb : Nat → List Bool) (vs idxs ds : List Val) :
    loadViewPre oty inb vs idxs ds = (fun t => (t.1, t.2.1, tokenDeps ds, t.2.2.2)) <$> loadViewPre oty inb vs idxs [] := by
  unfold loadViewPre
  simp only [bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
  repeat' split
  all_goals (try subst_vars)
  all_goals simp_all [tokenDeps, ub, unsup]
  all_goals (subst_vars; simp)
theorem storeViewPre_deps (inb : Nat → List Bool) (vs idxs ds : List Val) :
    storeViewPre inb vs idxs ds = (fun t => (t.1, t.2.1, tokenDeps ds)) <$> storeViewPre inb vs idxs [] := by
  unfold storeViewPre
  simp only [bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
  repeat' split
  all_goals (try subst_vars)
  all_goals simp_all [tokenDeps, ub, unsup]
  all_goals (subst_vars; simp)
theorem atomicPre_deps (p : Tile) (opnds : List Tile) (ms ds : List Val) :
    atomicPre p opnds ms ds = (fun t => (t.1, t.2.1, tokenDeps ds)) <$> atomicPre p opnds ms [] := by
  unfold atomicPre
  simp only [bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
  repeat' split
  all_goals (try subst_vars)
  all_goals simp_all [tokenDeps, ub, unsup]
  all_goals (subst_vars; simp)

/-- Related value lists, position `i` tainted when `bs.getD i true`. -/
def VRL (r : Ren) (bs : List Bool) (xs ys : List Val) : Prop :=
  xs.length = ys.length ∧ ∀ i (h1 : i < xs.length) (h2 : i < ys.length), VR r (bs.getD i true) xs[i] ys[i]

theorem vrl_ext {r r' : Ren} (h : RenExt r r') {bs : List Bool} {xs ys : List Val} (hv : VRL r bs xs ys) : VRL r' bs xs ys :=
  ⟨hv.1, fun i h1 h2 => vr_ext h (hv.2 i h1 h2)⟩

/-- Related result lists: positions related at their taint; unmarked untainted positions equal. -/
def VRM (r : Ren) (T M : List Bool) (xs ys : List Val) : Prop :=
  VRL r T xs ys ∧ ∀ i (h1 : i < xs.length) (h2 : i < ys.length), M.getD i true = false →
    (T.getD i true = false → xs[i] = ys[i]) ∧ (T.getD i true = true → Sim xs[i] ys[i])

theorem vrm_ext {r r' : Ren} (h : RenExt r r') {T M : List Bool} {xs ys : List Val} (hv : VRM r T M xs ys) : VRM r' T M xs ys :=
  ⟨vrl_ext h hv.1, hv.2⟩

theorem tokR_nil (r : Ren) : TokR r [] [] := ⟨⟨by simp, by simp⟩, by simp, by simp⟩

theorem tokR_cons {r : Ren} {d1 d2 : List Nat} (h : TokR r d1 d2) {i1 i2 : Nat} (hi : r.ρ i1 = i2) (h1 : ¬ r.F1 i1)
    (h2 : ¬ r.F2 i2) (b1 : i1 < r.N1) (b2 : i2 < r.N2) : TokR r (i1 :: d1) (i2 :: d2) := by
  obtain ⟨⟨c1, c2⟩, e1, e2⟩ := h
  refine ⟨⟨fun y hy => ?_, fun x hx => ?_⟩, fun y hy hf => ?_, fun x hx hf => ?_⟩
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact b1
    · exact c1 y hy
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact b2
    · exact c2 x hx
  · rcases List.mem_cons.mp hy with rfl | hy
    · rw [hi]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (e1 y hy hf)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨i1, List.mem_cons_self, h1, hi⟩
    · obtain ⟨y, hy, hn, he⟩ := e2 x hx hf
      exact ⟨y, List.mem_cons_of_mem _ hy, hn, he⟩

/-- The token of a step's fresh instance, after the renaming has been extended past it. -/
theorem tokR_fresh_tok {r r' : Ren} (he : RenExt r.fresh r') {d1 d2 : List Nat} (hd : TokR r d1 d2)
    (hf1 : ∀ i, r.F1 i → i < r.N1) (hf2 : ∀ i, r.F2 i → i < r.N2) : TokR r' (r.N1 :: d1) (r.N2 :: d2) := by
  have hd' : TokR r' d1 d2 := tokR_ext (renExt_trans (renExt_fresh r) he) hd
  obtain ⟨n1, n2, a, b, c, d, e⟩ := he
  refine tokR_cons hd' ?_ ?_ ?_ ?_ ?_
  · rw [a r.N1 (by simp [Ren.fresh])]; simp [Ren.fresh]
  · intro h; rcases c _ h with h | h
    · have := hf1 _ h; omega
    · have : r.N1 + 1 ≤ r.N1 := by simpa [Ren.fresh] using h
      omega
  · intro h; rcases e _ h with h | h
    · have := hf2 _ h; omega
    · have : r.N2 + 1 ≤ r.N2 := by simpa [Ren.fresh] using h
      omega
  · simp [Ren.fresh] at n1; omega
  · simp [Ren.fresh] at n2; omega

/-- The renaming's extras lie below its domain (every related state says so). -/
def RenOK (r : Ren) : Prop := (∀ i, r.F1 i → i < r.N1) ∧ ∀ i, r.F2 i → i < r.N2

theorem renOK_of_srr {r : Ren} {s1 s2 : HS} (hs : SRR r s1 s2) : RenOK r :=
  ⟨fun i h => by rw [hs.n1]; exact hs.fb1 i h, fun i h => by rw [hs.n2]; exact hs.fb2 i h⟩

/-- A relation that also knows the renaming is well formed at its start. -/
def RelRo (r : Ren) (R : Ren → α → β → Prop) (t1 : Eff α) (t2 : Eff β) : Prop :=
  RenOK r → RelR o1 o2 r R t1 t2

theorem relR_of_relRo {r : Ren} {R : Ren → α → β → Prop} {t1 : Eff α} {t2 : Eff β} (h : RelRo (o1 := o1) (o2 := o2) r R t1 t2) :
    RelR o1 o2 r R t1 t2 := fun s1 s2 hs => h (renOK_of_srr hs) s1 s2 hs

theorem lift_ok_bind {x : α} (f : α → M β) : ((liftM (Except.ok x : PM α) : M α) >>= f) = f x := rfl

theorem relR_lift_err {r : Ren} {R : Ren → γ → β → Prop} {x : PM α} {e : Fail} (hx : x = .error e) (f : α → M γ) (t2 : Eff β) :
    RelR o1 o2 r R ((liftM x : M α) >>= f) t2 := by
  intro s1 s2 _ a1 s1' h1; subst hx; rw [handle_bind, handle_lift] at h1; cases h1

theorem map_err {f : α → β} {x : PM α} {e : Fail} (h : x = .error e) : (f <$> x) = .error e := by subst h; rfl
theorem map_ok {f : α → β} {x : PM α} {a : α} (h : x = .ok a) : (f <$> x) = .ok (f a) := by subst h; rfl

/-- Result relation of a load: the tile tainted, the token renamed. -/
abbrev LdR : Ren → List Val → List Val → Prop := fun r a b => VRM r [true, false] [false, true] a b ∧ a.length = 2

theorem vrl_load {r r' : Ren} (ro : RenOK r) (he : RenExt r.fresh r') (shape : List Nat) (e : ElemTy) {l1 l2 : Array Lane}
    (hl : pat l1 = pat l2) {d1 d2 : List Nat} (hd : TokR r d1 d2) :
    LdR r' [.tile { shape, elem := e, lanes := l1 }, .token (r.N1 :: d1)] [.tile { shape, elem := e, lanes := l2 }, .token (r.N2 :: d2)] := by
  refine ⟨⟨⟨rfl, fun i h1 h2 => ?_⟩, fun i h1 h2 hM => ?_⟩, rfl⟩
  · match i, h1 with
    | 0, _ => exact Or.inl (Or.inr ⟨_, _, rfl, rfl, rfl, rfl, hl⟩)
    | 1, _ => exact Or.inr ⟨_, _, rfl, rfl, tokR_fresh_tok he hd ro.1 ro.2⟩
  · match i, h1 with
    | 0, _ => exact ⟨fun h => by simp at h, fun _ => Or.inr ⟨_, _, rfl, rfl, rfl, rfl, hl⟩⟩
    | 1, _ => simp at hM

theorem loadPtrStep_relR {r : Ren} (oty : Ty) (p : Tile) (ms pads : List Val) {ds1 ds2 : List Val}
    (hd : TokR r (tokenDeps ds1) (tokenDeps ds2)) :
    RelR o1 o2 r LdR (loadPtrStep oty p ms pads ds1) (loadPtrStep oty p ms pads ds2) := by
  intro s1 s2 hs; have ro := renOK_of_srr hs
  suffices key : RelR o1 o2 r LdR (loadPtrStep oty p ms pads ds1) (loadPtrStep oty p ms pads ds2) from key s1 s2 hs
  unfold loadPtrStep
  rw [loadPtrPre_deps oty p ms pads ds1, loadPtrPre_deps oty p ms pads ds2]
  cases loadPtrPre oty p ms pads [] with
  | error e => exact relR_lift_err rfl _ _
  | ok t =>
    obtain ⟨m, pad, pe, D0, shape, e⟩ := t
    simp only [Functor.map, Except.map]
    rw [lift_ok_bind, lift_ok_bind]
    refine relR_fresh ?_
    dsimp only
    exact relRc_bind (t1 := loadPtrLanes p m pad pe (tokenDeps ds1) (List.range p.lanes.size) #[])
      (t2 := loadPtrLanes p m pad pe (tokenDeps ds2) (List.range p.lanes.size) #[])
      (loadPtrLanes_relR p m pad pe _ r.fresh (tokR_ext (renExt_fresh r) hd) #[] #[] rfl)
      fun r' l1 l2 he hl => relRc_pure (vrl_load ro he shape e hl hd)

theorem loadPtrStepA_relR {r : Ren} (a : MemAttr) (ha : a.rmw = none) (oty : Ty) (p : Tile) (ms pads : List Val) {ds1 ds2 : List Val}
    (hd : TokR r (tokenDeps ds1) (tokenDeps ds2)) :
    RelR o1 o2 r LdR (loadPtrStepA a oty p ms pads ds1) (loadPtrStepA a oty p ms pads ds2) := by
  intro s1 s2 hs; have ro := renOK_of_srr hs
  suffices key : RelR o1 o2 r LdR (loadPtrStepA a oty p ms pads ds1) (loadPtrStepA a oty p ms pads ds2) from key s1 s2 hs
  unfold loadPtrStepA
  rw [loadPtrPre_deps oty p ms pads ds1, loadPtrPre_deps oty p ms pads ds2]
  cases loadPtrPre oty p ms pads [] with
  | error e => exact relR_lift_err rfl _ _
  | ok t =>
    obtain ⟨m, pad, pe, D0, shape, e⟩ := t
    simp only [Functor.map, Except.map]
    rw [lift_ok_bind, lift_ok_bind]
    refine relR_fresh ?_
    dsimp only
    exact relRc_bind (t1 := loadPtrLanesA a p m pad pe (tokenDeps ds1) (List.range p.lanes.size) #[])
      (t2 := loadPtrLanesA a p m pad pe (tokenDeps ds2) (List.range p.lanes.size) #[])
      (loadPtrLanesA_relR a ha p m pad pe _ r.fresh (tokR_ext (renExt_fresh r) hd) #[] #[] rfl)
      fun r' l1 l2 he hl => relRc_pure (vrl_load ro he shape e hl hd)

theorem loadViewStep_relR {r : Ren} (oty : Ty) (inb : Nat → List Bool) (vs idxs : List Val) {ds1 ds2 : List Val}
    (hd : TokR r (tokenDeps ds1) (tokenDeps ds2)) :
    RelR o1 o2 r LdR (loadViewStep oty inb vs idxs ds1) (loadViewStep oty inb vs idxs ds2) := by
  intro s1 s2 hs; have ro := renOK_of_srr hs
  suffices key : RelR o1 o2 r LdR (loadViewStep oty inb vs idxs ds1) (loadViewStep oty inb vs idxs ds2) from key s1 s2 hs
  unfold loadViewStep
  rw [loadViewPre_deps oty inb vs idxs ds1, loadViewPre_deps oty inb vs idxs ds2]
  cases loadViewPre oty inb vs idxs [] with
  | error e => exact relR_lift_err rfl _ _
  | ok t =>
    obtain ⟨pv, addrs, D0, shape, e⟩ := t
    simp only [Functor.map, Except.map]
    rw [lift_ok_bind, lift_ok_bind]
    refine relR_fresh ?_
    dsimp only
    exact relRc_bind (t1 := loadViewLanes pv.tv.elem (paddingBits pv.padding pv.tv.elem) (tokenDeps ds1) addrs.toList #[])
      (t2 := loadViewLanes pv.tv.elem (paddingBits pv.padding pv.tv.elem) (tokenDeps ds2) addrs.toList #[])
      (loadViewLanes_relR _ _ _ r.fresh (tokR_ext (renExt_fresh r) hd) #[] #[] rfl)
      fun r' l1 l2 he hl => relRc_pure (vrl_load ro he shape e hl hd)

theorem loadViewStepA_relR {r : Ren} (a : MemAttr) (ha : a.rmw = none) (oty : Ty) (inb : Nat → List Bool) (vs idxs : List Val) {ds1 ds2 : List Val}
    (hd : TokR r (tokenDeps ds1) (tokenDeps ds2)) :
    RelR o1 o2 r LdR (loadViewStepA a oty inb vs idxs ds1) (loadViewStepA a oty inb vs idxs ds2) := by
  intro s1 s2 hs; have ro := renOK_of_srr hs
  suffices key : RelR o1 o2 r LdR (loadViewStepA a oty inb vs idxs ds1) (loadViewStepA a oty inb vs idxs ds2) from key s1 s2 hs
  unfold loadViewStepA
  rw [loadViewPre_deps oty inb vs idxs ds1, loadViewPre_deps oty inb vs idxs ds2]
  cases loadViewPre oty inb vs idxs [] with
  | error e => exact relR_lift_err rfl _ _
  | ok t =>
    obtain ⟨pv, addrs, D0, shape, e⟩ := t
    simp only [Functor.map, Except.map]
    rw [lift_ok_bind, lift_ok_bind]
    refine relR_fresh ?_
    dsimp only
    exact relRc_bind (t1 := loadViewLanesA a pv.tv.elem (paddingBits pv.padding pv.tv.elem) (tokenDeps ds1) addrs.toList #[])
      (t2 := loadViewLanesA a pv.tv.elem (paddingBits pv.padding pv.tv.elem) (tokenDeps ds2) addrs.toList #[])
      (loadViewLanesA_relR a ha _ _ _ r.fresh (tokR_ext (renExt_fresh r) hd) #[] #[] rfl)
      fun r' l1 l2 he hl => relRc_pure (vrl_load ro he shape e hl hd)

/-- Result relation of a store: the token renamed. -/
abbrev StR : Ren → List Val → List Val → Prop := fun r a b => VRM r [false] [true] a b ∧ a.length = 1

theorem vrl_store {r r' : Ren} (ro : RenOK r) (he : RenExt r.fresh r') {d1 d2 : List Nat} (hd : TokR r d1 d2) :
    StR r' [.token (r.N1 :: d1)] [.token (r.N2 :: d2)] := by
  refine ⟨⟨⟨rfl, fun i h1 h2 => ?_⟩, fun i h1 h2 hM => ?_⟩, rfl⟩
  · match i, h1 with
    | 0, _ => exact Or.inr ⟨_, _, rfl, rfl, tokR_fresh_tok he hd ro.1 ro.2⟩
  · match i, h1 with
    | 0, _ => simp at hM

theorem storeStep_relR {r : Ren} (p v1 v2 : Tile) (ms : List Val) {ds1 ds2 : List Val} (hv : pat v1.lanes = pat v2.lanes)
    (hd : TokR r (tokenDeps ds1) (tokenDeps ds2)) :
    RelR o1 o2 r StR (storeStep p v1 ms ds1) (storeStep p v2 ms ds2) := by
  intro s1 s2 hs; have ro := renOK_of_srr hs
  suffices key : RelR o1 o2 r StR (storeStep p v1 ms ds1) (storeStep p v2 ms ds2) from key s1 s2 hs
  unfold storeStep
  rw [storePre_deps p ms ds1, storePre_deps p ms ds2]
  cases storePre p ms [] with
  | error e => exact relR_lift_err rfl _ _
  | ok t =>
    obtain ⟨m, pe, D0⟩ := t
    simp only [Functor.map, Except.map]
    rw [lift_ok_bind, lift_ok_bind]
    dsimp only
    rw [← storeValOk_pat p v1 v2 m hv]
    cases hok : storeValOk p v1 m with
    | error e => exact relR_lift_err rfl _ _
    | ok u =>
      rw [lift_ok_bind, lift_ok_bind]
      refine relR_fresh ?_
      exact relRc_bind (t1 := storeLanes p v1 m pe (tokenDeps ds1) (List.range p.lanes.size))
        (t2 := storeLanes p v2 m pe (tokenDeps ds2) (List.range p.lanes.size))
        (storeLanes_relR p v1 v2 m pe hv _ r.fresh (tokR_ext (renExt_fresh r) hd))
        fun r' _ _ he _ => relRc_pure (vrl_store ro he hd)

theorem storeStepA_relR {r : Ren} (a : MemAttr) (ha : a.rmw = none) (p v1 v2 : Tile) (ms : List Val) {ds1 ds2 : List Val}
    (hv : pat v1.lanes = pat v2.lanes) (hd : TokR r (tokenDeps ds1) (tokenDeps ds2)) :
    RelR o1 o2 r StR (storeStepA a p v1 ms ds1) (storeStepA a p v2 ms ds2) := by
  intro s1 s2 hs; have ro := renOK_of_srr hs
  suffices key : RelR o1 o2 r StR (storeStepA a p v1 ms ds1) (storeStepA a p v2 ms ds2) from key s1 s2 hs
  unfold storeStepA
  rw [storePre_deps p ms ds1, storePre_deps p ms ds2]
  cases storePre p ms [] with
  | error e => exact relR_lift_err rfl _ _
  | ok t =>
    obtain ⟨m, pe, D0⟩ := t
    simp only [Functor.map, Except.map]
    rw [lift_ok_bind, lift_ok_bind]
    dsimp only
    rw [← storeValOk_pat p v1 v2 m hv]
    cases hok : storeValOk p v1 m with
    | error e => exact relR_lift_err rfl _ _
    | ok u =>
      rw [lift_ok_bind, lift_ok_bind]
      refine relR_fresh ?_
      exact relRc_bind (t1 := storeLanesA a p v1 m pe (tokenDeps ds1) (List.range p.lanes.size))
        (t2 := storeLanesA a p v2 m pe (tokenDeps ds2) (List.range p.lanes.size))
        (storeLanesA_relR a ha p v1 v2 m pe hv _ r.fresh (tokR_ext (renExt_fresh r) hd))
        fun r' _ _ he _ => relRc_pure (vrl_store ro he hd)

theorem storeViewStep_relR {r : Ren} (inb : Nat → List Bool) (v1 v2 : Tile) (vs idxs : List Val) {ds1 ds2 : List Val}
    (hv : pat v1.lanes = pat v2.lanes) (hd : TokR r (tokenDeps ds1) (tokenDeps ds2)) :
    RelR o1 o2 r StR (storeViewStep inb v1 vs idxs ds1) (storeViewStep inb v2 vs idxs ds2) := by
  intro s1 s2 hs; have ro := renOK_of_srr hs
  suffices key : RelR o1 o2 r StR (storeViewStep inb v1 vs idxs ds1) (storeViewStep inb v2 vs idxs ds2) from key s1 s2 hs
  unfold storeViewStep
  rw [storeViewPre_deps inb vs idxs ds1, storeViewPre_deps inb vs idxs ds2]
  cases storeViewPre inb vs idxs [] with
  | error e => exact relR_lift_err rfl _ _
  | ok t =>
    obtain ⟨pv, addrs, D0⟩ := t
    simp only [Functor.map, Except.map]
    rw [lift_ok_bind, lift_ok_bind]
    dsimp only
    rw [← viewValOk_pat v1 v2 addrs hv]
    cases hok : viewValOk v1 addrs with
    | error e => exact relR_lift_err rfl _ _
    | ok u =>
      rw [lift_ok_bind, lift_ok_bind]
      refine relR_fresh ?_
      exact relRc_bind (t1 := storeViewLanes v1 addrs pv.tv.elem (tokenDeps ds1) (List.range addrs.size))
        (t2 := storeViewLanes v2 addrs pv.tv.elem (tokenDeps ds2) (List.range addrs.size))
        (storeViewLanes_relR v1 v2 addrs _ hv _ r.fresh (tokR_ext (renExt_fresh r) hd))
        fun r' _ _ he _ => relRc_pure (vrl_store ro he hd)

theorem storeViewStepA_relR {r : Ren} (a : MemAttr) (ha : a.rmw = none) (inb : Nat → List Bool) (v1 v2 : Tile) (vs idxs : List Val)
    {ds1 ds2 : List Val} (hv : pat v1.lanes = pat v2.lanes) (hd : TokR r (tokenDeps ds1) (tokenDeps ds2)) :
    RelR o1 o2 r StR (storeViewStepA a inb v1 vs idxs ds1) (storeViewStepA a inb v2 vs idxs ds2) := by
  intro s1 s2 hs; have ro := renOK_of_srr hs
  suffices key : RelR o1 o2 r StR (storeViewStepA a inb v1 vs idxs ds1) (storeViewStepA a inb v2 vs idxs ds2) from key s1 s2 hs
  unfold storeViewStepA
  rw [storeViewPre_deps inb vs idxs ds1, storeViewPre_deps inb vs idxs ds2]
  cases storeViewPre inb vs idxs [] with
  | error e => exact relR_lift_err rfl _ _
  | ok t =>
    obtain ⟨pv, addrs, D0⟩ := t
    simp only [Functor.map, Except.map]
    rw [lift_ok_bind, lift_ok_bind]
    dsimp only
    rw [← viewValOk_pat v1 v2 addrs hv]
    cases hok : viewValOk v1 addrs with
    | error e => exact relR_lift_err rfl _ _
    | ok u =>
      rw [lift_ok_bind, lift_ok_bind]
      refine relR_fresh ?_
      exact relRc_bind (t1 := storeViewLanesA a v1 addrs pv.tv.elem (tokenDeps ds1) (List.range addrs.size))
        (t2 := storeViewLanesA a v2 addrs pv.tv.elem (tokenDeps ds2) (List.range addrs.size))
        (storeViewLanesA_relR a ha v1 v2 addrs _ hv _ r.fresh (tokR_ext (renExt_fresh r) hd))
        fun r' _ _ he _ => relRc_pure (vrl_store ro he hd)

theorem casStep_relR {r : Ren} (a : MemAttr) (hrel : a.ord ≠ .release) (hacq : a.ord ≠ .acquire) (p cmp val : Tile)
    (ms : List Val) {ds1 ds2 : List Val}
    (hd : TokR r (tokenDeps ds1) (tokenDeps ds2)) :
    RelR o1 o2 r LdR (casStep a p cmp val ms ds1) (casStep a p cmp val ms ds2) := by
  intro s1 s2 hs; have ro := renOK_of_srr hs
  suffices key : RelR o1 o2 r LdR (casStep a p cmp val ms ds1) (casStep a p cmp val ms ds2) from key s1 s2 hs
  unfold casStep
  rw [atomicPre_deps p [cmp, val] ms ds1, atomicPre_deps p [cmp, val] ms ds2]
  cases atomicPre p [cmp, val] ms [] with
  | error e => exact relR_lift_err rfl _ _
  | ok t =>
    obtain ⟨m, pe, D0⟩ := t
    simp only [Functor.map, Except.map]
    rw [lift_ok_bind, lift_ok_bind]
    refine relR_fresh ?_
    dsimp only
    exact relRc_bind (t1 := casLanes a p cmp val m pe (tokenDeps ds1) (List.range p.lanes.size) #[])
      (t2 := casLanes a p cmp val m pe (tokenDeps ds2) (List.range p.lanes.size) #[])
      (casLanes_relR a hrel hacq p cmp val m pe _ r.fresh (tokR_ext (renExt_fresh r) hd) #[] #[] rfl)
      fun r' l1 l2 he hl => relRc_pure (vrl_load ro he cmp.shape cmp.elem hl hd)

theorem rmwStep_relR {r : Ren} (fm : FloatModel) (a : MemAttr) (mode : Nat) (hacq : a.ord ≠ .acquire)
    (hrel : a.ord = .release → mode = 9) (p arg : Tile) (ms : List Val) {ds1 ds2 : List Val}
    (hd : TokR r (tokenDeps ds1) (tokenDeps ds2)) :
    RelR o1 o2 r LdR (rmwStep fm a mode p arg ms ds1) (rmwStep fm a mode p arg ms ds2) := by
  intro s1 s2 hs; have ro := renOK_of_srr hs
  suffices key : RelR o1 o2 r LdR (rmwStep fm a mode p arg ms ds1) (rmwStep fm a mode p arg ms ds2) from key s1 s2 hs
  unfold rmwStep
  rw [atomicPre_deps p [arg] ms ds1, atomicPre_deps p [arg] ms ds2]
  cases atomicPre p [arg] ms [] with
  | error e => exact relR_lift_err rfl _ _
  | ok t =>
    obtain ⟨m, pe, D0⟩ := t
    simp only [Functor.map, Except.map]
    rw [lift_ok_bind, lift_ok_bind]
    refine relR_fresh ?_
    dsimp only
    exact relRc_bind (t1 := rmwLanes fm a mode p arg m pe (tokenDeps ds1) (List.range p.lanes.size) #[])
      (t2 := rmwLanes fm a mode p arg m pe (tokenDeps ds2) (List.range p.lanes.size) #[])
      (rmwLanes_relR fm a mode hacq hrel p arg m pe _ r.fresh (tokR_ext (renExt_fresh r) hd) #[] #[] rfl)
      fun r' l1 l2 he hl => relRc_pure (vrl_load ro he arg.shape arg.elem hl hd)

/-! ### The memory step dispatcher -/

theorem splitSegs_foldl_map {α β} (f : α → β) (segs : List Nat) :
    ∀ (pre : List (List α)) (xs : List α),
      (segs.foldl (fun (acc : List (List β) × List β) n => (acc.1 ++ [acc.2.take n], acc.2.drop n)) (pre.map (·.map f), xs.map f)).1 =
        (segs.foldl (fun (acc : List (List α) × List α) n => (acc.1 ++ [acc.2.take n], acc.2.drop n)) (pre, xs)).1.map (·.map f) := by
  induction segs with
  | nil => intro pre xs; simp
  | cons n segs ih =>
    intro pre xs
    simp only [List.foldl_cons]
    have := ih (pre ++ [xs.take n]) (xs.drop n)
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_take, List.map_drop] at this ⊢
    exact this

theorem splitSegs_map {α β} (f : α → β) (segs : List Nat) (xs : List α) :
    splitSegs segs (xs.map f) = (splitSegs segs xs).map (·.map f) := by
  unfold splitSegs
  have := splitSegs_foldl_map f segs [] xs
  simpa using this

theorem getD_mapmap {α β} (f : α → β) (L : List (List α)) (k : Nat) :
    (L.map (·.map f)).getD k [] = (L.getD k []).map f := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[k]? <;> simp

/-- Related environments: values related at their taint; untainted values not carrying renamed
tokens are equal; `K` gives the known constant tiles (a lock's compare and test values). -/
def ER (r : Ren) (T M : Nat → Bool) (K : Nat → Option Tile) (ν1 ν2 : AEnv) : Prop :=
  ∀ x, VR r (T x) (ν1 x) (ν2 x) ∧ (M x = false → (T x = false → ν1 x = ν2 x) ∧ (T x = true → Sim (ν1 x) (ν2 x))) ∧
    (∀ t, K x = some t → ν1 x = .tile t ∧ ν2 x = .tile t)

/-- Known constants of atoms `res .. res+n-1` set from `ks`. -/
def tbindK (K : Nat → Option Tile) (res n : Nat) (ks : List (Option Tile)) : Nat → Option Tile :=
  fun a => if res ≤ a ∧ a < res + n then ks.getD (a - res) none else K a

theorem er_ext {r r' : Ren} (h : RenExt r r') {T M : Nat → Bool} {K : Nat → Option Tile} {ν1 ν2 : AEnv} (hv : ER r T M K ν1 ν2) : ER r' T M K ν1 ν2 :=
  fun x => ⟨vr_ext h (hv x).1, (hv x).2⟩

theorem seg_eq {r : Ren} {T M : Nat → Bool} {K : Nat → Option Tile} {ν1 ν2 : AEnv} (hv : ER r T M K ν1 ν2) (ids : List Nat)
    (h : (ids.all fun x => !T x && !M x) = true) : ids.map ν1.get = ids.map ν2.get := by
  apply List.map_congr_left
  intro x hx
  have := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
  exact ((hv x).2.1 this.2).1 this.1

theorem tokenDeps_long (a b : Val) (l : List Val) : tokenDeps (a :: b :: l) = [] := by
  cases a <;> rfl

theorem seg_tok {r : Ren} {T M : Nat → Bool} {K : Nat → Option Tile} {ν1 ν2 : AEnv} (hv : ER r T M K ν1 ν2) (ids : List Nat)
    (h : (ids.all fun x => !T x) = true) : TokR r (tokenDeps (ids.map ν1.get)) (tokenDeps (ids.map ν2.get)) := by
  match ids with
  | [] => exact tokR_nil r
  | [x] =>
    have hT : T x = false := by simpa using h
    have := (hv x).1
    rw [hT] at this
    simp only [VR, Bool.false_eq_true, ite_false] at this
    simp only [List.map_cons, List.map_nil, AEnv.get]
    rcases this with ⟨he, hn⟩ | ⟨d1, d2, h1, h2, hd⟩
    · rw [← he]
      cases hx : ν1 x with
      | token d => rw [hx] at hn; simp [isTok] at hn
      | _ => exact tokR_nil r
    · rw [h1, h2]; exact hd
  | _ :: _ :: _ => simp only [List.map_cons]; rw [tokenDeps_long, tokenDeps_long]; exact tokR_nil r

theorem vr_pat {r : Ren} {t : Bool} {v1 v2 : Val} (h : VR r t v1 v2) : pat v1.tileD.lanes = pat v2.tileD.lanes := by
  rcases h with h | ⟨d1, d2, rfl, rfl, _⟩
  · cases t
    · simp only [Bool.false_eq_true, ite_false] at h; rw [h.1]
    · simp only [ite_true] at h; exact (sim_ts h).2.2
  · rfl

theorem seg_val {r : Ren} {T M : Nat → Bool} {K : Nat → Option Tile} {ν1 ν2 : AEnv} (hv : ER r T M K ν1 ν2) (ids : List Nat) :
    pat ((ids.map ν1.get)[0]!).tileD.lanes = pat ((ids.map ν2.get)[0]!).tileD.lanes := by
  match ids with
  | [] => rfl
  | x :: _ => simpa [AEnv.get] using vr_pat (hv x).1

theorem zero_lanes {t : Tile} (h : (t.lanes.toList.all fun l => l.bits == 0) = true) : ∀ i : Nat, Lane.bits (t.lanes[i]!) = 0 := by
  intro i
  by_cases hi : i < t.lanes.size
  · rw [getElem!_pos t.lanes i hi]
    have := List.all_eq_true.mp h t.lanes[i] (by simp)
    simpa using this
  · rw [getElem!_neg t.lanes i hi]; rfl

/-- The memory operations the renaming theorem covers, from the taints and token marks of their
operands: every operand segment but the token (and a stored value) equal in both runs; a lock's
compare-and-swap an acquire against a zero tile; a lock's release an exchange. -/
def memOKR (s : Sig) (args : List Nat) (T M : Nat → Bool) (K : Nat → Option Tile) : Bool :=
  let segs := splitSegs (segsOf s.toOp) args
  let eqs (k : Nat) := (segs.getD k []).all fun x => !T x && !M x
  let tok (k : Nat) := (segs.getD k []).all fun x => !T x
  let val (k : Nat) := (segs.getD k []).all fun x => !M x
  let a := memAttrOf s.toOp
  match s.toOp.short with
  | "load_ptr_tko" => eqs 0 && eqs 1 && eqs 2 && tok 3
  | "store_ptr_tko" => eqs 0 && val 1 && eqs 2 && tok 3
  | "load_view_tko" => eqs 0 && eqs 1 && tok 2
  | "store_view_tko" => val 0 && eqs 1 && eqs 2 && tok 3
  | "atomic_cas_tko" => eqs 0 && eqs 1 && eqs 2 && eqs 3 && tok 4 && a.ord != .release && a.ord != .acquire
  | "atomic_rmw_tko" => eqs 0 && eqs 1 && eqs 2 && tok 3 && a.ord != .acquire &&
      (a.ord != .release || (attrNat s.toOp "mode").getD 99 == 9)
  | _ => false

/-- Taints of a memory step's results (a tile tainted, a token not), and their renamed-token marks. -/
def memOutR (s : Sig) : List Bool :=
  if s.toOp.short == "store_ptr_tko" || s.toOp.short == "store_view_tko" then [false] else [true, false]

def memOutM (s : Sig) : List Bool :=
  if s.toOp.short == "store_ptr_tko" || s.toOp.short == "store_view_tko" then [true] else [false, true]

theorem memAttrOf_rmw (op : Op) : (memAttrOf op).rmw = none := rfl

theorem ord_ne {x y : Sem.Ordering} (h : (x != y) = true) : x ≠ y := by
  intro he; subst he; cases x <;> revert h <;> decide

/-- The result relation of a memory step. -/
abbrev MR (s : Sig) : Ren → List Val → List Val → Prop := fun r a b => VRM r (memOutR s) (memOutM s) a b ∧ a.length = (memOutR s).length

set_option maxHeartbeats 4000000 in
theorem memStep_relR {r : Ren} (fm : FloatModel) (s : Sig) (args : List Nat) {T M : Nat → Bool} {K : Nat → Option Tile} {ν1 ν2 : AEnv}
    (hv : ER r T M K ν1 ν2) (hok : memOKR s args T M K = true) :
    RelR o1 o2 r (MR s) (memStep fm s.toOp (args.map ν1.get)) (memStep fm s.toOp (args.map ν2.get)) := by
  have hld : ∀ n, s.toOp.short = n → n ≠ "store_ptr_tko" → n ≠ "store_view_tko" → ∀ r' a b, LdR r' a b → MR s r' a b := by
    intro n hn h1 h2 r' a b h
    have : memOutR s = [true, false] := by unfold memOutR; rw [hn]; simp [h1, h2]
    have hm : memOutM s = [false, true] := by unfold memOutM; rw [hn]; simp [h1, h2]
    show VRM r' (memOutR s) (memOutM s) a b ∧ a.length = (memOutR s).length
    rw [this, hm]; exact h
  have hst : s.toOp.short = "store_ptr_tko" ∨ s.toOp.short = "store_view_tko" → ∀ r' a b, StR r' a b → MR s r' a b := by
    intro hn r' a b h
    have : memOutR s = [false] := by unfold memOutR; rcases hn with hn | hn <;> rw [hn] <;> simp
    have hm : memOutM s = [true] := by unfold memOutM; rcases hn with hn | hn <;> rw [hn] <;> simp
    show VRM r' (memOutR s) (memOutM s) a b ∧ a.length = (memOutR s).length
    rw [this, hm]; exact h
  unfold memStep
  dsimp only
  rw [splitSegs_map, splitSegs_map]
  simp only [getD_mapmap]
  unfold memOKR at hok
  dsimp only at hok
  generalize hsg : splitSegs (segsOf s.toOp) args = sg at hok ⊢
  split
  · rename_i hn
    simp only [hn] at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hok
    rw [seg_eq hv _ h0, seg_eq hv _ h1, seg_eq hv _ h2]
    split
    · exact relR_mono (loadPtrStep_relR _ _ _ _ (seg_tok hv _ h3)) (hld _ hn (by decide) (by decide))
    · exact relR_mono (loadPtrStepA_relR _ (memAttrOf_rmw _) _ _ _ _ (seg_tok hv _ h3)) (hld _ hn (by decide) (by decide))
  · rename_i hn
    simp only [hn] at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hok
    rw [seg_eq hv _ h0, seg_eq hv _ h2]
    split
    · exact relR_mono (storeStep_relR _ _ _ _ (seg_val hv _) (seg_tok hv _ h3)) (hst (Or.inl hn))
    · exact relR_mono (storeStepA_relR _ (memAttrOf_rmw _) _ _ _ _ (seg_val hv _) (seg_tok hv _ h3)) (hst (Or.inl hn))
  · rename_i hn
    simp only [hn] at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨h0, h1⟩, h2⟩ := hok
    rw [seg_eq hv _ h0, seg_eq hv _ h1]
    split
    · exact relR_mono (loadViewStep_relR _ _ _ _ (seg_tok hv _ h2)) (hld _ hn (by decide) (by decide))
    · exact relR_mono (loadViewStepA_relR _ (memAttrOf_rmw _) _ _ _ _ (seg_tok hv _ h2)) (hld _ hn (by decide) (by decide))
  · rename_i hn
    simp only [hn] at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hok
    rw [seg_eq hv _ h1, seg_eq hv _ h2]
    split
    · exact relR_mono (storeViewStep_relR _ _ _ _ _ (seg_val hv _) (seg_tok hv _ h3)) (hst (Or.inr hn))
    · exact relR_mono (storeViewStepA_relR _ (memAttrOf_rmw _) _ _ _ _ _ (seg_val hv _) (seg_tok hv _ h3)) (hst (Or.inr hn))
  · rename_i hn
    simp only [hn] at hok
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, hrel⟩, hacq⟩ := hok
    have hrel' : (memAttrOf s.toOp).ord ≠ .release := ord_ne hrel
    have hacq' : (memAttrOf s.toOp).ord ≠ .acquire := ord_ne hacq
    rw [seg_eq hv _ h0, seg_eq hv _ h1, seg_eq hv _ h2, seg_eq hv _ h3]
    exact relR_mono (casStep_relR _ hrel' hacq' _ _ _ _ (seg_tok hv _ h4)) (hld _ hn (by decide) (by decide))
  · rename_i hn
    simp only [hn] at hok
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, hacq⟩, hrel⟩ := hok
    have hacq' : (memAttrOf s.toOp).ord ≠ .acquire := ord_ne hacq
    rw [seg_eq hv _ h0, seg_eq hv _ h1, seg_eq hv _ h2]
    refine relR_mono (rmwStep_relR _ _ _ hacq' ?_ _ _ _ (seg_tok hv _ h3)) (hld _ hn (by decide) (by decide))
    intro hord
    rcases hrel with h | h
    · exact absurd hord (ord_ne h)
    · simpa using h
  · rename_i hn
    simp only [hn] at hok
    cases hok
  · intro s1 s2 _ a1 s1' h1; rw [handle_lift] at h1; simp [unsup] at h1

/-! ### Environments and pure steps -/

theorem vrm_map {r : Ren} {T M : Nat → Bool} {K : Nat → Option Tile} {ν1 ν2 : AEnv} (h : ER r T M K ν1 ν2) (as : List Nat) :
    VRM r (as.map T) (as.map M) (as.map ν1.get) (as.map ν2.get) := by
  refine ⟨⟨by simp, fun i h1 h2 => ?_⟩, fun i h1 h2 hM => ?_⟩
  · have hi : i < as.length := by simpa using h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
    simpa [AEnv.get] using (h as[i]).1
  · have hi : i < as.length := by simpa using h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi] at hM ⊢
    have := (h as[i]).2.1 (by simpa using hM)
    simpa [AEnv.get] using this

theorem er_bindR {r : Ren} {T M : Nat → Bool} {K : Nat → Option Tile} {ν1 ν2 : AEnv} (h : ER r T M K ν1 ν2) {Tb Mb : List Bool} {vs1 vs2 : List Val}
    (hv : VRM r Tb Mb vs1 vs2) (res n : Nat) (hn : vs1.length = n) :
    ER r (tbind T res n Tb) (tbind M res n Mb) (tbindK K res n (List.replicate n none)) (bindN ν1 res vs1) (bindN ν2 res vs2) := by
  intro a
  have hl : vs2.length = n := by rw [← hv.1.1, hn]
  rw [bindN_apply, bindN_apply, hn, hl]
  simp only [tbind, tbindK]
  by_cases ha : res ≤ a ∧ a < res + n
  · rw [if_pos ha, if_pos ha, if_pos ha, if_pos ha, if_pos ha]
    have i1 : a - res < vs1.length := by omega
    have i2 : a - res < vs2.length := by omega
    have e1 : vs1.getD (a - res) default = vs1[a - res] := by simp [List.getD_eq_getElem?_getD, i1]
    have e2 : vs2.getD (a - res) default = vs2[a - res] := by simp [List.getD_eq_getElem?_getD, i2]
    rw [e1, e2]
    refine ⟨hv.1.2 _ i1 i2, hv.2 _ i1 i2, fun t hz => ?_⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, (by omega : a - res < n)] at hz
  · rw [if_neg ha, if_neg ha, if_neg ha, if_neg ha, if_neg ha]
    exact h a

/-- Pure steps on equal untainted operands: equal results, each untainted (a token among them is a
union of whole operand tokens, so it is related to itself). -/
theorem tokR_self_of {r : Ren} {vals : List Val} (hs : ∀ v ∈ vals, VR r false v v) {T' : List Nat}
    (hT : Val.token T' ∈ vals) : TokR r T' T' := by
  have h := hs _ hT
  simp only [VR, Bool.false_eq_true, ite_false] at h
  rcases h with ⟨_, hn⟩ | ⟨d1, d2, h1, h2, htk⟩
  · simp [isTok] at hn
  · cases h1; cases h2; exact htk

theorem vr_self_of_tokFrom {r : Ren} {vals : List Val} (hs : ∀ v ∈ vals, VR r false v v) {v : Val} (h : Tok.TokFrom vals v) :
    VR r false v v := by
  rcases h with hm | h
  · exact hs v hm
  · cases v with
    | token d =>
      refine Or.inr ⟨d, d, rfl, rfl, ⟨⟨fun y hy => ?_, fun x hx => ?_⟩, fun y hy hf => ?_, fun x hx hf => ?_⟩⟩
      · obtain ⟨T', hT', hyT, _⟩ := h d rfl _ hy
        exact (tokR_self_of hs hT').1.1 y hyT
      · obtain ⟨T', hT', hxT, _⟩ := h d rfl _ hx
        exact (tokR_self_of hs hT').1.2 x hxT
      · obtain ⟨T', hT', hyT, hsub⟩ := h d rfl _ hy
        exact hsub _ ((tokR_self_of hs hT').2.1 y hyT hf)
      · obtain ⟨T', hT', hxT, hsub⟩ := h d rfl _ hx
        obtain ⟨z, hz, hn, he⟩ := (tokR_self_of hs hT').2.2 x hxT hf
        exact ⟨z, hsub z hz, hn, he⟩
    | _ => exact Or.inl ⟨rfl, rfl⟩

/-- The token combinator: related operand lists give related unions. -/
def tokOf : Val → List Nat
  | .token d => d
  | _ => []

def tokU (vals : List Val) : List Nat := vals.flatMap tokOf

theorem tokR_union {r : Ren} : ∀ {vs1 vs2 : List Val}, vs1.length = vs2.length →
    (∀ i (h1 : i < vs1.length) (h2 : i < vs2.length), VR r false vs1[i] vs2[i]) → TokR r (tokU vs1) (tokU vs2)
  | [], [], _, _ => tokR_nil r
  | v1 :: vs1, v2 :: vs2, hl, h => by
    have ih := tokR_union (r := r) (vs1 := vs1) (vs2 := vs2) (by simpa using hl) (fun i h1 h2 => h (i + 1) (by simpa using h1) (by simpa using h2))
    have h0 := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero, VR, Bool.false_eq_true, ite_false] at h0
    have hd : TokR r (tokOf v1) (tokOf v2) := by
      rcases h0 with ⟨rfl, hn⟩ | ⟨d1, d2, rfl, rfl, hd⟩
      · cases v1 with
        | token d => simp [isTok] at hn
        | _ => exact tokR_nil r
      · exact hd
    simp only [tokU, List.flatMap_cons] at ih ⊢
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hd
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := ih
    refine ⟨⟨fun y hy => ?_, fun x hx => ?_⟩, fun y hy hf => ?_, fun x hx hf => ?_⟩
    · rcases List.mem_append.mp hy with hy | hy
      · exact a1 y hy
      · exact b1 y hy
    · rcases List.mem_append.mp hx with hx | hx
      · exact a2 x hx
      · exact b2 x hx
    · rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ (a3 y hy hf)
      · exact List.mem_append_right _ (b3 y hy hf)
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨z, hz, hn, he⟩ := a4 x hx hf; exact ⟨z, List.mem_append_left _ hz, hn, he⟩
      · obtain ⟨z, hz, hn, he⟩ := b4 x hx hf; exact ⟨z, List.mem_append_right _ hz, hn, he⟩
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem tokU_eq (vals : List Val) : tokU vals = vals.flatMap fun v => match v with | .token d => d | _ => [] := by
  unfold tokU; congr

theorem pureStep_join (fm : FloatModel) (op : Op) (h : op.short = "join_tokens") (vals : List Val) :
    pureStep fm op vals = .ok [.token (tokU vals)] := by
  rw [tokU_eq]; unfold pureStep; simp only [h]; rfl

/-- The known constant results of a pure step: a `constant`'s tile. -/
def constK (s : Sig) (n : Nat) : List (Option Tile) :=
  if s.toOp.short == "constant" then
    match constStep s.toOp with
    | .ok [.tile t] => [some t]
    | _ => List.replicate n none
  else List.replicate n none

theorem pureStep_const (fm : FloatModel) (op : Op) (h : op.short = "constant") (vals : List Val) :
    pureStep fm op vals = constStep op := by
  unfold pureStep; simp only [h]

/-! ### Monotonicity, block results, loops and reductions -/

theorem tle_get {b b' : List Bool} (hle : tle b b' = true) (i : Nat) : b.getD i true = true → b'.getD i true = true := by
  intro hb
  simp only [tle, Bool.and_eq_true, decide_eq_true_eq] at hle
  by_cases hi : i < b.length
  · have := List.all_eq_true.mp hle.2 i (List.mem_range.mpr hi)
    simp only [hb, Bool.not_true, Bool.false_or] at this; exact this
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem vrm_mono {r : Ren} {T T' M M' : List Bool} {xs ys : List Val} (h : VRM r T M xs ys) (hT : tle T T' = true)
    (hM : tle M M' = true) : VRM r T' M' xs ys := by
  refine ⟨⟨h.1.1, fun i h1 h2 => vr_mono (h.1.2 i h1 h2) (tle_get hT i)⟩, fun i h1 h2 hm => ?_⟩
  have hm0 : M.getD i true = false := by
    cases hx : M.getD i true
    · rfl
    · rw [tle_get hM i hx] at hm; cases hm
  obtain ⟨e, sm⟩ := h.2 i h1 h2 hm0
  refine ⟨fun ht => ?_, fun _ => ?_⟩
  · have : T.getD i true = false := by
      cases hx : T.getD i true
      · rfl
      · rw [tle_get hT i hx] at ht; cases ht
    exact e this
  · cases hx : T.getD i true
    · rw [e hx]; exact Or.inl rfl
    · exact sm hx

/-- Related block results: one control outcome, values related. -/
def ORR (T M : List Bool) (r : Ren) (r1 r2 : SCtrl × List Val) : Prop := r1.1 = r2.1 ∧ VRM r T M r1.2 r2.2

def ORelR (T M : List Bool) (r : Ren) : Option (List Val) → Option (List Val) → Prop
  | none, none => True
  | some a, some b => VRM r T M a b
  | _, _ => False

theorem relR_ub {r : Ren} {R : Ren → α → β → Prop} {m : String} {t2 : Eff β} :
    RelR o1 o2 r R (liftM (ub m : PM α)) t2 := by
  intro s1 s2 _ a1 s1' h1; rw [handle_lift] at h1; simp [ub] at h1

theorem loopWhile_relR (b1 b2 : List Val → M (SCtrl × List Val)) (T M : List Bool) (r0 : Ren)
    (hb : ∀ r, RenExt r0 r → ∀ cs1 cs2, VRM r T M cs1 cs2 → RelR o1 o2 r (ORR T M) (b1 cs1) (b2 cs2)) :
    ∀ n r, RenExt r0 r → ∀ cs1 cs2, VRM r T M cs1 cs2 → RelR o1 o2 r (ORelR T M) (loopWhile b1 n cs1) (loopWhile b2 n cs2) := by
  intro n
  induction n with
  | zero => intro r _ cs1 cs2 _ s1 s2 _ a1 s1' h1; simp [loopWhile, handle] at h1
  | succ n ih =>
    intro r h0 cs1 cs2 h
    simp only [loopWhile]
    refine relR_tick (relR_bind (hb r h0 cs1 cs2 h) fun r' p1 p2 he hp => ?_)
    obtain ⟨c1, vs1⟩ := p1
    obtain ⟨c2, vs2⟩ := p2
    obtain ⟨hc, hv⟩ := hp
    simp only at hc hv
    subst hc
    cases c1 with
    | cont => exact ih r' (renExt_trans h0 he) _ _ hv
    | brk => exact relR_pure hv
    | ret => exact relR_pure trivial
    | _ => exact relR_ub

theorem loopIter_relR (b1 b2 : Int → List Val → M (SCtrl × List Val)) (T M : List Bool) (stp hi maxv : Int) (r0 : Ren)
    (hb : ∀ r, RenExt r0 r → ∀ iv cs1 cs2, VRM r T M cs1 cs2 → RelR o1 o2 r (ORR T M) (b1 iv cs1) (b2 iv cs2)) :
    ∀ n r, RenExt r0 r → ∀ iv cs1 cs2, VRM r T M cs1 cs2 →
      RelR o1 o2 r (fun r' a b => VRM r' T M a b) (loopIter b1 stp hi maxv n iv cs1) (loopIter b2 stp hi maxv n iv cs2) := by
  intro n
  induction n with
  | zero => intro r _ iv cs1 cs2 h; exact relR_pure h
  | succ n ih =>
    intro r h0 iv cs1 cs2 h
    simp only [loopIter]
    split
    · exact relR_pure h
    · refine relR_tick (relR_bind (hb r h0 iv cs1 cs2 h) fun r' p1 p2 he1 hp => ?_)
      obtain ⟨c1, vs1⟩ := p1
      obtain ⟨c2, vs2⟩ := p2
      obtain ⟨hc, hv⟩ := hp
      simp only at hc hv
      subst hc
      cases c1 with
      | cont =>
        simp only
        split
        · exact relR_bind (R := fun _ _ _ => True) relR_ub fun r'' _ _ he _ =>
            ih r'' (renExt_trans (renExt_trans h0 he1) he) _ _ _ (vrm_ext he hv)
        · first
          | exact ih r' (renExt_trans h0 he1) _ _ _ hv
          | exact relR_bind (relR_pure (R := fun _ _ _ => True) (a := ()) (b := ()) trivial) fun r'' _ _ he _ =>
              ih r'' (renExt_trans (renExt_trans h0 he1) he) _ _ _ (vrm_ext he hv)
      | _ => exact relR_ub

theorem vrm_of_sim {r : Ren} {T M : List Bool} (hT : ∀ i, T.getD i true = true) {xs ys : List Val} (hl : xs.length = ys.length)
    (h : ∀ i (h1 : i < xs.length) (h2 : i < ys.length), Sim xs[i] ys[i]) : VRM r T M xs ys := by
  refine ⟨⟨hl, fun i h1 h2 => ?_⟩, fun i h1 h2 _ => ⟨fun ht => (by rw [hT i] at ht; cases ht), fun _ => h i h1 h2⟩⟩
  rw [hT i]; exact Or.inl (h i h1 h2)

theorem relR_order_bind {r : Ren} {R : Ren → α → β → Prop} {n : Nat} {f1 : List Nat → Eff α} {f2 : List Nat → Eff β}
    (h : ∀ l1 l2, l1.Perm (List.range n) → l2.Perm (List.range n) → RelR o1 o2 r R (f1 l1) (f2 l2)) :
    RelR o1 o2 r R ((Eff.order n Eff.ret : Eff (List Nat)) >>= f1) ((Eff.order n Eff.ret : Eff (List Nat)) >>= f2) :=
  relR_order (k1 := fun l => f1 l) (k2 := fun l => f2 l) h

theorem reduceRun_relR {r : Ren} (fm : FloatModel) (op : Op) (n : String) (hid : (reduceIds op).isEmpty = false)
    (v1 v2 : Val) (hv : Sim v1 v2) (comb1 comb2 : List Val → M (SCtrl × List Val))
    (hc1 : ∀ acc x, comb1 [acc, x] = .ret (.yld, [redStep fm n acc [x]]))
    (hc2 : ∀ acc x, comb2 [acc, x] = .ret (.yld, [redStep fm n acc [x]])) :
    RelR o1 o2 r (fun r' a b => VRM r' [true] [false] a b) (reduceRun op [v1] comb1) (reduceRun op [v2] comb2) := by
  have tv := sim_ts hv
  obtain ⟨id, ids', hids⟩ : ∃ id ids', reduceIds op = id :: ids' := by
    cases h : reduceIds op with
    | nil => rw [h] at hid; cases hid
    | cons a b => exact ⟨a, b, rfl⟩
  unfold reduceRun
  simp only [List.map_cons, List.map_nil, hids, List.zip_cons_cons, List.zip_nil_left, List.getElem!_cons_zero]
  rw [← tv.1, ← tv.2.1]
  refine relR_order_bind fun l1 l2 p1 p2 => ?_
  have hlen : ∀ (f : Nat → Val) (l : List Nat), ∀ e ∈ l.map (fun k => [f k]), e.length = 1 := by
    intro f l e he; simp at he; obtain ⟨_, _, rfl⟩ := he; rfl
  rw [mapE_ret _ (fun p _ => combFold_red comb1 fm n hc1 _ _ (hlen _ _)),
    mapE_ret _ (fun p _ => combFold_red comb2 fm n hc2 _ _ (hlen _ _))]
  refine relR_pure (vrm_of_sim (T := [true]) (M := [false]) (fun i => by cases i <;> rfl) rfl fun i h1 h2 => ?_)
  match i, h1 with
  | 0, _ =>
    simp only [List.getElem_map, List.getElem_range, reduceOut, List.getElem!_cons_zero]
    refine sim_tile ⟨rfl, by simp [tv.2.1], ?_⟩
    simp only [pat, List.toList_toArray, List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp, fold_lane, List.any_map]
    rw [p1.trans p2.symm |>.any_eq]
    refine List.any_congr rfl ?_
    intro k
    simp only [Function.comp_apply, List.getElem!_cons_zero, tileD_tile]
    rw [getElem!_pos _ 0 (by simp), getElem!_pos _ 0 (by simp)]
    exact pat_get tv.2.2 _

end TIV.Meta.Ren
