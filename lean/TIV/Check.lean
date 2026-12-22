/-
The TIV checker (spec §5.3).

`check P Q` elaborates both kernels and compares the trees symbolically:
* every pure value is a `Term` over shared atoms (entry parameters, memory results, loop variables),
  so pure rewrites that preserve values (CSE, LICM, reordering of pure code) are invisible;
* memory operations, loops and block exits must line up one for one with equal operand terms;
* an `if` condition `P` branches on splits the path for both sides, so `if`s that test the same
  condition (if-merging) are compared path by path;
* a pure operation of `Q` must be one `P` also evaluates on the same path (so it cannot fail when
  `P` does not).
Soundness (`Meta.check_sound`): `check P Q = true` implies that whenever `P` completes, `Q` behaves
identically, for every launch, oracle and float model.
-/
import TIV.Sem.Exec

namespace TIV.Check

/-- `a || b ()`, lazy in `b`. `decide_cbv` evaluates both operands of `||` (and of `cond`) but only
the taken branch of `if`, so the checker's costly alternatives use this (`orL_eq`). -/
def orL (a : Bool) (b : Unit → Bool) : Bool := if a then true else b ()

@[simp] theorem orL_eq (a : Bool) (b : Unit → Bool) : orL a b = (a || b ()) := by cases a <;> rfl

open TIV TIV.Sem

inductive Term where
  | atom (i : Nat)
  | dflt
  /-- block id (`false`) or grid size (`true`) result `j` -/
  | bid (g : Bool) (j : Nat)
  /-- result `k` of pure operation `s` with `n` results applied to `args` -/
  | app (s : Sig) (args : List Term) (n k : Nat)
  deriving Repr, Inhabited

mutual
  def Term.decEq : (a b : Term) → Decidable (a = b)
    | .atom i, .atom j =>
      if h : i = j then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
    | .dflt, .dflt => isTrue rfl
    | .bid g j, .bid g' j' =>
      if h : g = g' then if h2 : j = j' then isTrue (by subst h h2; rfl)
        else isFalse (fun e => by cases e; exact h2 rfl)
      else isFalse (fun e => by cases e; exact h rfl)
    | .app s as n k, .app s' as' n' k' =>
      if h1 : s = s' then
        if h3 : n = n' then
          if h4 : k = k' then
            match Term.decEqList as as' with
            | isTrue h2 => isTrue (by subst h1 h2 h3 h4; rfl)
            | isFalse h2 => isFalse (fun e => by cases e; exact h2 rfl)
          else isFalse (fun e => by cases e; exact h4 rfl)
        else isFalse (fun e => by cases e; exact h3 rfl)
      else isFalse (fun e => by cases e; exact h1 rfl)
    | .atom _, .dflt | .atom _, .bid .. | .atom _, .app .. => isFalse (fun e => by cases e)
    | .dflt, .atom _ | .dflt, .bid .. | .dflt, .app .. => isFalse (fun e => by cases e)
    | .bid .., .atom _ | .bid .., .dflt | .bid .., .app .. => isFalse (fun e => by cases e)
    | .app .., .atom _ | .app .., .dflt | .app .., .bid .. => isFalse (fun e => by cases e)
  def Term.decEqList : (a b : List Term) → Decidable (a = b)
    | [], [] => isTrue rfl
    | a :: as, b :: bs =>
      match Term.decEq a b with
      | isTrue h1 =>
        match Term.decEqList as bs with
        | isTrue h2 => isTrue (by subst h1 h2; rfl)
        | isFalse h2 => isFalse (fun e => by cases e; exact h2 rfl)
      | isFalse h1 => isFalse (fun e => by cases e; exact h1 rfl)
    | [], _ :: _ => isFalse (fun e => by cases e)
    | _ :: _, [] => isFalse (fun e => by cases e)
end

instance : DecidableEq Term := Term.decEq

-- Atoms of a term are below `b`.
mutual
  def Term.lt (b : Nat) : Term → Bool
    | .atom i => decide (i < b)
    | .dflt => true
    | .bid .. => true
    | .app _ args _ _ => Term.ltList b args
  def Term.ltList (b : Nat) : List Term → Bool
    | [] => true
    | t :: ts => Term.lt b t && Term.ltList b ts
end

-- Meaning of a term: shared atoms are valued by μ.
mutual
  def Term.eval (fm : FloatModel) (cx : Ctx) (μ : Nat → Val) : Term → PM Val
    | .atom i => pure (μ i)
    | .dflt => pure default
    | .bid g j => pure ((bidVals cx g).getD j default)
    | .app s args n k => do
      let vs ← Term.evalList fm cx μ args
      let rs ← pureStep fm s.toOp vs
      if rs.length = n then pure (rs.getD k default) else .error (.ub "result count")
  def Term.evalList (fm : FloatModel) (cx : Ctx) (μ : Nat → Val) : List Term → PM (List Val)
    | [] => pure []
    | t :: ts => do
      let v ← Term.eval fm cx μ t
      let vs ← Term.evalList fm cx μ ts
      pure (v :: vs)
end

/-- A `constant` with no operands whose value elaborates: defined for every launch and float
model (`constStep` depends on the operation alone). -/
def constOk (s : Sig) (args : List Term) (n : Nat) : Bool :=
  args.isEmpty && s.toOp.short == "constant" &&
    (match constStep s.toOp with | .ok rs => rs.length == n | .error _ => false)

/-- Operations whose semantics does not mention the float model (each `pureStep` arm is
model-free, `Meta.pureStep_indep`). Integer arithmetic with overflow flags is excluded because its
strict variant reads `strictUB`. -/
def indepNames : List String :=
  ["constant", "iota", "broadcast", "reshape", "permute", "select", "mini", "maxi", "cmpi", "exti",
   "offset", "make_token", "join_tokens", "assume", "make_tensor_view", "make_partition_view",
   "get_tensor_shape", "get_index_space_shape", "divi", "remi"]

-- Closed terms: no atoms, no block ids, only model-free operations.
mutual
  def Term.closed : Term → Bool
    | .atom _ => false
    | .dflt => true
    | .bid .. => false
    | .app s args _ _ => indepNames.contains s.toOp.short && Term.closedList args
  def Term.closedList : List Term → Bool
    | [] => true
    | t :: ts => Term.closed t && Term.closedList ts
end

/-- Operations whose `pureStep` arm cannot fail, for any float model (`Meta.pureStep_infallible`):
`Q` may evaluate them where `P` does not (operations hoisted out of loops by LICM). -/
def infNames : List String :=
  ["broadcast", "reshape", "permute", "iota", "select", "mini", "maxi", "cmpi", "exti",
   "offset", "make_token", "join_tokens"]

/-- Integer arithmetic without an overflow flag never fails, even under `strictUB`
(`Meta.arith_infallible`). -/
def arithNames : List String := ["addi", "subi", "muli", "andi", "ori", "xori"]

/-- `make_partition_view` whose result type is a plain partition view (no steps, not sparse, and not a
multicast f16/bf16 view with an odd tile extent in its packing dimension, whose construction fails). -/
def mpvStatic (op : Op) : Bool :=
  match op.outs[0]! with
  | .partitionView p => !p.steps.isSome && !p.sparse.isSome && !mcTileOdd p
  | _ => false

/-- A plain partition view of a `make_tensor_view` term cannot fail, since its operand is then a
tensor view (`Meta.viewOk_step`): `Q` may evaluate it where `P` does not (LICM hoists it out of a loop
that may not run). -/
def viewOk (s : Sig) (ts : List Term) (n : Nat) : Bool :=
  s.toOp.short == "make_partition_view" && n == 1 && mpvStatic s.toOp &&
    match ts with
    | [.app s' _ 1 0] => s'.toOp.short == "make_tensor_view"
    | _ => false

/-- Also float arithmetic: NVIDIA defines no undefined behavior for it (division by zero gives an infinity
or NaN), and its `pureStep` arm always completes, for every float model (`Meta.float_infallible`); LICM
hoists such operations out of loops. -/
def infallible (s : Sig) (n : Nat) : Bool :=
  n == 1 && (infNames.contains s.toOp.short ||
    (arithNames.contains s.toOp.short && (enumV s.toOp "overflow").getD "none" == "none") ||
    floatOpNames.contains s.toOp.short)

/-- A closed term that evaluates: defined for every launch, float model and block, so `Q` may
evaluate it anywhere (hoisted constants and shape operations). -/
def closedOk (t : Term) : Bool :=
  t.closed && (match t.eval execModel ⟨0, 1⟩ (fun _ => default) with | .ok _ => true | .error _ => false)

/-- Branch of an `if` whose condition is a closed constant, if known statically. -/
def constCond : Term → Option Bool
  | .app s [] n k =>
    if s.toOp.short == "constant" then
      match constStep s.toOp with
      | .ok rs =>
        if rs.length = n then
          match condBit (rs.getD k default).tileD with
          | .ok b => some (b % 2 == 1)
          | .error _ => none
        else none
      | .error _ => none
    else none
  | _ => none

/-! ### Term facts (typing): shape, element type, lane count, no poison, bits within width -/

/-- The fact a concrete value satisfies, if any. -/
def laneFits (e : ElemTy) : Lane → Bool
  | .v x => match e with | .int w => decide (x < 2 ^ w) | _ => true
  | .poison => false

def fitsB (v : Val) : Option (List Nat × ElemTy) :=
  match v with
  | .tile t => if decide (t.lanes.size = numel t.shape) && t.lanes.all (laneFits t.elem) then some (t.shape, t.elem) else none
  | _ => none

def isIntE : ElemTy → Bool
  | .int _ => true
  | _ => false

def fact1 : List (Option (List Nat × ElemTy)) → Option (List Nat × ElemTy)
  | [some a] => some a
  | _ => none

def fact2 : List (Option (List Nat × ElemTy)) → Option ((List Nat × ElemTy) × (List Nat × ElemTy))
  | [some a, some b] => some (a, b)
  | _ => none

/-- `select`: the condition must have a fact; the result is the operands' common fact. -/
def factSel : List (Option (List Nat × ElemTy)) → Option ((List Nat × ElemTy) × (List Nat × ElemTy))
  | [some _, some a, some b] => some (a, b)
  | _ => none

/-- Facts of an operation's result from its operands' facts (`Meta.opFact_sound`). -/
def opFact (s : Sig) (fs : List (Option (List Nat × ElemTy))) (n k : Nat) : Option (List Nat × ElemTy) :=
  if n = 1 ∧ k = 0 then
    let o := (s.outs.getD 0 (.other "?")).tileD
    if s.toOp.short = "cmpi" then
      match fact2 fs with
      | some (fa, fb) => if fa = fb ∧ o = (fa.1, .int 1) then some o else none
      | none => none
    else if s.toOp.short = "exti" then
      match fact1 fs with
      | some fa => if isIntE fa.2 = true ∧ o.1 = fa.1 ∧ isIntE o.2 = true then some o else none
      | none => none
    else if s.toOp.short = "trunci" ∧ (enumV s.toOp "overflow").getD "none" = "none" then
      match fact1 fs with
      | some fa => if isIntE fa.2 = true ∧ numel o.1 = numel fa.1 ∧ isIntE o.2 = true then some o else none
      | none => none
    else if s.toOp.short = "reshape" then
      match fact1 fs with
      | some fa => if numel o.1 = numel fa.1 ∧ o.2 = fa.2 then some o else none
      | none => none
    else if s.toOp.short = "broadcast" then
      match fact1 fs with
      | some fa => if o.2 = fa.2 then some o else none
      | none => none
    else if s.toOp.short = "mini" ∨ s.toOp.short = "maxi" then
      match fact2 fs with
      | some (fa, fb) => if fa = fb ∧ isIntE fa.2 = true then some fa else none
      | none => none
    else if s.toOp.short = "select" then
      match factSel fs with
      | some (fx, fy) => if fx = fy then some fx else none
      | none => none
    else if ["addi", "subi", "muli", "andi", "ori", "xori"].contains s.toOp.short = true ∧
        (enumV s.toOp "overflow").getD "none" = "none" then
      match fact2 fs with
      | some (fa, fb) => if fa = fb ∧ isIntE fa.2 = true then some fa else none
      | none => none
    else none
  else none

-- Application subterms of a term (itself included).
mutual
  def subApps : Term → List Term
    | .app s args n k => .app s args n k :: subAppsL args
    | _ => []
  def subAppsL : List Term → List Term
    | [] => []
    | t :: ts => subApps t ++ subAppsL ts
end

-- Static facts of terms. Atoms below `pts.length` are entry parameters of the given types.
mutual
  def termFact (pts : List Ty) : Term → Option (List Nat × ElemTy)
    | .atom a => if a < pts.length then (match pts[a]! with | .tile [] e => some ([], e) | _ => none) else none
    | .dflt => none
    | .bid .. => none
    | t@(.app s args n k) =>
      if t.closed then (match t.eval execModel ⟨0, 1⟩ (fun _ => default) with | .ok v => fitsB v | .error _ => none)
      else opFact s (termFactList pts args) n k
  def termFactList (pts : List Ty) : List Term → List (Option (List Nat × ElemTy))
    | [] => []
    | t :: ts => termFact pts t :: termFactList pts ts
end

/-- The branch a condition takes on the current path, if known (closed constant or path fact). -/
def decided (pc : List (Term × Bool)) (t : Term) : Option Bool :=
  if constCond t = some true then some true
  else if constCond t = some false then some false
  else if decide ((t, true) ∈ pc) then some true
  else if decide ((t, false) ∈ pc) then some false
  else none

/-- A `select` whose condition is decided on this path is its chosen operand (`Meta.pureStep_select_decided`). -/
def selDecided (pc : List (Term × Bool)) (s : Sig) (ts : List Term) (n : Nat) : Option Term :=
  if s.toOp.short == "select" && n == 1 then
    match ts with
    | [c, x, y] => (decided pc c).map fun b => if b then x else y
    | _ => none
  else none

/-- `lref f q p`: the value of `q` agrees with that of `p` on every non-poison lane of `p`
(`Meta.lref_sound`). Rules: equal terms, and `p = select c x y` with `q` refining both `x` and `y`. -/
def lref : Nat → Term → Term → Bool
  | 0, q, p => decide (q = p)
  | f + 1, q, p => decide (q = p) ||
    match p with
    | .app s [_, x, y] 1 0 => s.toOp.short == "select" && lref f q x && lref f q y
    | _ => false

def seg11 : List Nat → Bool
  | 1 :: 1 :: _ => true
  | _ => false

abbrev SMap := Nat → Term

def SMap.set (m : SMap) (a : Nat) (t : Term) : SMap := fun x => if x = a then t else m x

def bindT (m : SMap) (res : Nat) : List Term → SMap
  | [] => m
  | t :: ts => bindT (m.set res t) (res + 1) ts

/-- Terms of a pure operation's results, before `assume` erasure. -/
def appTerms0 (s : Sig) (args : List Term) (n : Nat) : List Term :=
  (List.range n).map (.app s args n)

/-- Terms of a pure operation's results. An `assume` that completes returns its operand unchanged
(`Meta.pureStep_assume`), so its result is the operand's term: the optimizer may then drop an
`assume` that `P` evaluates (canonicalization removes redundant ones) and still compare equal. The
assume itself stays in `D`, so `Q` may evaluate it only where `P` does. -/
def appTerms (s : Sig) (args : List Term) (n : Nat) : List Term :=
  match s.toOp.short == "assume" && n == 1, args with
  | true, [x] => [x]
  | _, _ => appTerms0 s args n

def atoms (b n : Nat) : List Term := (List.range n).map fun i => .atom (b + i)

/-- One side of the comparison: the remaining tree and its atom-to-term map. -/
structure Side where
  tree : STree
  map : SMap

/-- A `store_ptr_tko` whose Q value lane-wise refines P's, with every other operand equal
(`Meta.memStep_store_ref`): P stores no poison lane on success, so both write the same. -/
def storeRef (P Q : Side) (s : Sig) (args args' : List Nat) : Bool :=
  s.toOp.short == "store_ptr_tko" && isWeakOp s.toOp && seg11 (segsOf s.toOp) &&
    match args, args' with
    | a :: v :: tl, a' :: v' :: tl' =>
      decide (P.map a = Q.map a') && decide (tl.map P.map = tl'.map Q.map) && lref 8 (Q.map v') (P.map v)
    | _, _ => false

/-- Terms of the pure operations at the start of `t`, before any branch, loop or region. -/
def prefixTerms : STree → SMap → Nat → List Term
  | .pure s args res n k, m, nx =>
    let ts := args.map m
    .app s ts n 0 :: prefixTerms k (bindT m res (appTerms s ts n)) nx
  | .mov srcs res k, m, nx => prefixTerms k (bindT m res (srcs.map m)) nx
  | .bid g res k, m, nx => prefixTerms k (bindT m res ((List.range 3).map (.bid g))) nx
  | _, _, _ => []

/-- A `for` with closed bounds that runs at least once. -/
def runsOnce (u : Bool) (lb ub st : Term) : Bool :=
  match lb.eval execModel ⟨0, 1⟩ (fun _ => default), ub.eval execModel ⟨0, 1⟩ (fun _ => default),
      st.eval execModel ⟨0, 1⟩ (fun _ => default) with
  | .ok a, .ok b, .ok c =>
    match forBounds u a b c with
    | .ok (_, lo, hi, _, _, bound) => decide (lo < hi ∧ 1 ≤ bound)
    | .error _ => false
  | _, _, _ => false

/-- Terms `P` evaluates in the first iteration of the loop it is at, when that loop runs at least
once (`Meta.firstIter_sound`): `Q` may evaluate them before the loop (LICM). -/
def firstIter (P : Side) (nx : Nat) : List Term :=
  match P.tree with
  | .loop u lb ub st init iv body _ _ _ =>
    if (P.map lb).closed && (P.map ub).closed && (P.map st).closed && runsOnce u (P.map lb) (P.map ub) (P.map st) then
      prefixTerms body (bindT P.map iv (atoms nx (init.length + 1))) (nx + init.length + 1)
    else []
  | _ => []

/-- Flagged integer arithmetic: cannot fail when overflow gives poison (MD-2), only under `strict_ub`. -/
def laxArith (s : Sig) (n : Nat) : Bool := n == 1 && arithNames.contains s.toOp.short

section
-- `lax`: verify for the MD-2 poison semantics only (float models with `strictUB = false`), so `Q`
-- may also speculate flagged integer arithmetic (`Meta.check_refines_lax`).
variable (lax : Bool) (pts : List Ty)

/-- A one-lane integer fact of width at least 1 (a usable condition bit). -/
def bitFact : Option (List Nat × ElemTy) → Bool
  | some ([], .int w) => decide (1 ≤ w)
  | _ => false

/-- The value of a one-lane `i1` condition with known bit. -/
def bitVal (b : Bool) : Val := .tile { shape := [], elem := .int 1, lanes := #[.v (if b then 1 else 0)] }

/-- Operations whose result does not depend on the float model. -/
def peOp (s : Sig) : Bool :=
  indepNames.contains s.toOp.short ||
    (arithNames.contains s.toOp.short && (enumV s.toOp "overflow").getD "none" == "none")

-- Partial evaluation under the path facts (`Meta.pe_sound`): closed terms, decided one-bit
-- conditions, and model-free operations of evaluated operands.
mutual
  def pe (pc : List (Term × Bool)) : Term → Option Val
    | .app s args n k =>
      if (Term.app s args n k).closed then ((Term.app s args n k).eval execModel ⟨0, 1⟩ (fun _ => default)).toOption
      else if termFact pts (.app s args n k) = some ([], .int 1) ∧ (decided pc (.app s args n k)).isSome then
        (decided pc (.app s args n k)).map bitVal
      else if peOp s then
        match peList pc args with
        | some vs =>
          match pureStep execModel s.toOp vs with
          | .ok rs => if rs.length = n then some (rs.getD k default) else none
          | .error _ => none
        | none => none
      else none
    | _ => none
  def peList (pc : List (Term × Bool)) : List Term → Option (List Val)
    | [] => some []
    | t :: ts =>
      match pe pc t, peList pc ts with
      | some v, some vs => some (v :: vs)
      | _, _ => none
end

/-- Equal values under the path facts. -/
def valEq (pc : List (Term × Bool)) (a b : Term) : Bool :=
  match pe pts pc a, pe pts pc b with
  | some x, some y => decide (x = y)
  | _, _ => false

/-- Equal values, possibly after splitting on a one-bit subterm (`Meta.splitEq_sound`). -/
def splitEq (pc : List (Term × Bool)) (a b : Term) : Bool :=
  orL (valEq pts pc a b) fun _ =>
    ((subApps a ++ subApps b).filter (fun c => decide (termFact pts c = some ([], .int 1)))).any fun c =>
      valEq pts ((c, true) :: pc) a b && valEq pts ((c, false) :: pc) a b

/-- `(a == b) = true` on this path, with `a` and `b` one-lane integers of one type: `a ≡ b`. -/
def eqFact (pc : List (Term × Bool)) (a b : Term) : Bool :=
  pc.any fun p => p.2 && match p.1 with
    | .app s [x, y] 1 0 =>
      s.toOp.short == "cmpi" && (enumV s.toOp "comparison_predicate").getD "" == "equal" &&
        decide (x = a ∧ y = b) && (match termFact pts a, termFact pts b with
          | some ([], .int w), some ([], .int w') => decide (w = w')
          | _, _ => false)
    | _ => false

/-- Congruence: one operation applied to pointwise related operands. -/
def congrEq (r : List (Term × Bool) → Term → Term → Bool) (pc : List (Term × Bool)) (a b : Term) : Bool :=
  match a, b with
  | .app s as n k, .app s' bs n' k' =>
    decide (s = s' ∧ n = n' ∧ k = k') && as.length == bs.length && (as.zip bs).all fun p => r pc p.1 p.2
  | _, _ => false

/-- `select c x y` is related to `z` when both branches are, under the branch's path fact. -/
def selEqR (r : List (Term × Bool) → Term → Term → Bool) (pc : List (Term × Bool)) (a z : Term) : Bool :=
  match a with
  | .app s [c, x, y] 1 0 =>
    s.toOp.short == "select" && decide (termFact pts c = some ([], .int 1)) &&
      r ((c, true) :: pc) x z && r ((c, false) :: pc) y z
  | _ => false

/-- Symbolic equality of values (`Meta.seq_sound`). -/
def seq : Nat → List (Term × Bool) → Term → Term → Bool
  | 0, pc, a, b => orL (decide (a = b)) fun _ => valEq pts pc a b
  | f + 1, pc, a, b =>
    orL (decide (a = b)) fun _ => orL (valEq pts pc a b) fun _ => orL (eqFact pts pc a b) fun _ =>
      orL (eqFact pts pc b a) fun _ => orL (congrEq (seq f) pc a b) fun _ =>
        orL (selEqR pts (seq f) pc a b) fun _ => selEqR pts (seq f) pc b a

/-- `t = mini(K, H)` (or `maxi`) with the loop's signedness. -/
def isMinMaxOf (nm : String) (u : Bool) (t K H : Term) : Bool :=
  match t with
  | .app s [a, b] 1 0 => s.toOp.short == nm && isSigned s.toOp == !u && decide (a = K ∧ b = H)
  | _ => false

/-- A `for` with closed bounds, step 1 and upper bound at most the maximum value. -/
def unitStep (u : Bool) (lb ub st : Term) : Bool :=
  match lb.eval execModel ⟨0, 1⟩ (fun _ => default), ub.eval execModel ⟨0, 1⟩ (fun _ => default),
      st.eval execModel ⟨0, 1⟩ (fun _ => default) with
  | .ok a, .ok b, .ok c =>
    match forBounds u a b c with
    | .ok (_, _, hi, stp, maxv, _) => decide (stp = 1 ∧ hi ≤ maxv)
    | .error _ => false
  | _, _, _ => false

/-- The element type of a closed loop bound. -/
def boundElem (lb : Term) : ElemTy :=
  match lb.eval execModel ⟨0, 1⟩ (fun _ => default) with
  | .ok v => v.tileD.elem
  | .error _ => default

/-- The comparison a loop split branches on: the first `cmpi` of the body, after any pure operations,
that compares the induction variable with another value. This is only a heuristic for finding `K`:
`Meta.splitRule_sound` holds whatever comparison is chosen, because the rule proves the path fact
`cmpi(iv, K)` for each iteration directly. -/
def splitCmp (iv : Nat) : STree → Option (Sig × Nat)
  | .pure s [a0, ka] _ 1 k => if s.toOp.short == "cmpi" && a0 == iv then some (s, ka) else splitCmp iv k
  | .pure _ _ _ _ k => splitCmp iv k
  | _ => none

/-- NVIDIA `LoopSplit` on a unit-step loop whose body branches on `iv < K` or `iv ≥ K`: `Q` runs the
iterations below `K` in a first loop and the rest in a second (`Meta.splitRule_sound`). -/
def splitRule (rec : Side → Side → Nat → List (Term × Bool) → List Term → Bool) (P Q : Side) (nx : Nat)
    (pc : List (Term × Bool)) (D : List Term) : Bool :=
  match P.tree, Q.tree with
  | .loop u lb ub st init iv body res n k,
    .loop u1 lb1 ub1 st1 init1 iv1 body1 res1 n1 (.loop u2 lb2 ub2 st2 init2 iv2 body2 res2 n2 kQ) =>
    let m := init.length
    let mB := bindT P.map iv (atoms nx (m + 1))
    match splitCmp iv body with
    | some (sc, ka) =>
      let Kt := mB ka
      let pred := (enumV sc.toOp "comparison_predicate").getD ""
      let mQ2 := bindT Q.map res1 (atoms nx n)
      let b1 := pred == "less_than"
      let mB2 := bindT P.map iv (atoms (nx + n) (m + 1))
      sc.toOp.short == "cmpi" && Kt.lt nx && n == m &&
      decide (termFact pts Kt = some ([], boundElem (P.map lb))) && isIntE (boundElem (P.map lb)) &&
      decide (1 ≤ (boundElem (P.map lb)).width) &&
      decide (termFact pts (P.map lb) = some ([], boundElem (P.map lb))) &&
      decide (termFact pts (P.map ub) = some ([], boundElem (P.map lb))) &&
      decide (termFact pts (P.map st) = some ([], boundElem (P.map lb))) &&
      (pred == "less_than" || pred == "greater_than_or_equal") && isSigned sc.toOp == !u &&
      u1 == u && u2 == u && n1 == n && n2 == n && init1.length == m && init2.length == m &&
      (P.map lb).closed && (P.map ub).closed && (P.map st).closed && unitStep u (P.map lb) (P.map ub) (P.map st) &&
      decide (Q.map lb1 = P.map lb) && decide (Q.map st1 = P.map st) &&
      isMinMaxOf "mini" u (Q.map ub1) Kt (P.map ub) &&
      decide (init1.map Q.map = init.map P.map) && decide (init2.map mQ2 = atoms nx n) &&
      isMinMaxOf "maxi" u (mQ2 lb2) Kt (P.map lb) && decide (mQ2 ub2 = P.map ub) && decide (mQ2 st2 = P.map st) &&
      rec ⟨body, mB⟩ ⟨body1, bindT Q.map iv1 (atoms nx (m + 1))⟩ (nx + m + 1) ((.app sc [.atom nx, Kt] 1 0, b1) :: pc) D &&
      rec ⟨body, mB2⟩ ⟨body2, bindT mQ2 iv2 (atoms (nx + n) (m + 1))⟩ (nx + n + m + 1)
        ((.app sc [.atom (nx + n), Kt] 1 0, !b1) :: pc) D &&
      rec ⟨k, bindT P.map res (atoms (nx + n) n)⟩ ⟨kQ, bindT mQ2 res2 (atoms (nx + n) n)⟩ (nx + n + n) pc D
    | none => false
  | _, _ => false

/-- Pointwise equal operand values. -/
def argsEq (pc : List (Term × Bool)) : List Term → List Term → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    (orL (decide (a = b)) fun _ => orL (splitEq pts pc a b) fun _ => seq pts 6 pc a b) && argsEq pc as bs
  | _, _ => false

/-- `andi`/`ori` of conditions decided on this path (`Meta.decided2_sound`). -/
def decided2 (pc : List (Term × Bool)) : Term → Option Bool
  | .app s [x, y] 1 0 =>
    if (enumV s.toOp "overflow").getD "none" == "none" && bitFact (termFact pts x) && bitFact (termFact pts y) then
      if s.toOp.short == "andi" then
        if decided pc x = some false || decided pc y = some false then some false
        else if decided pc x = some true && decided pc y = some true then some true else none
      else if s.toOp.short == "ori" then
        if decided pc x = some true || decided pc y = some true then some true
        else if decided pc x = some false && decided pc y = some false then some false else none
      else none
    else none
  | _ => none

/-- `Q`'s step, then the synchronized step, once `P` is at a memory operation, a loop or a block
exit. `rec` is the comparison with one less unit of fuel. -/
def cmpQ (rec : Side → Side → Nat → List (Term × Bool) → List Term → Bool)
    (P Q : Side) (nx : Nat) (pc : List (Term × Bool)) (D : List Term) : Bool :=
  match Q.tree with
  | .pure s args res n k =>
    let ts := args.map Q.map
    match selDecided pc s ts n with
    | some t => rec P ⟨k, bindT Q.map res [t]⟩ nx pc D
    | none =>
      (orL (decide (.app s ts n 0 ∈ D)) fun _ => orL (closedOk (.app s ts n 0)) fun _ => orL (infallible s n) fun _ => orL (viewOk s ts n) fun _ =>
        orL (decide (.app s ts n 0 ∈ firstIter P nx)) fun _ => lax && laxArith s n) && rec P ⟨k, bindT Q.map res (appTerms s ts n)⟩ nx pc D
  | .mov srcs res k => rec P ⟨k, bindT Q.map res (srcs.map Q.map)⟩ nx pc D
  | .bid g res k => rec P ⟨k, bindT Q.map res ((List.range 3).map (.bid g))⟩ nx pc D
  | .ite c t e =>
    let ct := Q.map c
    if constCond ct = some true then rec P ⟨t, Q.map⟩ nx pc D
    else if constCond ct = some false then rec P ⟨e, Q.map⟩ nx pc D
    else if decide ((ct, true) ∈ pc) then rec P ⟨t, Q.map⟩ nx pc D
    else if decide ((ct, false) ∈ pc) then rec P ⟨e, Q.map⟩ nx pc D
    else match decided2 pts pc ct with
      | some b => rec P ⟨if b then t else e, Q.map⟩ nx pc D
      | none => false
  | _ =>
    match P.tree, Q.tree with
    | .mem s args res n k, .mem s' args' res' n' k' =>
      decide (s = s') && n == n' && (orL (decide (args.map P.map = args'.map Q.map)) fun _ =>
          orL (storeRef P Q s args args') fun _ => argsEq pts pc (args.map P.map) (args'.map Q.map)) &&
        rec ⟨k, bindT P.map res (atoms nx n)⟩ ⟨k', bindT Q.map res' (atoms nx n)⟩ (nx + n) pc D
    | .loop u lb ub st init iv body res n k, .loop u' lb' ub' st' init' iv' body' res' n' k' =>
      let m := init.length
      orL (u == u' && n == n' && init'.length == m && decide (P.map lb = Q.map lb') && decide (P.map ub = Q.map ub') &&
        decide (P.map st = Q.map st') && decide (init.map P.map = init'.map Q.map) &&
        rec ⟨body, bindT P.map iv (atoms nx (m + 1))⟩ ⟨body', bindT Q.map iv' (atoms nx (m + 1))⟩ (nx + m + 1) pc D &&
        rec ⟨k, bindT P.map res (atoms nx n)⟩ ⟨k', bindT Q.map res' (atoms nx n)⟩ (nx + n) pc D) fun _ =>
      splitRule pts rec P Q nx pc D
    | .wloop init bargs body res n k, .wloop init' bargs' body' res' n' k' =>
      let m := init.length
      n == n' && init'.length == m && decide (init.map P.map = init'.map Q.map) &&
        rec ⟨body, bindT P.map bargs (atoms nx m)⟩ ⟨body', bindT Q.map bargs' (atoms nx m)⟩ (nx + m) pc D &&
        rec ⟨k, bindT P.map res (atoms nx n)⟩ ⟨k', bindT Q.map res' (atoms nx n)⟩ (nx + n) pc D
    | .red s args bargs body res k, .red s' args' bargs' body' res' k' =>
      let m := bargs.length
      let n := s.outs.length
      decide (s = s') && bargs'.length == m && decide (args.map P.map = args'.map Q.map) &&
        rec ⟨body, bindT P.map bargs.head! (atoms nx m)⟩ ⟨body', bindT Q.map bargs'.head! (atoms nx m)⟩ (nx + m) pc D &&
        rec ⟨k, bindT P.map res (atoms nx n)⟩ ⟨k', bindT Q.map res' (atoms nx n)⟩ (nx + n) pc D
    | .done c vs, .done c' vs' => decide (c = c') && decide (vs.map P.map = vs'.map Q.map)
    | _, _ => false

/-- Compare `Q` against `P`. `nx`: next shared atom; `pc`: path condition; `D`: pure applications
`P` evaluates on this path. `P` advances through pure code and branches first. -/
def cmp : Nat → Side → Side → Nat → List (Term × Bool) → List Term → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, P, Q, nx, pc, D =>
    match P.tree with
    | .pure s args res n k =>
      let ts := args.map P.map
      match selDecided pc s ts n with
      | some t => cmp f ⟨k, bindT P.map res [t]⟩ Q nx pc D
      | none => cmp f ⟨k, bindT P.map res (appTerms s ts n)⟩ Q nx pc (.app s ts n 0 :: D)
    | .mov srcs res k => cmp f ⟨k, bindT P.map res (srcs.map P.map)⟩ Q nx pc D
    | .bid g res k => cmp f ⟨k, bindT P.map res ((List.range 3).map (.bid g))⟩ Q nx pc D
    | .ite c t e =>
      let ct := P.map c
      if constCond ct = some true then cmp f ⟨t, P.map⟩ Q nx pc D
      else if constCond ct = some false then cmp f ⟨e, P.map⟩ Q nx pc D
      else if decide ((ct, true) ∈ pc) then cmp f ⟨t, P.map⟩ Q nx pc D
      else if decide ((ct, false) ∈ pc) then cmp f ⟨e, P.map⟩ Q nx pc D
      else cmp f ⟨t, P.map⟩ Q nx ((ct, true) :: pc) D && cmp f ⟨e, P.map⟩ Q nx ((ct, false) :: pc) D
    | _ => cmpQ lax pts (fun P Q nx pc D => cmp f P Q nx pc D) P Q nx pc D

end

def initMap (m : Nat) : SMap := fun a => if a < m then .atom a else .dflt

def checkKernels (KP KQ : Kernel) : Bool :=
  decide (KP.params = KQ.params) &&
    cmp false KP.params 1000000 ⟨KP.body, initMap KP.params.length⟩ ⟨KQ.body, initMap KQ.params.length⟩ KP.params.length [] []

def checkKernelsLax (KP KQ : Kernel) : Bool :=
  decide (KP.params = KQ.params) &&
    cmp true KP.params 1000000 ⟨KP.body, initMap KP.params.length⟩ ⟨KQ.body, initMap KQ.params.length⟩ KP.params.length [] []

/-- The checker: `true` means `Q` is verified against `P` (see `Meta.check_sound`). `P` and `Q` must
declare the same module globals, operation for operation (shape, initializer, alignment, visibility),
since the launch holds their initial contents, and the same top-level `alloca`s (MD-29), attribute for
attribute. -/
def check (P Q : Op) : Bool :=
  match elabKernel P, elabKernel Q with
  | some KP, some KQ =>
    (globalAttrs P == globalAttrs Q && globalDefs P == globalDefs Q && allocaDefs P == allocaDefs Q &&
      allocaAttrs P == allocaAttrs Q) &&
      checkKernels KP KQ
  | _, _ => false

/-- The checker for the MD-2 poison semantics only (`Meta.check_refines_lax`). -/
def checkLax (P Q : Op) : Bool :=
  match elabKernel P, elabKernel Q with
  | some KP, some KQ =>
    (globalAttrs P == globalAttrs Q && globalDefs P == globalDefs Q && allocaDefs P == allocaDefs Q &&
      allocaAttrs P == allocaAttrs Q) && checkKernelsLax KP KQ
  | _, _ => false

end TIV.Check
