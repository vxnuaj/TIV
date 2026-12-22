/-
Diagnostics for the checker (untrusted, not used by any theorem): the first reason `cmp` fails.
Mirrors `Check.cmp` and `Check.cmpQ`.
-/
import TIV.Check

namespace TIV.Check

open TIV TIV.Sem

def _root_.TIV.Sem.STree.tag : STree → String
  | .done c _ => s!"done {repr c}" | .pure s .. => s!"pure {s.name}" | .mem s .. => s!"mem {s.name}"
  | .mov .. => "mov" | .bid .. => "bid" | .ite .. => "ite" | .loop .. => "loop" | .red .. => "reduce"
  | .wloop .. => "while-loop"

def why : Nat → Side → Side → Nat → List (Term × Bool) → List Term → Option String
  | 0, _, _, _, _, _ => some "fuel"
  | f + 1, P, Q, nx, pc, D =>
    match P.tree with
    | .pure s args res n k =>
      let ts := args.map P.map
      match selDecided pc s ts n with
      | some t => why f ⟨k, bindT P.map res [t]⟩ Q nx pc D
      | none => why f ⟨k, bindT P.map res (appTerms s ts n)⟩ Q nx pc (.app s ts n 0 :: D)
    | .mov srcs res k => why f ⟨k, bindT P.map res (srcs.map P.map)⟩ Q nx pc D
    | .bid g res k => why f ⟨k, bindT P.map res ((List.range 3).map (.bid g))⟩ Q nx pc D
    | .ite c t e =>
      let ct := P.map c
      if constCond ct = some true then why f ⟨t, P.map⟩ Q nx pc D
      else if constCond ct = some false then why f ⟨e, P.map⟩ Q nx pc D
      else if decide ((ct, true) ∈ pc) then why f ⟨t, P.map⟩ Q nx pc D
      else if decide ((ct, false) ∈ pc) then why f ⟨e, P.map⟩ Q nx pc D
      else (why f ⟨t, P.map⟩ Q nx ((ct, true) :: pc) D).orElse fun _ => why f ⟨e, P.map⟩ Q nx ((ct, false) :: pc) D
    | _ =>
    match Q.tree with
    | .pure s args res n k =>
      let ts := args.map Q.map
      if let some t := selDecided pc s ts n then why f P ⟨k, bindT Q.map res [t]⟩ nx pc D else
      if decide (.app s ts n 0 ∈ D) || closedOk (.app s ts n 0) || infallible s n || viewOk s ts n ||
        decide (.app s ts n 0 ∈ firstIter P nx) then why f P ⟨k, bindT Q.map res (appTerms s ts n)⟩ nx pc D
      else some s!"Q evaluates {s.name} that P does not evaluate on this path (P at {P.tree.tag})"
    | .mov srcs res k => why f P ⟨k, bindT Q.map res (srcs.map Q.map)⟩ nx pc D
    | .bid g res k => why f P ⟨k, bindT Q.map res ((List.range 3).map (.bid g))⟩ nx pc D
    | .ite c t e =>
      let ct := Q.map c
      if constCond ct = some true then why f P ⟨t, Q.map⟩ nx pc D
      else if constCond ct = some false then why f P ⟨e, Q.map⟩ nx pc D
      else if decide ((ct, true) ∈ pc) then why f P ⟨t, Q.map⟩ nx pc D
      else if decide ((ct, false) ∈ pc) then why f P ⟨e, Q.map⟩ nx pc D
      else some "Q branches on a condition P does not"
    | _ =>
    match P.tree, Q.tree with
    | .mem s args res n k, .mem s' args' res' n' k' =>
      if !(decide (s = s')) then some s!"memory ops differ: {s.name} vs {s'.name}"
      else if args.map P.map != args'.map Q.map && !storeRef P Q s args args' then some s!"{s.name} operands differ"
      else why f ⟨k, bindT P.map res (atoms nx n)⟩ ⟨k', bindT Q.map res' (atoms nx n)⟩ (nx + n) pc D
    | .loop _ lb ub st init iv body res n k, .loop _ lb' ub' st' init' iv' body' res' _ k' =>
      let m := init.length
      if P.map lb != Q.map lb' || P.map ub != Q.map ub' || P.map st != Q.map st' then some "loop bounds differ"
      else if init.map P.map != init'.map Q.map then some "loop initial values differ"
      else ((why f ⟨body, bindT P.map iv (atoms nx (m + 1))⟩ ⟨body', bindT Q.map iv' (atoms nx (m + 1))⟩ (nx + m + 1) pc D).map
          ("in loop body: " ++ ·)).orElse fun _ =>
        why f ⟨k, bindT P.map res (atoms nx n)⟩ ⟨k', bindT Q.map res' (atoms nx n)⟩ (nx + n) pc D
    | .wloop init bargs body res n k, .wloop init' bargs' body' res' _ k' =>
      let m := init.length
      if init.map P.map != init'.map Q.map then some "loop initial values differ"
      else ((why f ⟨body, bindT P.map bargs (atoms nx m)⟩ ⟨body', bindT Q.map bargs' (atoms nx m)⟩ (nx + m) pc D).map
          ("in loop body: " ++ ·)).orElse fun _ =>
        why f ⟨k, bindT P.map res (atoms nx n)⟩ ⟨k', bindT Q.map res' (atoms nx n)⟩ (nx + n) pc D
    | .red s args bargs body res k, .red _ args' bargs' body' res' k' =>
      let m := bargs.length
      if args.map P.map != args'.map Q.map then some "reduce operands differ"
      else ((why f ⟨body, bindT P.map bargs.head! (atoms nx m)⟩ ⟨body', bindT Q.map bargs'.head! (atoms nx m)⟩ (nx + m) pc D).map
          ("in reduce body: " ++ ·)).orElse fun _ =>
        why f ⟨k, bindT P.map res (atoms nx s.outs.length)⟩ ⟨k', bindT Q.map res' (atoms nx s.outs.length)⟩ (nx + s.outs.length) pc D
    | .done c vs, .done c' vs' =>
      if c != c' then some "different block exits" else if vs.map P.map != vs'.map Q.map then some "block results differ" else none
    | a, b => some s!"structure differs: P at {a.tag}, Q at {b.tag}"

def checkWhy (P Q : Op) : String :=
  match elabKernel P, elabKernel Q with
  | some KP, some KQ =>
    if !(globalAttrs P == globalAttrs Q && globalDefs P == globalDefs Q) then "the module globals differ" else
    if !(allocaDefs P == allocaDefs Q && allocaAttrs P == allocaAttrs Q) then "the top-level allocas differ" else
    (why 1000000 ⟨KP.body, initMap KP.params.length⟩ ⟨KQ.body, initMap KQ.params.length⟩ KP.params.length [] []).getD "ok"
  | _, _ => "elaboration failed"

end TIV.Check
