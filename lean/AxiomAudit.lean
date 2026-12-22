import Lean
import TIV

/-!
Axiom audit (spec §5.3). Lists every theorem in the `TIV` namespace with its axioms and fails
if any theorem depends on an axiom outside Tier K (`propext`, `Quot.sound`, `Classical.choice`), for
example `sorryAx`, a user-declared axiom, or a native-computation axiom.
-/
open Lean

def tierK : List Name := [``propext, ``Quot.sound, ``Classical.choice]

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `TIV }] {} (trustLevel := 1024)
  let mut thms : Array Name := #[]
  for (n, info) in env.constants.toList do
    if (`TIV).isPrefixOf n && !n.isInternal then
      if let .thmInfo _ := info then thms := thms.push n
  let ctx : Core.Context := { fileName := "<axiom-audit>", fileMap := default }
  let st : Core.State := { env }
  let mut bad := 0
  for n in thms.qsort (·.toString < ·.toString) do
    let (axs, _) ← (collectAxioms (m := CoreM) n).toIO ctx st
    let extra := axs.filter (!tierK.contains ·)
    IO.println s!"{n}: {axs.toList}"
    if !extra.isEmpty then
      bad := bad + 1
      IO.println s!"  NOT TIER K: {extra.toList}"
  IO.println s!"{thms.size} theorems audited, {bad} outside Tier K"
  -- every modeling decision must name existing declarations
  let mut missing := 0
  for d in TIV.Decisions.all do
    for n in d.implementedBy do
      if !env.contains n then
        missing := missing + 1
        IO.println s!"{d.id}: missing declaration {n}"
  IO.println s!"{TIV.Decisions.all.length} modeling decisions checked, {missing} missing declarations"
  return if bad == 0 && missing == 0 then 0 else 1
