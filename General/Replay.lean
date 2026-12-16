import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/- Re-submit the project's compiled constants to Lean's own kernel in an
   environment containing just its imports. Reject local axioms and audit
   transitive dependencies. This is not a second kernel implementation. -/
open Lean

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "provide the path to Quartets.olean")
  initSearchPath (← findSysroot)
  let (mod, _) ← readModuleData path
  IO.println s!"Lean {Lean.versionString} | {path}"
  let base ← importModules mod.imports {} (trustLevel := 0)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut thms : Array Name := #[]
  for ci in mod.constants do
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"unexpected unsafe or partial declaration {ci.name}")
    if let .axiomInfo _ := ci then
      throw (IO.userError s!"local axiom {ci.name}")
    if let .thmInfo _ := ci then thms := thms.push ci.name
    if (base.find? ci.name).isSome then
      throw (IO.userError s!"import contains local declaration {ci.name}")
    decls := decls.insert ci.name ci
  for key in [`Quartet.general, `Quartet.open_dense, `Quartet.isolate, `Quartet.realizes_iff,
              `Quartet.covers_iff, `Quartet.maximin, `Quartet.lists_count,
              `Quartet.observation_bound] do
    unless thms.contains key do throw (IO.userError s!"missing {key}")
  let checked ← Environment.replay decls base
  let mut state : CollectAxioms.State := {}
  for ci in mod.constants do
    unless (checked.find? ci.name).isSome do
      throw (IO.userError s!"replay omitted {ci.name}")
    state := (((CollectAxioms.collect ci.name).run checked).run state).2
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do
      throw (IO.userError s!"unapproved dependency {ax}")
  IO.println s!"Replayed {decls.size} constants, including {thms.size} theorem declarations (including generated auxiliaries)."
  IO.println s!"Axiom dependencies of all local declarations: {state.axioms}"
  IO.println "PASS: kernel replay, required declarations and axiom audit"
