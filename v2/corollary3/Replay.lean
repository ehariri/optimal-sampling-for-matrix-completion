import Lean.Replay
import Lean.Util.CollectAxioms

open Lean

/-- Replay the imported project declarations over Mathlib. Count the five
new modules separately, forbid skipped declarations there, and check that
the final proof really traverses both the sampling and recovery results. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let original ← importModules #[{module := `Corollary3}] {}
  let target := `Corollary3.uniform_design
  let some (.thmInfo _) := original.toKernelEnv.find? target
    | throw (IO.userError s!"expected a theorem named {target}")
  let (_, deps) := ((CollectAxioms.collect target).run original).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in deps.axioms do
    unless allowed.contains ax do
      throw (IO.userError s!"unexpected axiom {ax}")
  IO.println s!"{target} depends on axioms {deps.axioms}"
  for name in #[
      `MatrixCompletion.Nonadaptive.envelope_classification,
      `MatrixCompletion.Nonadaptive.corollary3_sampling,
      `MatrixCompletion.Nonadaptive.corollary3_uniform,
      `Fast.RectMinimax.attainment,
      `Fast.RectMinimax.decoder_success,
      `Fast.Rect.physical_at_rate,
      `Corollary3.risk_eq,
      `Corollary3.bernoulli_witness,
      `Corollary3.successive_witness,
      `Corollary3.Witness.feasible] do
    unless deps.visited.contains name do
      throw (IO.userError s!"dependency missing from the proof: {name}")
    IO.println s!"Dependency verified: {name}"
  let mut checked ← importModules #[{module := `Mathlib}] {}
  if (checked.toKernelEnv.find? target).isSome then
    throw (IO.userError "unexpected theorem in base environment")
  let mut modules := 0
  let mut count := 0
  let mut helpers := 0
  let mut added := 0
  let mut newModules := 0
  let mut state := deps
  for mod in original.header.modules, data in original.header.moduleData do
    let fresh := Name.isPrefixOf `Corollary3 mod.module
    unless fresh || Name.isPrefixOf `MatrixCompletion mod.module ||
        Name.isPrefixOf `Fast mod.module do continue
    let mut block : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if fresh then
        let (_, s) := ((CollectAxioms.collect ci.name).run original).run state
        state := s
        unless state.axioms.all (fun ax => allowed.contains ax) do
          throw (IO.userError s!"unexpected axiom in {ci.name}: {state.axioms}")
      if ci.isUnsafe || ci.isPartial then
        if fresh then throw (IO.userError s!"unexpected runtime helper {ci.name}")
        helpers := helpers + 1
        continue
      if let some prev := checked.toKernelEnv.find? ci.name then
        unless prev.levelParams == ci.levelParams && prev.type == ci.type &&
            prev.value? true == ci.value? true do
          throw (IO.userError s!"declarations disagree: {ci.name}")
        continue
      block := block.insert ci.name ci
    if block.isEmpty then continue
    let next ← Environment.replay block checked
    checked := Environment.ofKernelEnv next.toKernelEnv
    for (key, _) in block do
      unless (checked.toKernelEnv.find? key).isSome do
        throw (IO.userError s!"kernel replay missed {key}")
    if fresh then
      newModules := newModules + 1
      added := added + block.size
      IO.println s!"Replayed {mod.module}: {block.size} declarations"
    modules := modules + 1
    count := count + block.size
  unless (checked.toKernelEnv.find? target).isSome && newModules == 5 do
    throw (IO.userError "incomplete corollary replay")
  IO.println s!"Kernel replay passed for {target}."
  IO.println s!"New proof: {added} declarations in {newModules} modules, none skipped."
  IO.println s!"Including dependencies: {count} declarations in {modules} modules. Skipped {helpers} dependency runtime helpers."
