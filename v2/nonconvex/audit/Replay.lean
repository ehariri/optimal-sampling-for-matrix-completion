import Lean.Replay
import Lean.Util.CollectAxioms

open Lean

/-- Inspect the entire project import tree, then replay each of the project's
safe declarations in a fresh environment using only its library imports. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let original ← importModules #[{ module := `Fast }] {}
  let mut base : Array Import := #[]
  for mod in original.header.modules do
    if !(`Fast).isPrefixOf mod.module then base := base.push { module := mod.module }
  let mut verified ← importModules base {}
  let mut state : CollectAxioms.State := {}
  let mut total := 0
  let mut skipped := 0
  for mod in original.header.modules, data in original.header.moduleData do
    unless (`Fast).isPrefixOf mod.module do continue
    let mut block : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      let (_, st) := ((CollectAxioms.collect c.name).run original).run state
      state := st
      for ax in state.axioms do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throw (IO.userError s!"{c.name} depends on {ax}")
      if c.isUnsafe || c.isPartial then
        skipped := skipped + 1
        continue
      if let some old := verified.toKernelEnv.find? c.name then
        unless old.levelParams == c.levelParams && old.type == c.type &&
            old.value? true == c.value? true do
          throw (IO.userError s!"mismatch on {c.name}")
        continue
      block := block.insert c.name c
    if block.isEmpty then continue
    let fresh ← Environment.replay block verified
    verified := Environment.ofKernelEnv fresh.toKernelEnv
    for (key, _) in block do
      unless (verified.toKernelEnv.find? key).isSome do
        throw (IO.userError s!"missing {key} after replay")
    total := total + block.size
    IO.println s!"{mod.module}   {block.size}"
  for key in #[`Fast.Matching.entry_witnesses, `Fast.Coding.fixed_outside_count, `Fast.Power.weighted_lift, `Fast.Transport.mask_projected, `Fast.Stability.dyadic_stability,
    `Fast.Coloring.distinct_restricted_bound, `Fast.Frames.eigenframe_transfer,
    `Fast.Recovery.Run.Event.frobenius, `Fast.Recovery.Run.Event.exact_limit,
    `Fast.Recovery.conditional_recovery,
    `Fast.Patterns.matching_mass,
    `Fast.Patterns.matching_count,
    `Fast.GroupedMoment.grouped,
    `Fast.NestedTrace.trace,
    `Fast.Oriented.trace,
    `Fast.Expansion.tree_expansion,
    `Fast.Expansion.frame_expansion,
    `Fast.Raw.tree_term,
    `Fast.Raw.frame_term,
    `Fast.Duhamel.canonicalJets_taylor,
    `Fast.Duhamel.coeff_mem,
    `Fast.Atoms.coeff_step,
    `Fast.Sums.composed_double,
    `Fast.Sums.valid,
    `Fast.Sums.all_trees,
    `Fast.Sums.universal,
    `Fast.Sums.inputs,
    `Fast.Sums.failure,
    `Fast.Isometry.rip_failure,
    `Fast.Quantized.rounded_failure,
    `Fast.Quantized.encode_by_search,
    `Fast.Numerics.Computation.calculation,
    `Fast.Trajectory.factored_calculations,
    `Fast.SingleMask.large,
    `Fast.SingleMask.accepted,
    `Fast.Runtime.operations_bound,
    `Fast.Runtime.uniform_work,
    `Fast.Runtime.trace_spec,
    `Fast.Runtime.trajectoryWork_bound,
    `Fast.Optimal.observations,
    `Fast.Optimal.event,
    `Fast.Optimal.joint,
    `Fast.Optimal.uniform,
    `Fast.Optimal.optimal,
    `Fast.Optimal.sparse_run,
    `Fast.Rect.padded_inc,
    `Fast.Rect.rank_pad,
    `Fast.Rect.restrict_result,
    `Fast.RectCore.step_eq,
    `Fast.RectTrajectory.coupled_observed,
    `Fast.RectTrajectory.output_eq_readout,
    `Fast.RectTrajectory.coupled_physical_state,
    `Fast.RectTrajectory.coupled_physical,
    `Fast.Rect.observations,
    `Fast.Sharp.scaled_sum,
    `Fast.Sharp.frame_term,
    `Fast.Sharp.forest,
    `Fast.Sharp.frame_test,
    `Fast.SharpCoeff.Pinned.listed,
    `Fast.SharpDet.accepted,
    `Fast.Rect.pinned_failure,
    `Fast.RectLaw.project,
    `Fast.RectLaw.both_laws,
    `Fast.RectLaw.transfer,
    `Fast.Rect.witness,
    `Fast.Rect.at_rate,
    `Fast.Rect.optimal,
    `Fast.Rect.uniform,
    `Fast.RectRuntime.bernoulli_work,
    `Fast.RectRuntime.uniform_work,
    `Fast.RectRuntime.trace_spec,
    `Fast.RectRuntime.billed_threshold,
    `Fast.RectRuntime.run_spec,
    `Fast.RectRuntime.execute_value,
    `Fast.RectRuntime.execute_spec,
    `Fast.Rect.compute_eq,
    `Fast.Rect.physical_optimal,
    `Fast.Rect.square,
    `MatrixCompletion.Minimax.SignedFamily.injective,
    `MatrixCompletion.Minimax.SignedFamily.indistinguishable,
    `MatrixCompletion.Minimax.signed_rectangular_family,
    `MatrixCompletion.Minimax.rectangular_family,
    `Fast.LowerBound.Law.negative_uniform,
    `Fast.LowerBound.Law.variance,
    `Fast.LowerBound.measurable_limit,
    `Fast.LowerBound.lower_bound,
    `Fast.LowerBound.bernoulli_lower,
    `Fast.LowerBound.uniform_lower,
    `Fast.LowerBound.convergence_lower,
    `Fast.LowerBound.minimax_bound,
    `Fast.LowerBound.minimax_tendsto,
    `Fast.RectMinimax.decoder_success,
    `Fast.RectMinimax.upper,
    `Fast.RectMinimax.enough_iff,
    `Fast.RectMinimax.minimax_order,
    `Fast.Rect.Control.scores,
    `Fast.Rect.Recovers.scores,
    `Fast.RectMinimax.class_order,
    `Fast.RectMinimax.full_class] do
    unless (verified.toKernelEnv.find? key).isSome do
      throw (IO.userError s!"missing {key}")
  IO.println s!"Axioms passed. Replayed {total} declarations. Skipped {skipped} runtime helpers."
