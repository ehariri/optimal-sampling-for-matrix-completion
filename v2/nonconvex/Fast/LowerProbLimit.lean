import Fast.LowerProbVariance

/-!
# Exact recovery by convergence

A trajectory is represented by the real coordinate arrays at all times.
For finite matrices their product topology gives ordinary entrywise
convergence. The limit on convergent trajectories, extended by zero
elsewhere, is a Borel function. Thus the same lower bound applies to
the infinite sequence of a randomized algorithm.
-/

open MatrixCompletion MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Fast.LowerBound

attribute [local instance] rectMatSpace rectMatSingleton

variable {n m : ℕ}

abbrev Coordinates (n m : ℕ) := Fin n → Fin m → ℝ
abbrev Path (n m : ℕ) := ℕ → Coordinates n m

/-- A randomized procedure may specify an arbitrary joint law on the
entire sequence for each observation record. -/
abbrev Procedure (n m : ℕ) :=
  Sample n m → Mat n m → ProbabilityMeasure (Path n m)

def converges (z : Path n m) : Prop :=
  ∃ x, Tendsto z atTop (𝓝 x)

def limit (z : Path n m) : Coordinates n m :=
  if converges z then limUnder atTop z else 0

theorem measurable_converges : MeasurableSet {z : Path n m | converges z} :=
  measurableSet_exists_tendsto (l := atTop) (f := fun i (z : Path n m) => z i)
    (fun i => measurable_pi_apply i)

theorem measurable_limit : Measurable (limit (n := n) (m := m)) := by
  let f (i : ℕ) (z : Path n m) := if converges z then z i else 0
  refine measurable_of_tendsto_metrizable (f := f)
    (fun i => Measurable.ite measurable_converges (measurable_pi_apply i) measurable_const)
    (tendsto_pi_nhds.mpr ?_)
  intro z
  by_cases hz : converges z
  · obtain ⟨x,hx⟩ := (show ∃ x, Tendsto z atTop (𝓝 x) from hz)
    simp only [f,limit,if_pos hz,hx.limUnder_eq]
    exact hx
  · simp only [f,limit,if_neg hz]
    exact tendsto_const_nhds

def asDecoder (A : Procedure n m) : Decoder n m :=
  fun Ω Z => (A Ω Z).map measurable_limit.aemeasurable

def pathSuccess (A : Procedure n m) (X : Mat n m) (Ω : Sample n m) : ℝ :=
  (A Ω (sampleProj Ω X) : Measure (Path n m)).real
    {z | Tendsto z atTop (𝓝 (fun i j => X i j))}

theorem measurable_path_success (X : Mat n m) :
    MeasurableSet {z : Path n m | Tendsto z atTop (𝓝 (fun i j => X i j))} :=
  measurableSet_tendsto_fun (l := atTop) (f := fun i (z : Path n m) => z i)
    (fun i => measurable_pi_apply i) measurable_const

theorem path_le (A : Procedure n m) (X : Mat n m) (Ω : Sample n m) :
    pathSuccess A X Ω ≤ success (asDecoder A) X Ω := by
  unfold success asDecoder
  rw [ProbabilityMeasure.toMeasure_map,Measure.real]
  change _ ≤ ((Measure.map limit (A Ω (sampleProj Ω X) : Measure (Path n m)))
    ({fun i j => X i j} : Set (Coordinates n m))).toReal
  rw [Measure.map_apply measurable_limit (measurableSet_singleton _)]
  refine measureReal_mono ?_
  intro z hz
  change Tendsto z atTop (𝓝 (fun i j => X i j)) at hz
  change limit z = _
  rw [limit,if_pos (show converges z from ⟨_,hz⟩),hz.limUnder_eq]

end Fast.LowerBound
