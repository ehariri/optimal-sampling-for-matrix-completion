import MatrixCompletion.DeltaBase

/-! # Uniform decoding from finite lists of compatible matrices -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m : ℕ}

private def listLaw (T : Finset (Mat n m)) : ProbabilityMeasure (Mat n m) :=
  if h : T.Nonempty then ⟨(PMF.uniformOfFinset T h).toMeasure, inferInstance⟩
  else ⟨Measure.dirac 0, inferInstance⟩

private theorem listLaw_mass {T : Finset (Mat n m)} {X : Mat n m} (h : X ∈ T) :
    (listLaw T : Measure (Mat n m)).real {X} = 1 / (T.card : ℝ) := by
  have ht : T.Nonempty := ⟨X,h⟩
  rw [listLaw, dif_pos ht, measureReal_def]
  change ((PMF.uniformOfFinset T ht).toMeasure {X}).toReal = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFinset_apply_of_mem ht h, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- A list of at most `B` matrices covering each observation fiber yields
a decoder with success probability at least `1/B` for every input. -/
theorem list_solves {r B : ℕ} {δ : ℝ} {z : Scores n m}
    (Ω : Sample n m) (hB : 0 < B) (hq : 1 - δ ≤ 1 / (B : ℝ))
    (h : ∀ Y : Mat n m, ∃ T : Finset (Mat n m), T.card ≤ B ∧
      ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z → sampleProj Ω X = Y → X ∈ T) :
    Solves r δ z (point Ω) := by
  choose T card mem using h
  refine mask_solves (point_law Ω) (fun _ Y => listLaw (T Y)) fun X S hz => ?_
  have hx := mem _ X S hz rfl
  have pos : 0 < ((T (sampleProj Ω X)).card : ℝ) :=
    by exact_mod_cast card_pos.mpr (show (T (sampleProj Ω X)).Nonempty from ⟨X,hx⟩)
  unfold maskRisk rectRecordRisk
  rw [sum_eq_single Ω]
  · simp only [point, if_true, id_eq, one_mul, listLaw_mass hx]
    apply sub_le_comm.mpr
    refine hq.trans ((div_le_div_iff₀ (by positivity) pos).mpr ?_)
    rw [one_mul, one_mul]
    exact_mod_cast card _
  · intro U _ hne
    simp [point, hne]
  · simp

end
end MatrixCompletion.Nonadaptive
