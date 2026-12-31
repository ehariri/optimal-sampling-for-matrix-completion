import MatrixCompletion.BorModel

/-! # Uniform guesses from measurable lists -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] rectMatSpace rectMatSingleton

/-- A uniform guess from N measurable branches is a Markov kernel.
Unused slots may repeat any measurable fallback value. -/
theorem bor_list_rule {n m N : ℕ} (hN : 0 < N)
    (L : Fin N → Mat n m → Mat n m) (hL : ∀ i, Measurable (L i)) :
    ∃ A : BorRule n m, ∀ (Ω : Sample n m) (X : Mat n m),
      (∃ i, L i (sampleProj Ω X) = X) → 1 / (N:ℝ) ≤ A.success Ω X := by
  let μ := fun Y => (N:ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (L i Y)
  have measurable : Measurable μ := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply]
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
      (Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp (hL i)))
  have total (Y) : IsProbabilityMeasure (μ Y) := by
    refine ⟨?_⟩
    simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply,
      measure_univ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  let A : BorRule n m := ⟨⟨μ, measurable⟩, ⟨total⟩⟩
  refine ⟨A, fun Ω X hx => ?_⟩
  obtain ⟨i, hit⟩ := hx
  let Y := sampleProj Ω X
  have atom : (N:ℝ≥0∞)⁻¹ ≤ μ Y {X} := by
    dsimp only [μ]
    rw [Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply]
    refine le_mul_of_one_le_right (by positivity) (le_trans ?_
      (single_le_sum_of_canonicallyOrdered (mem_univ i)))
    simp [Y, hit]
  haveI := total Y
  simpa only [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div] using
    ENNReal.toReal_mono (measure_ne_top (μ Y) _) atom

end
end MatrixCompletion.Nonadaptive
