import MatrixCompletion.NAProfile

/-! # Realizing success allocations by randomized decoding -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory
open scoped ENNReal
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m : ℕ}

/-- Bounds on all finite partial sums suffice even on an uncountable output
space. The mass function places any unused probability at the zero matrix. -/
private theorem complete_atoms (f : Mat n m → ℝ) (nn : ∀ X, 0 ≤ f X)
    (cap : ∀ G : Finset (Mat n m), ∑ X ∈ G, f X ≤ 1) :
    ∃ P : ProbabilityMeasure (Mat n m), ∀ X, f X ≤ (P : Measure (Mat n m)).real {X} := by
  let g := fun X => ENNReal.ofReal (f X)
  have bound : ∑' X, g X ≤ 1 := by
    apply ENNReal.summable.tsum_le_of_sum_le
    intro G
    simpa only [g, ENNReal.ofReal_sum_of_nonneg (fun X _ => nn X), ENNReal.ofReal_one]
      using ENNReal.ofReal_le_ofReal (cap G)
  let p := fun X => g X + if X = 0 then 1 - ∑' Z, g Z else 0
  have total : ∑' X, p X = 1 := by
    unfold p
    rw [ENNReal.tsum_add, tsum_ite_eq, add_comm, tsub_add_cancel_of_le bound]
  let Q : PMF (Mat n m) := ⟨p, total ▸ ENNReal.summable.hasSum⟩
  refine ⟨⟨Q.toMeasure, inferInstance⟩, fun X => ?_⟩
  change f X ≤ (Q.toMeasure {X}).toReal
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hx : g X ≤ Q X := le_add_right le_rfl
  exact (ENNReal.toReal_ofReal (nn X)).symm.le.trans (ENNReal.toReal_mono (Q.apply_ne_top X) hx)

/-- Normalize the allocated masses separately on each observation fiber.
Masks of law zero have zero allocations and admit an arbitrary decoder. -/
theorem cut_mask_decoder {n m r : ℕ} {z : Scores n m} {δ : ℝ} {w : Weight n m}
    (hw : IsLaw w) (a : Mat n m → Sample n m → ℝ) (nn : ∀ X Ω, 0 ≤ a X Ω)
    (success : ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z → 1-δ ≤ ∑ Ω, a X Ω)
    (cap : ∀ (Ω : Sample n m) (Y : Mat n m) (G : Finset (Mat n m)),
      (∀ X ∈ G, sampleProj Ω X = Y) → ∑ X ∈ G, a X Ω ≤ w Ω) :
    ∃ A : RectDecoder (Sample n m) n m, ∀ X : Mat n m, ∀ S : CompactSVD X r,
      scores S = z → maskRisk w A X ≤ δ := by
  have fiber (Ω : Sample n m) (Y : Mat n m) :
      ∃ P : ProbabilityMeasure (Mat n m), ∀ X, sampleProj Ω X = Y →
        a X Ω ≤ w Ω * (P : Measure (Mat n m)).real {X} := by
    rcases (hw.1 Ω).eq_or_lt with h|h
    · refine ⟨⟨Measure.dirac 0, inferInstance⟩, fun X hx => ?_⟩
      rw [← h, zero_mul]
      simpa [← h] using cap Ω Y {X} (by simpa using hx)
    let f := fun X => if sampleProj Ω X = Y then a X Ω / w Ω else 0
    have pos (X) : 0 ≤ f X := by
      unfold f
      exact ite_nonneg (div_nonneg (nn X Ω) h.le) le_rfl
    have budget (G : Finset (Mat n m)) : ∑ X ∈ G, f X ≤ 1 := by
      unfold f
      rw [← sum_filter, ← sum_div, div_le_one h]
      exact cap Ω Y _ fun _ hX => (mem_filter.mp hX).2
    obtain ⟨P, cover⟩ := complete_atoms f pos budget
    refine ⟨P, fun X hx => (div_le_iff₀' h).mp ?_⟩
    simpa [f, hx] using cover X
  choose A cover using fiber
  refine ⟨A,fun X S hz => ?_⟩
  unfold maskRisk rectRecordRisk
  simp only [id_eq, mul_sub, mul_one, sum_sub_distrib, hw.2]
  exact sub_le_comm.mpr ((success X S hz).trans (sum_le_sum fun Ω _ => cover Ω _ X rfl))

end
end MatrixCompletion.Nonadaptive
