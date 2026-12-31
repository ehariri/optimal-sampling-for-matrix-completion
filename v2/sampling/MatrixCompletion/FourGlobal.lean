import MatrixCompletion.FourGlobalBase

/-! # The all-profile criterion for the first positive fixed size -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Finset Leverage Projective Four

/-- Four entries fail exactly when the same finite family compresses
both complete projective columns and every 2+2 observation. A single
positive lower bound must work across all profiles. -/
theorem four_global_test :
    (¬ ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ Feasible .fixed 4 2 2 δ (4:ℕ)) ↔ GlobalSparse := by
  rw [fixed_positive_projective (by decide : 4 ≤ 4*2)]
  exact ⟨sparse_of_failure,GlobalSparse.no_bound⟩

/-- The 38 images decide the two possible values for both shapes.
They refer only to real four-by-two matrices, even for the criterion
on four-by-three targets. -/
theorem four_global_degree {d e : ℕ} (small : FirstPositive 4 2 2 d)
    (large : FirstPositive 4 3 2 e) :
    (d = 5 ↔ GlobalSparse) ∧ (e = 5 ↔ GlobalSparse) ∧
    (d = 4 ↔ ¬ GlobalSparse) ∧ (e = 4 ↔ ¬ GlobalSparse) := by
  have same := projective_padding (by decide) (by decide) small large
  have sizes := pointwise_two (by decide) (by decide) small
  have main : d = 5 ↔ GlobalSparse := by
    rw [← four_global_test]
    constructor
    · intro big four
      have h : d ≤ 4 := small.2 four
      omega
    · intro no
      have ne : d ≠ 4 := by rintro rfl; exact no small.1
      omega
  have other : d = 4 ↔ ¬ GlobalSparse := by rw [← main]; omega
  exact ⟨main,same ▸ main,other,same ▸ other⟩

/-- Equivalences phrased with the thresholds themselves. -/
theorem four_global_iff :
    (FirstPositive 4 2 2 5 ↔ GlobalSparse) ∧ (FirstPositive 4 3 2 5 ↔ GlobalSparse) ∧
    (FirstPositive 4 2 2 4 ↔ ¬ GlobalSparse) ∧ (FirstPositive 4 3 2 4 ↔ ¬ GlobalSparse) := by
  obtain ⟨d,_,_,sd,_⟩ := bern_power (n:=4) (m:=2) (r:=2) (by decide) (by decide) (by decide)
  obtain ⟨e,_,_,se,_⟩ := bern_power (n:=4) (m:=3) (r:=2) (by decide) (by decide) (by decide)
  have hd (a : ℕ) : FirstPositive 4 2 2 a ↔ d = a :=
    ⟨fun h => IsLeast.unique sd h,fun h => h ▸ sd⟩
  have he (a : ℕ) : FirstPositive 4 3 2 a ↔ e = a :=
    ⟨fun h => IsLeast.unique se h,fun h => h ▸ se⟩
  rw [hd,he,hd,he]
  exact four_global_degree sd se

end
end MatrixCompletion.Nonadaptive
