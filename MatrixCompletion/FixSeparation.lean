import MatrixCompletion.FixClassification

/-! # Three different prices for the same rank-one recovery problem -/
namespace MatrixCompletion.Nonadaptive
noncomputable section

/-- With no effective restrictions on the scores and success 1/n,
the expected budget is n while every fixed count costs order n √n.
Compare with the full-observation deterministic cost in `fix_full_det`. -/
theorem fix_separation {n : ℕ} (hn : 2 ≤ n) :
    let err := 1-1/(n:ℝ)
    blindBudget .joint n n 1 n err = (n:ℝ) ∧
    envelopeBudget .joint n n 1 n err = (n:ℝ) ∧
    (n:ℝ)*Real.sqrt n / 4 ≤ blindBudget .fixed n n 1 n err ∧
    blindBudget .fixed n n 1 n err ≤ envelopeBudget .fixed n n 1 n err ∧
    envelopeBudget .fixed n n 1 n err ≤ 18 * ((n:ℝ)*Real.sqrt n) := by
  intro err
  have hp : 0 < n := by omega
  have two : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ha : (1:ℝ) < n := by linarith only [two]
  have hd : 1/10 ≤ err := by
    unfold err
    linarith only [one_div_le_one_div_of_le (by norm_num) two]
  have hu : err < 1 := sub_lt_self _ (by positivity)
  have eq : 1-err = 1/(n:ℝ) := sub_sub_cancel _ _
  have paid : 1/(n:ℝ) * n = 1 := one_div_mul_cancel (by positivity)
  have rate : fixRate n n n err = (n:ℝ)*Real.sqrt n := by
    have low : (n:ℝ) ≤ (n:ℝ)*Real.sqrt n :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr ha.le)
    simp only [fixRate,min_self,eq,← mul_assoc,paid,one_mul]
    rw [show (n:ℝ)*n*n = (n:ℝ)^2*n by ring,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Nat.cast_nonneg _),max_eq_right low,max_eq_right low]
  have avg := imp_saturated hp le_rfl (le_refl (n:ℝ)) (by linarith only [hd] : 0 < err) hu
  have fixed := fix_low hp le_rfl ha hd hu
  rw [eq,paid,one_mul] at avg
  rw [rate] at fixed
  exact ⟨avg.1,avg.2,fixed⟩

end
end MatrixCompletion.Nonadaptive
