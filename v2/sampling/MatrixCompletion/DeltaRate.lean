import MatrixCompletion.DeltaThin

/-! # Joint sampling at arbitrary confidence -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
variable {n m r : ℕ} {δ : ℝ}

/-- At rank at least two the logarithm remains bounded away from zero
as δ approaches one. The comparison also holds at the full-matrix cap. -/
private theorem joint_rate_compare (hr : 2 ≤ r) (hd : 0 < δ) (hu : δ < 1) :
    jointRate n m r (1/10) ≤ 16 * jointRate n m r δ := by
  have two : (2:ℝ) ≤ r := by exact_mod_cast hr
  have rp : 0 < (r:ℝ) := by linarith
  have log_le : Real.log ((r:ℝ)/(1/10)) ≤ 16 * Real.log ((r:ℝ)/δ) := by
    have le : (r:ℝ) ≤ r/δ :=
      (le_div_iff₀ hd).mpr (mul_le_of_le_one_right rp.le hu.le)
    rw [show (r:ℝ)/(1/10) = 10 * (r:ℝ) by ring, Real.log_mul (by norm_num) rp.ne']
    linarith only [Real.log_le_log rp le, Real.log_le_log (by norm_num) two,
      Real.log_two_gt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  unfold jointRate
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 16)]
  refine min_le_min (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)) ?_
  rw [mul_left_comm (16:ℝ)]
  exact mul_le_mul_of_nonneg_left log_le (Nat.cast_nonneg _)

/-- For low requested success probability, thin a constant-error design.
For higher confidence use the joint design at the requested error. -/
theorem joint_all_upper (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ < 1) :
    ∃ b, Feasible .joint n m r δ b ∧ b ≤ 2^55 * ((1-δ) * jointRate n m r δ) := by
  have pos : 0 < r := by omega
  have ne : r ≠ 1 := by omega
  rcases le_total δ (1/10) with small | large
  · obtain ⟨b,ok,bnd⟩ := mask_upper .joint pos hrm hmn hd small
    simp only [rate,if_neg ne] at bnd
    refine ⟨b,ok,bnd.trans ?_⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [small])
      (zero_le_one.trans (jointRate_one pos hrm hmn hd small))
  · obtain ⟨b,ok,bnd⟩ := mask_upper .joint pos hrm hmn (by norm_num : (0:ℝ) < 1/10) le_rfl
    simp only [rate,if_neg ne] at bnd
    have cmp : jointRate n m r (1/10) ≤ 16 * jointRate n m r δ :=
      joint_rate_compare hr hd hu
    have one := jointRate_one pos hrm hmn (by norm_num : (0:ℝ) < 1/10) le_rfl
    refine ⟨_,joint_thin ok large hu,?_⟩
    rw [div_mul_eq_mul_div, mul_left_comm (2^55:ℝ), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [bnd,cmp,one]) (sub_nonneg.mpr hu.le)

end
end MatrixCompletion.Nonadaptive
