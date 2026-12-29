import MatrixCompletion.DeltaOne
import MatrixCompletion.NACharacterization

/-! # Rank-one converse for independent inclusions at every positive success level

Each observed entry allows at most two sign values. Subtracting the
empty-mask contribution keeps the estimate meaningful at low success.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset

variable {n m : ℕ} {w : Weight n m}

private theorem count_moment (hi : Independent w) :
    (∑ Ω, w Ω * (2:ℝ)^Ω.card) ≤ Real.exp (cost w) := by
  obtain ⟨p,lo,upper,rfl⟩ := independent_iff.mp hi
  have eq : (∑ Ω, bern p Ω * (2:ℝ)^Ω.card) = ∏ e, (p e * 2 + (1 - p e)) := by
    rw [Fintype.prod_add (fun e => p e * 2) (fun e => 1 - p e)]
    refine sum_congr rfl fun Ω _ => ?_
    rw [bern,prod_mul_distrib,prod_const]
    ring
  rw [eq,bern_cost,Real.exp_sum]
  refine prod_le_prod (fun e _ => add_nonneg (mul_nonneg (lo e) (by norm_num))
    (sub_nonneg.mpr (upper e))) fun e _ => ?_
  linarith only [Real.add_one_le_exp (p e)]

private theorem bit_gain (h k : ℕ) : (2:ℝ)^h * bitSuccess h k ≤ 2*(2^k - 1) := by
  by_cases hk : k = 0
  · simp [bitSuccess,hk]
  rw [bitSuccess,if_neg hk]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0 ≤ (2:ℝ)^h)).trans ?_
  rw [mul_div_cancel₀ _ (by positivity)]
  have two : (2:ℝ) ≤ 2^k := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ k)
  linarith only [two]

private theorem mean_gain (hw : IsLaw w) (hi : Independent w) (h : ℕ) :
    (2:ℝ)^h * (∑ Ω, w Ω * bitSuccess h Ω.card) ≤ 2 * (Real.exp (cost w) - 1) := by
  calc
    _ ≤ ∑ Ω, 2 * (w Ω * 2^Ω.card - w Ω) := by
      rw [mul_sum]
      refine sum_le_sum fun Ω _ => ?_
      linarith only [mul_le_mul_of_nonneg_left (bit_gain h Ω.card) (hw.1 Ω)]
    _ ≤ _ := by
      rw [← mul_sum, sum_sub_distrib, hw.2]
      linarith only [count_moment hi]

/-- Independent entry inclusion requires a logarithmic budget in the
number of distinguishable sign patterns times the target success. -/
theorem one_bern_lower {n m : ℕ} {δ b : ℝ} (hm : 0 < m) (hmn : m ≤ n) (hu : δ < 1)
    (h : Feasible .bernoulli n m 1 δ b) :
    Real.log (1 + (2:ℝ)^(n+m-1)*(1-δ)) / 2 ≤ b := by
  obtain ⟨F⟩ := geometry (r:=1) one_pos hm hmn
  obtain ⟨_,plan⟩ := h
  obtain ⟨w,hw,hi,cap,ok⟩ := plan _ (flat_realized (hm.trans_le hmn) hm (F.family 1))
  have gain := (mul_le_mul_of_nonneg_left (one_success_count hm hmn ok)
    (by positivity : 0 ≤ (2:ℝ)^(n+m-1))).trans (mean_gain hw hi _)
  have bound : 1 + (2:ℝ)^(n+m-1)*(1-δ) ≤ Real.exp (b+b) := by
    rw [Real.exp_add]
    linarith only [gain,Real.exp_le_exp.mpr cap,sq_nonneg (Real.exp b-1)]
  have pos := sub_pos.mpr hu
  have lg := Real.log_le_log (by positivity) bound
  rw [Real.log_exp] at lg
  linarith only [lg]

end
end MatrixCompletion.Nonadaptive
