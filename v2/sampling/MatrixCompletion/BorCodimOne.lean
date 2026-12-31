import MatrixCompletion.DeltaOneClass
import MatrixCompletion.DeltaOneBernPlan
import MatrixCompletion.DeltaOneBern
import MatrixCompletion.Lead

/-! # The exact rank-one pointwise degree and Bernoulli leading coefficient -/

namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage Filter Topology
variable {n m : ℕ}

/-- A single observed pivot followed by guessing the unresolved signs
has strictly positive uniform success. -/
theorem rank_one_first (hm : 0 < m) (hmn : m ≤ n) : FirstPositive n m 1 1 := by
  obtain ⟨d,dp,_,first,_⟩ := bern_power one_pos hm hmn
  have low : 0 < bitSuccess (n+m-1) 1 := by
    rw [bitSuccess,if_neg one_ne_zero]
    positivity
  have up : bitSuccess (n+m-1) 1 ≤ 1 := by
    rw [bitSuccess,if_neg one_ne_zero]
    exact min_le_left _ _
  have hi : d ≤ 1 := first.2 ⟨_,sub_nonneg.mpr up,sub_lt_self _ low,
    one_count_plan .fixed hm hmn one_pos (by omega) (sub_sub_cancel _ _).le⟩
  rwa [show d = 1 by omega] at first

open private mean_gain from MatrixCompletion.DeltaOneBern in
private theorem one_value_upper (hm : 0 < m) (hmn : m ≤ n) {b : ℝ} (hb : 0 ≤ b) :
    (2:ℝ)^(n+m-1) * bernValue n m 1 b ≤ 2 * (Real.exp b - 1) := by
  obtain ⟨F⟩ := geometry (r:=1) one_pos hm hmn
  obtain ⟨_,_,_,plan⟩ := (bern_maximum n m 1 hb).1
  obtain ⟨w,hw,hi,cap,ok⟩ := plan _ (flat_realized (hm.trans_le hmn) hm (F.family 1))
  have gain := (mul_le_mul_of_nonneg_left (one_success_count hm hmn ok)
    (by positivity : 0 ≤ (2:ℝ)^(n+m-1))).trans (mean_gain hw hi _)
  rw [sub_sub_cancel] at gain
  exact gain.trans (mul_le_mul_of_nonneg_left (sub_le_sub (Real.exp_le_exp.mpr cap) le_rfl) (by norm_num))

private theorem one_value_lower (hm : 0 < m) (hmn : m ≤ n) {b : ℝ}
    (hb : 0 < b) (bu : b ≤ 1) :
    b ≤ (2:ℝ)^(n+m-2) * bernValue n m 1 b := by
  let B := (2:ℝ)^(n+m-2)
  have bp : 0 < B := by unfold B; positivity
  have q : 0 < b / B := div_pos hb bp
  have qu : b / B ≤ 1 := (div_le_one bp).mpr (bu.trans (one_le_pow₀ (by norm_num)))
  have eq : (2:ℝ)^(n+m-1) * (1-(1-b/B)) = 2*b := by
    rw [sub_sub_cancel,show n+m-1 = n+m-2+1 by omega,pow_succ]
    unfold B
    field_simp
  have ok := one_bern_small hm hmn (sub_lt_self _ q) (eq.trans_le (by linarith only [bu]))
  rw [eq,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ok
  exact (div_le_iff₀' bp).mp ((bern_maximum n m 1 hb.le).2 ⟨q.le,qu,ok⟩)

/-- The one-pivot strategy is optimal to first order. The upper bound
uses the exponential moment of the observed sign count. -/
theorem rank_one_lead (hm : 0 < m) (hmn : m ≤ n) :
    leadStar n m 1 1 = ((2:ℝ)^(n+m-2))⁻¹ := by
  obtain ⟨d,_,_,first,_,_,_,_,lim,_⟩ := bern_leading one_pos hm hmn
  have eq := IsLeast.unique first (rank_one_first hm hmn)
  subst d
  simp only [pow_one] at lim
  have slope : Tendsto (fun b : ℝ => (Real.exp b - 1)/b) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add,Real.exp_zero,smul_eq_mul,div_eq_inv_mul]
      using (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  have pos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  have bp : 0 < (2:ℝ)^(n+m-2) := by positivity
  apply le_antisymm
  · rw [← one_div,le_div_iff₀' bp]
    apply le_of_tendsto_of_tendsto (lim.const_mul _) slope
    filter_upwards [pos] with b hb
    have upper := one_value_upper hm hmn hb.le
    rw [show n+m-1 = n+m-2+1 by omega,pow_succ] at upper
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [upper]) hb.le
  · have small : ∀ᶠ b : ℝ in 𝓝[>] 0, b < 1 :=
      (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    apply ge_of_tendsto lim
    filter_upwards [pos,small] with b hb bu
    rw [inv_le_iff_one_le_mul₀ bp,mul_comm,← mul_div_assoc,one_le_div hb]
    exact one_value_lower hm hmn hb bu.le

end MatrixCompletion.Nonadaptive
