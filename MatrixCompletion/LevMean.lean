import MatrixCompletion.Foundations

/-! # A lower bound on the expected number of missed supports

Jensen's inequality reduces unequal one-draw masses to their arithmetic
mean. The argument does not require the miss indicators to be independent.
-/
namespace MatrixCompletion.Leverage
open Finset

private theorem mean_power {K k : ℕ} (hp : 0 < (K:ℝ)) (q : Fin K → ℝ)
    (hq1 : ∀ i, q i ≤ 1) :
    (K:ℝ) * (1 - (∑ i, q i) / K)^k ≤ ∑ i, (1 - q i)^k := by
  have total : (∑ _i : Fin K, (K:ℝ)⁻¹) = 1 := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hp.ne']
  have j := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ : Fin K => (K:ℝ)⁻¹)
    (fun i => 1 - q i) (by intros; positivity) total (fun i _ => sub_nonneg.mpr (hq1 i)) k
  rw [← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hp.ne', ← div_eq_inv_mul,
    ← div_eq_inv_mul, le_div_iff₀ hp, mul_comm] at j
  exact j

private theorem miss_count {K k : ℕ} {R D a : ℝ} (hK : 1 ≤ (K:ℝ)) (hD : 0 < D)
    (dims : D ≤ 8*K) (limit : D ≤ 2*R) (ha : 0 ≤ a) (avg : a ≤ 4/R)
    (small : (k:ℝ) ≤ R * Real.log D / 1024) :
    (1:ℝ)/2 ≤ K * (1 - a)^k := by
  by_cases hk : k = 0
  · rw [hk, pow_zero, mul_one]
    linarith only [hK]
  have hp : 0 < R := by linarith only [hD,limit]
  have big : 8 ≤ R := by
    by_contra! lt
    have one : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have bound : Real.log D ≤ 15 := by linarith only [Real.log_le_sub_one_of_pos hD,limit,lt]
    linarith only [one,small,lt,mul_le_mul_of_nonneg_left bound hp.le]
  have half : a ≤ 1/2 := avg.trans ((div_le_iff₀ hp).mpr (by linarith only [big]))
  have pos : 0 < 1 - a := by linarith only [half]
  have lg : -(2*a) ≤ Real.log (1-a) := by
    have inv : (1-a)⁻¹ ≤ 1+2*a := (inv_le_iff_one_le_mul₀ pos).mpr
      (by nlinarith only [mul_nonneg ha (show 0 ≤ 1-2*a by linarith only [half])])
    linarith only [inv, Real.one_sub_inv_le_log_of_pos pos]
  have kl : -(Real.log D / 128) ≤ k * Real.log (1-a) := by
    have cost := mul_le_mul small avg ha ((Nat.cast_nonneg k).trans small)
    rw [show R * Real.log D / 1024 * (4/R) = Real.log D / 256 by field_simp; ring] at cost
    linarith only [cost,mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg k)]
  have kp : (0:ℝ) < K := by linarith only [hK]
  have dlog := Real.log_le_log hD dims
  rw [Real.log_mul (by norm_num) kp.ne'] at dlog
  rw [← Real.log_le_log_iff (by norm_num) (by positivity), Real.log_mul kp.ne'
    (pow_pos pos k).ne', Real.log_pow]
  linarith only [dlog,kl,Real.log_nonneg hK, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)]

/-- For independent draws, a support of mass qᵢ is missed with probability
(1 − qᵢ)^k. Under the mean mass and count bounds their sum is at least 1/2. -/
theorem expected_misses {K k n m r : ℕ} (hr : 0 < r) (hrn : r ≤ n) (hrm : r ≤ m)
    (many : max n m ≤ 4*K) (q : Fin K → ℝ) (hq : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (avg : (∑ i, q i) ≤ (K:ℝ) * (4 / ((r:ℝ) * (max n m : ℕ))))
    (small : (k:ℝ) ≤ (r:ℝ) * (max n m : ℕ) * Real.log ((n:ℝ)+m) / 1024) :
    (1:ℝ)/2 ≤ ∑ i, (1 - q i)^k := by
  have hK : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hp : (0:ℝ) < K := by linarith only [hK]
  have pos : (0:ℝ) < (n:ℝ)+m := by exact_mod_cast (show 0 < n+m by omega)
  have dims : (n:ℝ)+m ≤ 8*K := by exact_mod_cast (show n+m ≤ 8*K by omega)
  have limit : (n:ℝ)+m ≤ 2*((r:ℝ) * (max n m : ℕ)) := by
    have h : max n m ≤ r * max n m := Nat.le_mul_of_pos_left _ hr
    exact_mod_cast (show n+m ≤ 2*(r*max n m) by omega)
  refine le_trans (miss_count hK pos dims limit ?_ ?_ small) (mean_power hp q hq1)
  · exact div_nonneg (sum_nonneg (fun i _ => hq i)) hp.le
  · rw [div_le_iff₀ hp,mul_comm]
    exact avg

end MatrixCompletion.Leverage
