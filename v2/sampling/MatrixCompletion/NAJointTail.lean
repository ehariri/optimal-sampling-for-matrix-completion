import MatrixCompletion.Foundations

/-! # Confidence estimates for the random column permutation -/

namespace MatrixCompletion.Nonadaptive

/-- A lower bound on the conditional probability of missing one block.
Taking the sixteenth power avoids fractional powers in the confidence bound. -/
private theorem single_block {a n m r ρ δ : ℝ} {w : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hr : 0 < r) (hρ : 0 < ρ) (ha : 0 ≤ a) (hd : 0 < δ)
    (width : (w:ℝ) ≤ 2*m/ρ) (small : a ≤ min (n*m) (ρ*n*Real.log (r/δ)) / 2^10) :
    δ/r ≤ (max 0 (1 - 2*(8*a/n)/m) ^ w)^16 := by
  let x := 2*(8*a/n)/m
  have x0 : 0 ≤ x := by unfold x; positivity
  have xh : x ≤ 1/2 := by
    unfold x
    rw [div_le_iff₀ hm, ← mul_div_assoc, div_le_iff₀ hn]
    linarith only [small, min_le_left (n*m) (ρ*n*Real.log (r/δ)), ha]
  have pos : 0 < 1-x := by linarith only [xh]
  have lg : -(2*x) ≤ Real.log (1-x) := by
    have inv : (1-x)⁻¹ ≤ 1+2*x := (inv_le_iff_one_le_mul₀ pos).mpr
      (by nlinarith only [mul_nonneg x0 (show 0 ≤ 1-2*x by linarith only [xh])])
    linarith only [inv,Real.one_sub_inv_le_log_of_pos pos]
  have scale : (2*m/ρ)*(2*x)*16 = 2^10*a/(ρ*n) := by
    unfold x
    field_simp
    ring
  have lim : (w:ℝ)*(2*x)*16 ≤ Real.log (r/δ) := by
    have top := mul_le_mul_of_nonneg_right width (show 0 ≤ 2*x by positivity)
    refine (mul_le_mul_of_nonneg_right top (by norm_num : (0:ℝ) ≤ 16)).trans ?_
    rw [scale, div_le_iff₀ (by positivity)]
    linarith only [small, min_le_right (n*m) (ρ*n*Real.log (r/δ))]
  change δ/r ≤ (max 0 (1-x) ^ w)^16
  rw [max_eq_right pos.le]
  calc
    _ = Real.exp (-Real.log (r/δ)) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    _ ≤ Real.exp (↑(16:ℕ) * ((w:ℝ) * Real.log (1-x))) := by
      apply Real.exp_le_exp.mpr
      norm_num
      linarith only [lim, mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α:=ℝ) w)]
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log pos]

/-- At least r/8 blocks, and always at least one block, turn the single-block
estimate into a failure probability large enough for Markov and sign pairing. -/
private theorem many_blocks {r δ p : ℝ} {k : ℕ}
    (hr : 0 < r) (hd : 0 < δ) (hd' : δ ≤ 1/10) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (k1 : 1 ≤ k) (many : r ≤ 8*k) (miss : δ/r ≤ p^16) :
    (1-p)^k ≤ 1-7*δ/2 := by
  have low : 7*δ ≤ (k:ℝ)*p := by
    apply le_of_pow_le_pow_left₀ (n:=16) (by norm_num) (by positivity)
    have small : (7*δ)^16 ≤ δ/8 := by
      have ub := pow_le_pow_left₀ (show 0 ≤ 7*δ by positivity)
        (show 7*δ ≤ 7/10 by linarith only [hd']) 15
      rw [show (16:ℕ) = 15+1 from rfl, pow_succ]
      linarith only [mul_le_mul_of_nonneg_right ub hd.le,hd]
    have kp : (1:ℝ) ≤ k := by exact_mod_cast k1
    have kpow : (k:ℝ) ≤ (k:ℝ)^16 := by
      simpa only [pow_one] using pow_le_pow_right₀ kp (by norm_num : 1 ≤ (16:ℕ))
    have large : r ≤ 8*(k:ℝ)^16 := by linarith only [many,kpow]
    have bot := (div_le_iff₀ hr).mp miss
    rw [mul_pow]
    linarith only [small,bot,mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ p^16)]
  calc
    _ ≤ Real.exp (-p)^k := pow_le_pow_left₀ (sub_nonneg.mpr hp')
      (by linarith only [Real.add_one_le_exp (-p)]) k
    _ ≤ Real.exp (-(7*δ)) := by
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      linarith only [low]
    _ ≤ _ := by
      rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have pos : 0 ≤ 1 - 7*δ/2 := by linarith only [hd']
      nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (7*δ)) pos,
        mul_nonneg hd.le (show 0 ≤ 1-7*δ by linarith only [hd'])]

theorem joint_tail {a n m r ρ δ : ℝ} {w k : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hr : 0 < r) (hρ : 0 < ρ) (ha : 0 ≤ a)
    (hd : 0 < δ) (hd' : δ ≤ 1/10) (width : (w:ℝ) ≤ 2*m/ρ)
    (k1 : 1 ≤ k) (many : r ≤ 8*k)
    (small : a ≤ min (n*m) (ρ*n*Real.log (r/δ)) / 2^10) :
    (1 - (max 0 (1 - 2*(8*a/n)/m))^w)^k ≤ 1-7*δ/2 := by
  have hp := single_block hn hm hr hρ ha hd width small
  refine many_blocks hr hd hd' (by positivity) ?_ k1 many hp
  exact pow_le_one₀ (by positivity) (max_le zero_le_one (sub_le_self _ (by positivity)))

end MatrixCompletion.Nonadaptive
