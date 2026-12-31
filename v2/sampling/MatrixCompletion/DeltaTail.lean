import MatrixCompletion.Foundations

/-! # Paying for the small probability of avoiding all sign ambiguities -/

namespace MatrixCompletion.Nonadaptive

/-- Specialize the single-block estimate to a fixed scale, bounding the
fourth power of the miss probability to avoid fractional powers. -/
private theorem delta_block {n m r a : ℝ} {w : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hr : 0 < r) (ha : 0 ≤ a)
    (width : (w:ℝ) ≤ 2*m/r)
    (small : a ≤ min (n*m) (r*n*Real.log (r/(1/10))) / 2^10) :
    (1/10)/r ≤ (max 0 (1 - 2*(8*a/n)/m) ^ w)^4 := by
  let x := 2*(8*a/n)/m
  have x0 : 0 ≤ x := by unfold x; positivity
  have xh : x ≤ 1/2 := by
    unfold x
    rw [div_le_iff₀ hm, ← mul_div_assoc, div_le_iff₀ hn]
    linarith only [small, min_le_left (n*m) (r*n*Real.log (r/(1/10))), ha]
  have pos : 0 < 1-x := by linarith only [xh]
  have lg : -(2*x) ≤ Real.log (1-x) := by
    have inv : (1-x)⁻¹ ≤ 1+2*x := (inv_le_iff_one_le_mul₀ pos).mpr
      (by nlinarith only [mul_nonneg x0 (show 0 ≤ 1-2*x by linarith only [xh])])
    linarith only [inv,Real.one_sub_inv_le_log_of_pos pos]
  have scale : (2*m/r)*(2*x)*4 = 2^8*a/(r*n) := by
    unfold x
    field_simp
    ring
  have lim : (w:ℝ)*(2*x)*4 ≤ Real.log (r/(1/10)) := by
    have top := mul_le_mul_of_nonneg_right width (show 0 ≤ 2*x by positivity)
    refine (mul_le_mul_of_nonneg_right top (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [scale, div_le_iff₀ (by positivity)]
    linarith only [small, min_le_right (n*m) (r*n*Real.log (r/(1/10))),ha]
  change (1/10)/r ≤ (max 0 (1-x) ^ w)^4
  rw [max_eq_right pos.le]
  calc
    _ = Real.exp (-Real.log (r/(1/10))) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    _ ≤ Real.exp (↑(4:ℕ) * ((w:ℝ) * Real.log (1-x))) := by
      apply Real.exp_le_exp.mpr
      norm_num
      linarith only [lim, mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α:=ℝ) w)]
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log pos]

/-- Four factors of exp(rp/64) absorb the rank and the logarithm. -/
private theorem delta_decay {p r : ℝ} {H : ℕ} (hr : 2 ≤ r)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (many : r ≤ 8*(H:ℝ)) (miss : (1/10)/r ≤ p^4) :
    (1-p/2)^H * (80*r^2) ≤ 2^50 := by
  have rp : 0 < r := by linarith only [hr]
  have decay : (1-p/2)^H ≤ Real.exp (-(r*p/16)) := by
    calc
      _ ≤ Real.exp (-(p/2))^H := pow_le_pow_left₀ (by linarith only [hp'])
        (by linarith only [Real.add_one_le_exp (-(p/2))]) H
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,Real.exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_right many hp]
  refine (mul_le_mul_of_nonneg_right decay (by positivity : 0 ≤ 80*r^2)).trans ?_
  rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
  have fourth : (r*p/64)^4 ≤ Real.exp (r*p/16) := by
    have h : r*p/64 ≤ Real.exp (r*p/64) := by linarith only [Real.add_one_le_exp (r*p/64)]
    refine (pow_le_pow_left₀ (by positivity) h 4).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have low := mul_le_mul_of_nonneg_left ((div_le_iff₀ rp).mp miss)
    (by positivity : 0 ≤ r^3)
  have powers := pow_le_pow_right₀ (show 1 ≤ r by linarith) (by norm_num : 2 ≤ (3:ℕ))
  linarith only [low,powers,fourth,sq_nonneg r]

/-- Small masks contribute at most a constant times their cost to the success
weight times the benchmark. -/
theorem delta_tail {n m r a : ℝ} {w H : ℕ} (hn : 0 < n) (hm : 0 < m) (hr : 2 ≤ r)
    (ha : 0 ≤ a) (big : n ≤ 8*a) (width : (w:ℝ) ≤ 2*m/r) (many : r ≤ 8*(H:ℝ))
    (small : a ≤ min (n*m) (r*n*Real.log (r/(1/10))) / 2^10) :
    (1 - (max 0 (1 - 2*(8*a/n)/m))^w / 2)^H *
      min (n*m) (r*n*Real.log (r/(1/10))) ≤ 2^50 * a := by
  let p := (max 0 (1 - 2*(8*a/n)/m))^w
  have rp : 0 < r := by linarith
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := pow_le_one₀ (by positivity)
    (max_le zero_le_one (sub_le_self _ (by positivity)))
  have decay := delta_decay hr hp hp' many (delta_block hn hm rp ha width small)
  have cap : min (n*m) (r*n*Real.log (r/(1/10))) ≤ 80*r^2*a := by
    refine (min_le_right _ _).trans ?_
    have lg : Real.log (r/(1/10)) ≤ 10*r := by
      linarith only [Real.log_le_sub_one_of_pos (show 0 < r/(1/10) by positivity)]
    linarith only [mul_le_mul_of_nonneg_left lg (by positivity : 0 ≤ r*n),
      mul_le_mul_of_nonneg_left big (sq_nonneg r)]
  refine (mul_le_mul_of_nonneg_left cap (pow_nonneg (by linarith only [hp'] :
    0 ≤ 1-p/2) H)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right decay ha

end MatrixCompletion.Nonadaptive
