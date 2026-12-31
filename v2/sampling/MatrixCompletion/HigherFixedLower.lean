import MatrixCompletion.HigherFixedUpper
import MatrixCompletion.DeltaFixedExp

/-! # Inverting the fixed-mask survival bound -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
variable {n m r : ℕ} {δ b : ℝ}

/-- The exponential obstruction gives the logarithmic term, and the
positive-success lower bound controls the term proportional to rank. -/
theorem higher_fixed_of_floor (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ < 1) (h : Feasible .fixed n m r δ b)
    (floor : (↑(n*r):ℝ)/8 ≤ b) :
    higherFixedRate n m r δ / 96 ≤ b := by
  have np : 0 < n := by omega
  have rp : 0 < r := by omega
  have rr : (0:ℝ) < r := by exact_mod_cast rp
  have bp : 0 ≤ b := le_trans (by positivity) floor
  have qp := sub_pos.mpr hu
  let a := -Real.log (1-δ)
  have ap : 0 < a := neg_pos.mpr (Real.log_neg qp (sub_lt_self 1 hd))
  let R := (r:ℝ)*n
  have Rp : 0 < R := by unfold R; positivity
  rw [Nat.cast_mul,mul_comm (n:ℝ)] at floor
  change R / 8 ≤ b at floor
  unfold higherFixedRate
  rw [Nat.cast_mul,Nat.cast_mul,mul_comm (n:ℝ) (r:ℝ)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 96)).mpr
  by_cases small : 32*b ≤ (n:ℝ)*m
  · refine le_trans (min_le_right _ _) ?_
    have q := fixed_exp_all hr hrm hmn (.inl rfl) h small
    have lg := Real.log_le_log qp q
    rw [Real.log_exp] at lg
    let y := 64*b/R
    have miss : (r:ℝ)/16 * Real.exp (-y) ≤ a := by
      unfold a y R
      linarith only [lg]
    have cmp : (r:ℝ)/a ≤ 16 * Real.exp y := by
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos y)] at miss
      rw [div_le_iff₀ ap]
      linarith only [miss]
    have log16 : Real.log 16 ≤ 3 := by
      rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
      norm_num
      linarith only [Real.log_two_lt_d9]
    have ly : max 0 (Real.log ((r:ℝ)/a)) ≤ 3 + y := by
      have aux := Real.log_le_log (div_pos rr ap) cmp
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at aux
      exact max_le (by unfold y; positivity) (by linarith only [log16,aux])
    change R * (1 + max 0 (Real.log ((r:ℝ)/a))) ≤ _
    have eq : R * y = 64*b := mul_div_cancel₀ _ Rp.ne'
    linarith only [eq, floor, mul_le_mul_of_nonneg_left ly Rp.le]
  · exact (min_le_left _ _).trans (by linarith only [not_le.mp small,bp])

end
end MatrixCompletion.Nonadaptive
