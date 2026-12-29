import MatrixCompletion.LevIID
import MatrixCompletion.LevModel

/-! # Guessing the signs of unobserved entries after independent draws -/

namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage

/-- Count missed positions in either order, using the one-position omission
probability for each member of the prescribed set. -/
private theorem coupon_mean {n m : ℕ} (A : Sample n m) (p : Law n m) (k : ℕ) :
    (∑ x : Fin k → Entry n m, (∏ t, p.prob (x t)) * ((A \ univ.image x).card : ℝ)) =
      ∑ e ∈ A, (1 - p.prob e)^k := by
  have miss (e : Entry n m) :
      (1 - p.prob e)^k = ∑ x : Fin k → Entry n m,
        if e ∉ univ.image x then ∏ t, p.prob (x t) else 0 := by
    simpa only [sum_singleton, disjoint_singleton_right] using
      (iid_miss k p.prob p.mass {e}).symm
  simp_rw [miss]
  rw [sum_comm (s := A)]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, ← sdiff_eq_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- With one fair guess for each missing sign, Jensen's inequality converts
the mean number of omissions into a lower bound for exact success. -/
theorem coupon_gain {n m : ℕ} (A : Sample n m) (p : Leverage.Law n m)
    (pos : 0 < A.card) (lower : ∀ e ∈ A, 1 / (A.card:ℝ) ≤ p.prob e) (k : ℕ) :
    Real.exp (-(Real.log 2) * A.card * Real.exp (-(k:ℝ)/A.card)) ≤
      ∑ x : Fin k → Entry n m, (∏ t, p.prob (x t)) * (1/(2:ℝ)^(A \ univ.image x).card) := by
  let w (x : Fin k → Entry n m) := ∏ t, p.prob (x t)
  let Z (x : Fin k → Entry n m) := ((A \ univ.image x).card : ℝ)
  have mean : ∑ x, w x * Z x ≤ A.card * Real.exp (-(k:ℝ)/A.card) := by
    unfold w Z
    rw [coupon_mean, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun e he => ?_
    have top : p.prob e ≤ 1 :=
      (single_le_sum (f := p.prob) (fun i _ => p.nonneg i) (mem_univ e)).trans p.mass.le
    calc
      _ ≤ Real.exp (-(1 / (A.card:ℝ)))^k :=
        pow_le_pow_left₀ (sub_nonneg.mpr top)
          (by linarith only [lower e he, Real.add_one_le_exp (-(1 / (A.card:ℝ)))]) k
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
  have total : ∑ x, w x = 1 := iid_total k p.prob p.mass
  have jensen := convexOn_exp.map_sum_le (p := fun x => -Real.log 2 * Z x)
    (fun x _ => show 0 ≤ w x from prod_nonneg fun _ _ => p.nonneg _) total
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at jensen
  refine le_trans (le_trans (Real.exp_le_exp.mpr ?_) jensen) (le_of_eq ?_)
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonpos_left mean (neg_nonpos.mpr (Real.log_nonneg (by norm_num)))).trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  · refine sum_congr rfl fun x _ => ?_
    unfold Z w
    rw [neg_mul, mul_comm (Real.log 2), Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ) < 2), one_div]

end MatrixCompletion.Nonadaptive
