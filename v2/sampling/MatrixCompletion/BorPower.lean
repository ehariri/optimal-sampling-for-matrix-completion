import MatrixCompletion.BorShortUpper
import MatrixCompletion.BorShortLower
import MatrixCompletion.GridFloor
import MatrixCompletion.GridCore

/-! # The Borel success exponent without any chart hypotheses -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r d : ℕ} {δ b : ℝ}

/-- Compare with a product law spending half the minimum. -/
theorem bor_power_upper {c : ℝ} (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 ≤ δ) (hu : δ ≤ 1) (hc : 0 < c) (bound : BorFixed n m r d c)
    (dp : 0 < d) :
    borBudget n m r δ ^ d ≤ ((2*n*m:ℝ)^d * 2^(n*m) / c) * (1-δ) := by
  let K := borBudget n m r δ
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  obtain ⟨D⟩ := geometry hr hrm hmn
  have hz := flat_realized hn hm (D.family (Equiv.refl _))
  have top : K ≤ (n:ℝ)*m := by
    simpa only [Nat.cast_mul] using bor_le hz (bor_full n m r hd)
  have kn : 0 ≤ K := le_csInf ⟨_,bor_full _ _ _ hd⟩ fun _ ok => bor_nonneg hz ok
  rcases kn.eq_or_lt with zero|pos
  · change K^d ≤ _
    rw [← zero,zero_pow dp.ne']
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hu)
  let t := K / (2*n*m:ℝ)
  have tp : 0 < t := by unfold t; positivity
  have half : t ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [top])
  have short : (n:ℝ)*m*t < K := by
    unfold t
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [show 0 < K*n*m by positivity]
  have req : c*t^d*(1/2)^(n*m) ≤ 1-δ := by
    by_contra! lt
    apply short.not_ge
    apply bor_le hz (bound.short.bernoulli tp.le (by linarith only [half]) ?_)
    refine lt.le.trans ?_
    rw [mul_comm _ c,mul_assoc c]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by linarith only [half] : (1:ℝ)/2 ≤ 1-t) _)
      (by positivity)) hc.le
  unfold t at req
  rw [div_pow,div_pow,one_pow] at req
  change K^d ≤ _
  field_simp at req ⊢
  linarith only [req]

end
end MatrixCompletion.Nonadaptive
