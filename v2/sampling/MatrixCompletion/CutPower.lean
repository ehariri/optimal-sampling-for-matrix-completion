import MatrixCompletion.CutMinimum
import MatrixCompletion.CutDegree
import MatrixCompletion.CutLower
import MatrixCompletion.CutUpper

/-! # The exact Bernoulli threshold and its power at small success

The exponent applies to the original pointwise decision rules. All
dimensions are fixed in the power comparison. The numerator in the lower
bound is the factorial of the projection degree.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage
variable {n m r d : ℕ} {δ b c : ℝ}

/-- An infimum comparison is equivalent to the finite tests, even at equality. -/
theorem bern_threshold (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    budget .bernoulli n m r δ ≤ b ↔ BernCuts n m r δ b := by
  have h := bern_minimum hr hrm hmn hd hu
  refine ⟨fun le => ?_,fun ok => h.2 ((bern_iff_cuts hu).mpr ok)⟩
  intro z hz F hF
  obtain ⟨p,hp,up,cost,pass⟩ := (bern_iff_cuts hu).mp h.1 z hz F hF
  exact ⟨p,hp,up,cost.trans le,pass⟩

/-- Compare with a product law spending half the minimum. -/
theorem bern_power_upper (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 ≤ δ) (hu : δ ≤ 1) (hc : 0 < c) (bound : ProjectionBound n m r d c)
    (dp : 0 < d) :
    budget .bernoulli n m r δ ^ d ≤ ((2*n*m:ℝ)^d * 2^(n*m) / c) * (1-δ) := by
  let K := budget .bernoulli n m r δ
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  have minK := bern_minimum hr hrm hmn hd hu
  have top : K ≤ (n:ℝ)*m := by
    simpa only [Nat.cast_mul] using minK.2 (full_feasible .bernoulli hn hm r hd)
  obtain ⟨D⟩ := geometry hr hrm hmn
  have hz := flat_realized hn hm (D.family (Equiv.refl _))
  obtain ⟨p,hp,_,cost,_⟩ := (bern_iff_cuts hu).mp minK.1 _ hz ∅ (by simp [InProfile])
  have kn : 0 ≤ K := (sum_nonneg fun e _ => hp e).trans cost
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
    have fail := bern_power_test bound tp.le (by linarith only [half] : t ≤ 1)
      (lt.le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by linarith only [half] : (1:ℝ)/2 ≤ 1-t) _)
        (by positivity)))
    exact short.not_ge ((bern_threshold hr hrm hmn hd hu).mpr fail)
  unfold t at req
  rw [div_pow,div_pow,one_pow] at req
  change K^d ≤ _
  field_simp at req ⊢
  linarith only [req]

end
end MatrixCompletion.Nonadaptive
