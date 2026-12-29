import MatrixCompletion.SamplingPoisson

namespace MatrixCompletion.Nonadaptive
open Sampling

/-- Transfer a uniform fixed-count guarantee to a Poisson number of draws. -/
theorem poisson_confidence {t δ : ℝ} {k : ℕ} {f : ℕ → ℝ}
    (hf₀ : ∀ j, 0 ≤ f j) (hf₁ : ∀ j, f j ≤ 1)
    (hd : 0 < δ) (ht : 4*(k : ℝ) ≤ t) (hl : Real.log (2/δ) ≤ t/4)
    (hb : ∀ j, k ≤ j → 1 - δ/2 ≤ f j) :
    1 - δ ≤ ∑' j, pois t j * f j := by
  have ht₀ : 0 ≤ t := le_trans (by positivity) ht
  have small : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith [Real.add_one_le_exp 1]
  have tail : Real.exp (t * Real.exp (-1) - t) * Real.exp k ≤ δ / 2 := by
    rw [← Real.exp_add, ← Real.le_log_iff_exp_le (by positivity)]
    rw [show δ/2 = (2/δ)⁻¹ by simp, Real.log_inv]
    linarith only [hl,ht,mul_le_mul_of_nonneg_left small ht₀]
  have pointwise (j : ℕ) :
      1 - δ/2 ≤ f j + Real.exp (-1)^j * Real.exp k := by
    by_cases h : k ≤ j
    · exact (hb j h).trans (le_add_of_nonneg_right (by positivity))
    · have hj : (j:ℝ) ≤ k := by exact_mod_cast (le_of_not_ge h)
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have a := Real.one_le_exp_iff.mpr (by linarith : 0 ≤ (j:ℝ)*(-1)+k)
      linarith only [hd,a,hf₀ j]
  have avg : 1 * (1-δ/2) ≤ (∑' j, pois t j * f j) +
      Real.exp (t * Real.exp (-1) - t) * Real.exp k := by
    refine hasSum_le ?_ ((hasSum_pois ht₀).mul_right (1-δ/2))
      ((summable_pois_mul ht₀ hf₀ hf₁).hasSum.add
        ((hasSum_pois_pow t (Real.exp (-1))).mul_right (Real.exp k)))
    intro j
    linarith only [mul_le_mul_of_nonneg_left (pointwise j) (pois_nonneg ht₀ j)]
  linarith only [avg,tail]

end MatrixCompletion.Nonadaptive
