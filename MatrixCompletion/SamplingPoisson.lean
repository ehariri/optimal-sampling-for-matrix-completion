import Mathlib

/-! # A comparison of fixed and Poisson sample counts

If a success probability increases with the sample count, its failure
probability at a fixed count is at most twice the Poisson average failure
probability when that count is at least twice the Poisson mean.
-/

namespace MatrixCompletion.Sampling
noncomputable section

/-- Probability of exactly `k` draws under a Poisson count of mean `x ≥ 0`. -/
def pois (x : ℝ) (k : ℕ) : ℝ := Real.exp (-x) * (x ^ k / k.factorial)

theorem pois_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ pois x k := by
  unfold pois
  positivity

theorem hasSum_pois {x : ℝ} (hx : 0 ≤ x) : HasSum (pois x) 1 := by
  simpa only [pois, ProbabilityTheory.poissonPMFReal, NNReal.coe_mk, mul_div_assoc] using
    ProbabilityTheory.poissonPMFRealSum ⟨x, hx⟩

theorem summable_pois_mul {x : ℝ} {f : ℕ → ℝ} (hx : 0 ≤ x)
    (hf₀ : ∀ k, 0 ≤ f k) (hf₁ : ∀ k, f k ≤ 1) :
    Summable (fun k => pois x k * f k) :=
  .of_nonneg_of_le (fun k => mul_nonneg (pois_nonneg hx k) (hf₀ k))
    (fun k => mul_le_of_le_one_right (pois_nonneg hx k) (hf₁ k)) (hasSum_pois hx).summable

theorem hasSum_pois_mean {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => pois x k * k) x := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  have hs := (hasSum_pois hx).mul_right x
  rw [one_mul] at hs
  refine hs.congr_fun fun k => ?_
  simp only [pois, Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_add, Nat.cast_one]
  have hk : 0 < (k : ℝ) + 1 := by positivity
  field_simp

/-- A monotone success event at a fixed count versus a Poisson mixture.
The pointwise linear bound is Markov's inequality at the first count above `m`. -/
theorem poisson_transfer {m : ℕ} {x : ℝ} {f : ℕ → ℝ}
    (hf : Monotone f) (hf₀ : ∀ k, 0 ≤ f k) (hf₁ : ∀ k, f k ≤ 1)
    (hx : 0 ≤ x) (hm : 2 * x ≤ m) :
    1 - f m ≤ 2 * (1 - ∑' k, pois x k * f k) := by
  have hs := hasSum_pois hx
  have hsuc := summable_pois_mul hx hf₀ hf₁
  let a : ℝ := m + 1
  have ha : 0 < a := by unfold a; positivity
  have linear (k : ℕ) : a * f k ≤ a * f m + k * (1 - f m) := by
    by_cases hk : k ≤ m
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hf hk) ha.le)
        (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr (hf₁ m)))
    · have hka : a ≤ k := by unfold a; exact_mod_cast Nat.lt_of_not_ge hk
      linarith [mul_le_mul_of_nonneg_right hka (sub_nonneg.mpr (hf₁ m)),
        mul_le_of_le_one_right ha.le (hf₁ k)]
  have avg : a * (∑' k, pois x k * f k) ≤ 1 * (a * f m) + x * (1 - f m) := by
    refine hasSum_le ?_ (hsuc.hasSum.mul_left a)
      ((hs.mul_right (a * f m)).add ((hasSum_pois_mean hx).mul_right (1 - f m)))
    intro k
    linarith only [mul_le_mul_of_nonneg_left (linear k) (pois_nonneg hx k)]
  have hx' : 2 * x ≤ a := by unfold a; linarith
  apply le_of_mul_le_mul_left _ ha
  linarith only [avg, mul_le_mul_of_nonneg_right hx' (sub_nonneg.mpr (hf₁ m))]


/-- The probability generating function of the Poisson count. -/
theorem hasSum_pois_pow (x y : ℝ) :
    HasSum (fun k => pois x k * y ^ k) (Real.exp (x * y - x)) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp ℝ (x * y)).mul_right (Real.exp (-x))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, ← sub_eq_add_neg] at hs
  refine hs.congr_fun fun k => ?_
  rw [pois, mul_pow]
  ring

/-- If the mean is at least twice the fixed count, the lower tail below that
count has probability at most `exp (-1)`. On this tail `exp (m - 1 - k) ≥ 1`. -/
theorem poisson_success_le_of_two_mul {m : ℕ} {x : ℝ} {f : ℕ → ℝ}
    (hf : Monotone f) (hf₀ : ∀ k, 0 ≤ f k) (hf₁ : ∀ k, f k ≤ 1)
    (hx : 0 ≤ x) (hm : 2 * (m : ℝ) ≤ x) :
    f m ≤ 2 * ∑' k, pois x k * f k := by
  have hs := hasSum_pois hx
  have hsuc := summable_pois_mul hx hf₀ hf₁
  have small : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith [Real.add_one_le_exp 1]
  have tail : Real.exp (x * Real.exp (-1) - x) * Real.exp (m - 1) ≤ 1 / 2 := by
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left small hx])).trans small
  have point (k : ℕ) :
      f m ≤ f k + Real.exp (-1) ^ k * Real.exp (m - 1) * f m := by
    by_cases hk : m ≤ k
    · exact le_add_of_le_of_nonneg (hf hk) (mul_nonneg (by positivity) (hf₀ m))
    · have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast Nat.lt_of_not_ge hk
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have h : 1 ≤ Real.exp (k * (-1) + (m - 1)) := Real.one_le_exp_iff.mpr (by linarith)
      exact le_add_of_nonneg_of_le (hf₀ k) (le_mul_of_one_le_left (hf₀ m) h)
  have avg : 1 * f m ≤ (∑' k, pois x k * f k) +
      Real.exp (x * Real.exp (-1) - x) * Real.exp (m - 1) * f m := by
    refine hasSum_le ?_ (hs.mul_right (f m)) (hsuc.hasSum.add
      (((hasSum_pois_pow x (Real.exp (-1))).mul_right (Real.exp (m - 1))).mul_right (f m)))
    intro k
    linarith only [mul_le_mul_of_nonneg_left (point k) (pois_nonneg hx k)]
  linarith only [avg, mul_le_mul_of_nonneg_right tail (hf₀ m)]

theorem poisson_success_le {m : ℕ} {x : ℝ} {f : ℕ → ℝ}
    (hf : Monotone f) (hf₀ : ∀ k, 0 ≤ f k) (hf₁ : ∀ k, f k ≤ 1)
    (hx : 0 ≤ x) (hm : 4 * (m : ℝ) ≤ x) :
    f m ≤ 2 * ∑' k, pois x k * f k :=
  poisson_success_le_of_two_mul hf hf₀ hf₁ hx (by linarith [Nat.cast_nonneg (α := ℝ) m])

end
end MatrixCompletion.Sampling
