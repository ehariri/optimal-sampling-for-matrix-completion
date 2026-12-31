import Fast.Numerics

/-!
# Numerical tolerances at the stated exponents

The fixed scalar Lipschitz constants can be absorbed into n. The
operator Lipschitz bound L can also include conversion of a Frobenius
norm bound to an operator norm bound. Neither constant is a matrix
condition number.
-/

open scoped InnerProduct
open ContinuousLinearMap Fast.Recovery
noncomputable section
namespace Fast.Numerics

variable {n : ℕ} {η κ L K m : ℝ}

private theorem root_le {N : ℝ} (hn : 1 ≤ N) : Real.sqrt N ≤ N := by
  have hp : 0 ≤ N := by linarith only [hn]
  apply le_of_sq_le_sq _ hp
  rw [Real.sq_sqrt hp]
  simpa using pow_le_pow_right₀ hn (by decide : 1 ≤ 2)

private theorem core_bound {N ζ : ℝ}
    (hn : 1 ≤ N) (hz : 0 ≤ ζ) (hk : 0 ≤ κ) (hk' : κ ≤ N) :
    1/2 * (Real.sqrt N * (κ * ζ + ζ)) + 80 * ζ ≤ 81 * N^2 * ζ := by
  have hp : 0 ≤ N := by linarith only [hn]
  have he : κ * ζ + ζ ≤ 2 * N * ζ := by
    linarith only [mul_le_mul_of_nonneg_right hk' hz, mul_le_mul_of_nonneg_right hn hz]
  have hf : 1 ≤ N^2 := one_le_pow₀ hn
  linarith only [mul_le_mul (root_le hn) he (by positivity) hp, mul_le_mul_of_nonneg_right hf hz]

/-- Converts the small-core operator error to the claimed Frobenius
accuracy, including the inverse-Gram diagonalization and scalar errors. -/
theorem core_precision (hn : 4 ≤ (n:ℝ)) (hk : 0 ≤ κ) (hk' : κ ≤ n) :
    Real.sqrt n * (1/2 * (Real.sqrt n * (κ * (1 / (n:ℝ)^100) + 1 / (n:ℝ)^100)) +
      80 * (1 / (n:ℝ)^100)) ≤ 1 / (n:ℝ)^90 := by
  have hu : 1 ≤ (n:ℝ) := by linarith only [hn]
  have hp : 0 < (n:ℝ) := by linarith only [hn]
  refine (mul_le_mul (root_le hu) (core_bound hu (by positivity) hk hk')
    (by positivity) hp.le).trans ?_
  field_simp
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hn 7]

theorem response_precision (hn : 4 ≤ (n:ℝ)) (hk : 0 ≤ κ) (hk' : κ ≤ n)
    (hl : L ≤ (n:ℝ)^2) :
    Real.sqrt n * error n (1 / (n:ℝ)^100) κ L (1 / (n:ℝ)^60) ≤ 1 / (n:ℝ)^50 := by
  have hu : 1 ≤ (n:ℝ) := by linarith only [hn]
  have hp : 0 < (n:ℝ) := by linarith only [hn]
  rw [error, mul_add]
  refine (add_le_add (core_precision hn hk hk')
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl
      (show 0 ≤ 2 * (1 / (n:ℝ)^60) by positivity)) (Real.sqrt_nonneg _))).trans ?_
  have hc : 1/(n:ℝ)^90 ≤ 1/(n:ℝ)^60 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hu (by decide : 60 ≤ 90))
  refine (add_le_add hc (mul_le_mul_of_nonneg_right (root_le hu) (by positivity))).trans ?_
  have h₁ : 1 ≤ (n:ℝ)^3 := one_le_pow₀ hu
  have h₂ : 3 ≤ (n:ℝ)^7 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hn 7]
  field_simp
  linarith only [h₁, mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (n:ℝ)^3)]

theorem leakage_precision {N : ℝ} (hn : 4 ≤ N) :
    1/N^100 ≤ 1/200 ∧
    16 * (1/N^60) + 23 * (1/N^100) ≤ 17 * (1/N^60) ∧
    17 * (1/N^60) ≤ 1/N^18 ∧ 1/N^18 ≤ 1/200 := by
  have hu : 1 ≤ N := by linarith only [hn]
  have hp : 0 < N := by linarith only [hn]
  have h₁ : 200 ≤ N^18 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hn 18]
  have h₂ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 200) h₁
  refine ⟨(one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hu (by decide : 18 ≤ 100))).trans h₂, ?_, ?_, h₂⟩
  · field_simp
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hn 40]
  · field_simp
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hn 42]

/-- Assemble the tolerances with the 17η bound from the comparison
power sums and room for perturbations on each side. -/
def paper_tolerances {w : Entry n → ℝ}
    (hn : 4 ≤ (n:ℝ)) (hK : 1 ≤ K) (hK' : K ≤ n)
    (hw : ∀ i, |w i| ≤ K) (hm : 1 ≤ K*m)
    (he : 1 / (n:ℝ)^17 ≤ η) (hk : 0 ≤ κ) (hk' : κ ≤ n)
    (hl : L ≤ (n:ℝ)^2) :
    Tolerances n w m (25*η) (1/(n:ℝ)^20) := by
  have hu : 1 ≤ (n:ℝ) := by linarith only [hn]
  have hp : 0 < (n:ℝ) := by linarith only [hn]
  have hpK : 0 < K := by linarith only [hK]
  have hη : 0 ≤ η := (by positivity : 0 ≤ 1 / (n:ℝ)^17).trans he
  have hs := leakage_precision hn
  have h₁ := hs.1
  have h₂ := hs.2.1
  have h₃ := hs.2.2.1
  have h₄ := hs.2.2.2
  refine ⟨K, 17*η, 1/(n:ℝ)^18, 1/(n:ℝ)^60, 1/(n:ℝ)^100, κ, L,
    hK, hw, hm, ?_, h₁, ?_, ?_, ?_⟩
  · apply nonneg_of_mul_nonneg_right (by linarith only [hm] : 0 ≤ K*m) hpK
  · linarith only [h₂, h₃, h₄]
  · have hd : K * (1/(n:ℝ)^18) ≤ η :=
      (mul_le_mul_of_nonneg_right hK' (by positivity : 0 ≤ 1/(n:ℝ)^18)).trans
        ((show (n:ℝ) * (1/(n:ℝ)^18) = 1/(n:ℝ)^17 by field_simp).le.trans he)
    linarith only [hη, hd, mul_le_mul_of_nonneg_left (h₂.trans h₃) hpK.le]
  · refine (response_precision hn hk hk' hl).trans ?_
    rw [div_pow, one_pow, ← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hu (by decide : 40 ≤ 50))

end Fast.Numerics
