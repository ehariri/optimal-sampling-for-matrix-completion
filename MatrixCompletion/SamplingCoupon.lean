import MatrixCompletion.SamplingBridge

/-! # Recovery by observing the full mask -/

namespace MatrixCompletion.Sampling
open Finset Classical

/-- The full mask guarantees uniqueness. Bernoulli's inequality bounds the
probability of missing an entry by the expected number of missing entries. -/
private theorem recovery_full_mask {n₁ n₂ : ℕ} (M : Mat n₁ n₂) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    1 - successProbability p M ≤ (n₁ : ℝ) * n₂ * (1-p) := by
  have hfull : p^(n₁ * n₂) ≤ successProbability p M := by
    unfold successProbability eventProbability
    calc
      _ = if UniqueRecovery univ M then bernoulliWeight p (univ : Sample n₁ n₂) else 0 := by
        simp [uniqueRecovery_univ, bernoulliWeight, Entry]
      _ ≤ _ := by
        refine single_le_sum (f := fun Ω => if UniqueRecovery Ω M then bernoulliWeight p Ω else 0)
          (fun Ω _ => ?_) (mem_univ _)
        dsimp only
        split
        · exact bernoulliWeight_nonneg hp hp' _
        · exact le_rfl
  have hb := one_add_mul_le_pow (show -2 ≤ p - 1 by linarith) (n₁ * n₂)
  rw [add_sub_cancel, Nat.cast_mul] at hb
  linarith

/-- At this intensity the entire matrix is observed with high probability,
regardless of its rank or coherence. -/
theorem recovery_coupon {n₁ n₂ : ℕ} (h₁ : 0 < n₁) (h₂ : 0 < n₂)
    (M : Mat n₁ n₂) {t : ℝ} (ht : 6 * Real.log ((n₁:ℝ)+n₂) ≤ t) :
    1 - successProbability (1-Real.exp (-t)) M ≤ (1/2:ℝ)*((n₁:ℝ)+n₂)⁻¹^3 := by
  let D := (n₁ : ℝ) + n₂
  have hd : 2 ≤ D := by unfold D; exact_mod_cast (show 2 ≤ n₁+n₂ by omega)
  have hd₀ : 0 < D := by linarith
  have ht₀ : 0 ≤ t := le_trans (mul_nonneg (by norm_num)
    (Real.log_nonneg (show 1 ≤ D by linarith))) ht
  have hq : Real.exp (-t) ≤ D⁻¹^6 := by
    calc
      _ ≤ Real.exp (-((6 : ℕ) * Real.log D)) := by
        apply Real.exp_le_exp.mpr
        norm_num
        exact ht
      _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hd₀, inv_pow]
  have hN : (n₁ : ℝ) * n₂ ≤ D^2 := by
    rw [sq]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (by positivity)) (by positivity) hd₀.le
  refine (recovery_full_mask M (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    (sub_le_self 1 (Real.exp_pos _).le)).trans ?_
  rw [sub_sub_cancel]
  refine (mul_le_mul hN hq (Real.exp_pos _).le (by positivity)).trans ?_
  change D^2 * D⁻¹^6 ≤ (1/2:ℝ)*D⁻¹^3
  field_simp
  linarith

end MatrixCompletion.Sampling
