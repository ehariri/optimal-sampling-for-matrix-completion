import MatrixCompletion.RecoveryTheorem
import MatrixCompletion.SamplingCoupon
import MatrixCompletion.SamplingFixed
import MatrixCompletion.SamplingIID

/-! # Rectangular recovery for three observation models

The independent Bernoulli and fixed-subset conditions saturate at observing
every entry. The with-replacement bound is on the number of draws, even if
it exceeds the number of entries.
-/

namespace MatrixCompletion.Sampling
noncomputable section
open Online Finset

variable {n₁ n₂ r m : ℕ} {M : Mat n₁ n₂} {μ p t : ℝ}

/-- Independent Bernoulli sampling, including the full observation case. -/
theorem recovery_bernoulli (S : CompactSVD M r)
    (h₁ : 0 < n₁) (h₂ : 0 < n₂) (hr : 0 < r)
    (hμ : 1 ≤ μ) (hi : Incoherent S μ) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (rate : min 1 (274877906944*μ*r*Real.log ((n₁:ℝ)+n₂)/(min n₁ n₂ : ℕ)) ≤ p) :
    1 - ((n₁:ℝ)+n₂)⁻¹^3 ≤ successProbability p M := by
  rcases min_le_iff.mp rate with full | h
  · have eq := le_antisymm hp₁ full
    rw [eq, show successProbability 1 M = 1 from
      SampleReuse.eventProbability_one _ (uniqueRecovery_univ M)]
    exact sub_le_self _ (by positivity)
  · have h' := recovery_at_release_constants _ _ _ M S μ p h₁ h₂ hr hμ hp hp₁ hi h
    change 1 - ((n₁:ℝ)+n₂)^(-(3:ℝ)) ≤ _ at h'
    rw [Real.rpow_neg (by positivity : 0 ≤ (n₁:ℝ)+n₂)] at h'
    norm_num only [Real.rpow_ofNat, ← inv_pow] at h'
    exact h'

/-- Poisson sampling of intensity `t` per entry. When `t ≥ 1`, each centered
draw is almost always small. Its cumulants have effective scale `t/2`, which
need not be a probability. This is what removes any sparsity restriction. -/
theorem recovery_at_intensity (S : CompactSVD M r)
    (h₁ : 0 < n₁) (h₂ : 0 < n₂) (hr : 0 < r) (hμ : 1 ≤ μ) (hi : Incoherent S μ)
    (rate : 274877906944*μ*r*Real.log ((n₁:ℝ)+n₂)/(min n₁ n₂ : ℕ) ≤ t/2) :
    1 - successProbability (1 - Real.exp (-t)) M ≤ (1/2:ℝ)*((n₁:ℝ)+n₂)⁻¹^3 := by
  let D := (n₁:ℝ) + n₂
  have hd : 2 ≤ D := by dsimp [D]; exact_mod_cast (by omega : 2 ≤ n₁+n₂)
  have lg : 0 < Real.log D := Real.log_pos (by linarith)
  have ht : 0 < t := by
    have mn : (0:ℝ) < (min n₁ n₂ : ℕ) := by exact_mod_cast lt_min h₁ h₂
    have : (0:ℝ) < 274877906944*μ*r*Real.log D/(min n₁ n₂ : ℕ) := by positivity
    linarith
  have hp : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hp₁ : 1 - Real.exp (-t) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  rcases le_total t 1 with small | large
  · apply recovery_failure_at_release_constants S h₁ h₂ hr hμ hp₁ hi
    refine rate.trans ?_
    rw [Real.exp_neg]
    have key : (Real.exp t)⁻¹ ≤ 1 - t/2 := by
      apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
      nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp t)
        (show 0 ≤ 1 - t/2 by linarith)]
    linarith
  rcases le_total t (6 * Real.log D) with moderate | high
  · have half : 1/2 ≤ 1 - Real.exp (-t) := by
      have bound : (Real.exp t)⁻¹ ≤ 1/2 := by
        rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        linarith [Real.add_one_le_exp t]
      rw [Real.exp_neg]
      linarith
    exact recovery_failure_at_moment_rate S h₁ h₂ hr hμ hp hp₁ hi (a := t/2)
      ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right half lg.le],
        rate, Register.drawCumulant_abs_exp large⟩
  · exact recovery_coupon h₁ h₂ M high

private theorem scaled_count (h₁ : 0 < n₁) (h₂ : 0 < n₂) (b : ℝ) :
    b / (min n₁ n₂ : ℕ) * (Fintype.card (Entry n₁ n₂) : ℝ) =
      b * (max n₁ n₂ : ℕ) := by
  have mn : (0:ℝ) < (min n₁ n₂ : ℕ) := by exact_mod_cast lt_min h₁ h₂
  simp only [Entry, Fintype.card_prod, Fintype.card_fin, ← min_mul_max n₁ n₂, Nat.cast_mul]
  field_simp

private theorem fixed_full (M : Mat n₁ n₂) :
    fixedSuccess (n₁*n₂) (fun Ω => UniqueRecovery Ω M) = 1 := by
  have hc : (univ : Sample n₁ n₂).card = n₁*n₂ := by simp [Entry]
  rw [fixedSuccess, ← hc, powersetCard_self, card_univ, Nat.choose_self]
  simp [filter_singleton, uniqueRecovery_univ]

/-- A uniform subset of exactly `m` distinct matrix positions. -/
theorem recovery_without_replacement (S : CompactSVD M r)
    (h₁ : 0 < n₁) (h₂ : 0 < n₂) (hr : 0 < r)
    (hμ : 1 ≤ μ) (hi : Incoherent S μ) (hm : m ≤ n₁*n₂)
    (rate : min ((n₁:ℝ)*n₂)
      (549755813888*μ*r*(max n₁ n₂ : ℕ)*Real.log ((n₁:ℝ)+n₂)) ≤ m) :
    1 - ((n₁:ℝ)+n₂)⁻¹^3 ≤ fixedSuccess m (fun Ω => UniqueRecovery Ω M) := by
  rcases min_le_iff.mp rate with full | count
  · have eq : m = n₁*n₂ := le_antisymm hm (by exact_mod_cast full)
    rw [eq, fixed_full]
    exact sub_le_self _ (by positivity)
  let b := 274877906944*μ*r*Real.log ((n₁:ℝ)+n₂)
  let p := b / (min n₁ n₂ : ℕ)
  have size : m ≤ Fintype.card (Entry n₁ n₂) := by simpa [Entry] using hm
  have pos : (0:ℝ) < Fintype.card (Entry n₁ n₂) := by
    simp only [Entry, Fintype.card_prod, Fintype.card_fin]
    positivity
  have hcount : 2*p*(Fintype.card (Entry n₁ n₂) : ℝ) ≤ m := by
    rw [mul_assoc, scaled_count h₁ h₂ b]
    dsimp [b]
    linarith only [count]
  have lg := Real.log_pos (show (1:ℝ) < (n₁:ℝ)+n₂ by exact_mod_cast (by omega : 1 < n₁+n₂))
  have hp : 0 ≤ p := by dsimp [p,b]; positivity
  have hp₁ : p ≤ 1 := by
    apply le_of_mul_le_mul_right _ pos
    linarith only [hcount, (Nat.cast_le (α := ℝ)).mpr size, pos]
  have bound := fixed_failure_le (uniqueRecovery_monotone M) hp hp₁ size hcount
  rw [bernSuccess_eq_eventProbability] at bound
  have h := recovery_failure_at_release_constants S h₁ h₂ hr hμ hp₁ hi le_rfl
  unfold successProbability at h
  linarith only [h, bound]

/-- Exactly `m` independent uniform draws. Repetitions are allowed and cost
one draw each. There is no restriction on `m` relative to the ambient size. -/
theorem recovery_with_replacement (S : CompactSVD M r)
    (h₁ : 0 < n₁) (h₂ : 0 < n₂) (hr : 0 < r)
    (hμ : 1 ≤ μ) (hi : Incoherent S μ)
    (rate : 1099511627776*μ*r*(max n₁ n₂ : ℕ)*Real.log ((n₁:ℝ)+n₂) ≤ m) :
    1 - ((n₁:ℝ)+n₂)⁻¹^3 ≤ iidSuccess m (fun Ω => UniqueRecovery Ω M) := by
  haveI : NeZero n₁ := ⟨h₁.ne'⟩
  haveI : NeZero n₂ := ⟨h₂.ne'⟩
  let b := 274877906944*μ*r*Real.log ((n₁:ℝ)+n₂)
  let t := 2 * (b / (min n₁ n₂ : ℕ))
  have lg := Real.log_pos (show (1:ℝ) < (n₁:ℝ)+n₂ by exact_mod_cast (by omega : 1 < n₁+n₂))
  have ht : 0 ≤ t := by dsimp [t,b]; positivity
  have hcount : 2*t*(Fintype.card (Entry n₁ n₂) : ℝ) ≤ m := by
    dsimp [t]
    rw [mul_assoc, mul_assoc, scaled_count h₁ h₂ b]
    dsimp [b]
    linarith only [rate]
  have bound := iid_transfer (uniqueRecovery_monotone M) ht hcount
  rw [bernSuccess_eq_eventProbability] at bound
  have h := recovery_at_intensity S h₁ h₂ hr hμ hi (t := t) (by dsimp [t,b]; linarith)
  unfold successProbability at h
  linarith only [h, bound]

end
end MatrixCompletion.Sampling
