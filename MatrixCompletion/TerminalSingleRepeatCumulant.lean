import MatrixCompletion.TerminalMoments
import Mathlib.Data.Nat.Choose.Bounds

/-! # Cumulants of the centered Bernoulli draw for physical trace contractions -/
namespace MatrixCompletion.Online.Register
open scoped BigOperators Classical
noncomputable section

def drawCumulant (p : ℝ) (n : ℕ) : ℝ :=
  drawMoment p (n+1) - ∑ i : Fin n, (n.choose i.val : ℝ) * drawCumulant p i.val * drawMoment p (n - i.val)
termination_by n

theorem drawCumulant_one {p : ℝ} (hp : 0 < p) : drawCumulant p 0 = 0 := by
  rw [drawCumulant]; simp [drawMoment]; field_simp; ring

private theorem moment_le {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) : ∀ n, |drawMoment p n| ≤ (p⁻¹)^(n-1)
  | 0 => by simp [drawMoment]
  | 1 => by simp only [drawMoment, pow_one, Nat.sub_self, pow_zero]; rw [show (1-p)*(-1)+p*((1-p)/p)=0 by field_simp; ring]; simp
  | n+2 => by
    have h₀ := sub_nonneg.mpr hp₁
    have inv1 : 1 ≤ (p⁻¹)^n := one_le_pow₀ ((one_le_inv₀ hp).mpr hp₁)
    have ratio : (1-p)/p ≤ p⁻¹ := by rw [← one_div]; gcongr; linarith
    calc |drawMoment p (n+2)| ≤ |(1-p)*(-1:ℝ)^(n+2)| + |p*((1-p)/p)^(n+2)| := abs_add_le ..
      _ = (1-p) + (1-p)*((1-p)/p)^(n+1) := by
          rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one,
            abs_of_nonneg h₀, abs_of_pos hp, abs_of_nonneg (div_nonneg h₀ hp.le), pow_succ']; field_simp
      _ ≤ p*(p⁻¹)^(n+1) + (1-p)*(p⁻¹)^(n+1) := by
          gcongr; rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]; linarith
      _ = (p⁻¹)^(n+1) := by ring

/-- The same cumulant recurrence works for any moment scale `q`, including
scales greater than one when a draw is almost surely observed. -/
private theorem drawCumulant_abs_of_moments {p q : ℝ} (hq : 0 < q)
    (h₀ : ∀ k : ℕ, |drawMoment p k| ≤ (k.factorial : ℝ) * (q⁻¹)^k)
    (h₁ : ∀ k : ℕ, |drawMoment p (k+1)| ≤ (k.factorial : ℝ) * (q⁻¹)^k)
    (n : ℕ) : |drawCumulant p n| ≤ (n.factorial : ℝ) * (2 * q⁻¹)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [drawCumulant]; apply (abs_sub _ _).trans
    have geo : (∑ i : Fin n, (2:ℝ)^i.val) = 2^n - 1 := by
      rw [Fin.sum_univ_eq_sum_range, geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]; ring
    have hsum : |∑ i : Fin n, (n.choose i.val : ℝ) * drawCumulant p i.val * drawMoment p (n - i.val)| ≤
        (n.factorial : ℝ) * (q⁻¹)^n * (2^n - 1) := by
      rw [← geo, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
      have fact : (n.choose i.val : ℝ) * i.val.factorial * (n - i.val).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial i.isLt.le
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ (n.choose i.val : ℝ) * (i.val.factorial * (2 * q⁻¹)^i.val) *
            ((n - i.val).factorial * (q⁻¹)^(n - i.val)) := by
              gcongr
              · exact ih i.val i.isLt
              · exact h₀ _
        _ = ((n.choose i.val : ℝ) * i.val.factorial * (n - i.val).factorial) *
            ((q⁻¹)^i.val * (q⁻¹)^(n - i.val)) * 2^i.val := by rw [mul_pow]; ring
        _ = _ := by rw [fact, ← pow_add, Nat.add_sub_of_le i.isLt.le]
    rw [mul_pow]; linarith [h₁ n]

theorem drawCumulant_abs {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (n : ℕ) :
    |drawCumulant p n| ≤ (n.factorial : ℝ) * (2 * p⁻¹)^n := by
  refine drawCumulant_abs_of_moments hp ?_ ?_ n
  · intro k
    have inv1 := (one_le_inv₀ hp).mpr hp₁
    exact (moment_le hp hp₁ k).trans ((pow_le_pow_right₀ inv1 (Nat.sub_le ..)).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos k)))
  · intro k
    simpa using (moment_le hp hp₁ (k+1)).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos k))

/-- At large Poisson intensities all positive moments are bounded by twice
the missing probability. Trading this exponential decay for a factorial
gain gives a cumulant estimate at the intensity scale. -/
theorem drawCumulant_abs_exp {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    |drawCumulant (1 - Real.exp (-t)) n| ≤ (n.factorial : ℝ) * (2 * (t/2)⁻¹)^n := by
  let p := 1 - Real.exp (-t)
  have ht₀ : 0 < t := by linarith
  have small : Real.exp (-t) ≤ 1/2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith [Real.add_one_le_exp t]
  have hp : 0 < p := by unfold p; linarith
  have hp₁ : p ≤ 1 := by unfold p; linarith [Real.exp_pos (-t)]
  have moment (k : ℕ) : |drawMoment p (k+1)| ≤ 2 * Real.exp (-t) := by
    have h₀ := sub_nonneg.mpr hp₁
    have hr : (1 - p)/p ≤ 1 := (div_le_one hp).mpr (by unfold p; linarith)
    calc
      _ ≤ |(1-p)*(-1:ℝ)^(k+1)| + |p*((1-p)/p)^(k+1)| := abs_add_le ..
      _ = (1-p) + (1-p)*((1-p)/p)^k := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one,
          abs_of_nonneg h₀, abs_of_pos hp, abs_of_nonneg (div_nonneg h₀ hp.le), pow_succ']
        field_simp
      _ ≤ (1-p) + (1-p) := by
        exact add_le_add le_rfl (mul_le_of_le_one_right h₀
          (pow_le_one₀ (div_nonneg h₀ hp.le) hr))
      _ = _ := by unfold p; ring
  have decay (k : ℕ) (hk : 1 ≤ k) :
      2 * Real.exp (-t) ≤ (k.factorial : ℝ) * ((t/2)⁻¹)^k := by
    have two : (2:ℝ) ≤ 2^k := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
    have tail : Real.exp (-t) ≤ (k.factorial : ℝ) * (t⁻¹)^k := by
      have h := Real.pow_div_factorial_le_exp t ht₀.le k
      rw [Real.exp_neg, inv_pow]
      field_simp at h ⊢
      linarith
    calc
      _ ≤ (2:ℝ)^k * ((k.factorial : ℝ) * (t⁻¹)^k) := by gcongr
      _ = _ := by rw [inv_div, div_eq_mul_inv, mul_pow]; ring
  refine drawCumulant_abs_of_moments (p := p) (by positivity : 0 < t/2) ?_ ?_ n
  · rintro (_|k)
    · simp [drawMoment]
    · exact (moment k).trans (decay _ (by omega))
  · rintro (_|k)
    · simpa using moment_le hp hp₁ 1
    · exact (moment (k+1)).trans (decay _ (by omega))

theorem drawMoment_cumulant (p : ℝ) (n : ℕ) :
    drawMoment p (n+1) = ∑ j : Fin (n+1), (n.choose j.val : ℝ) * drawCumulant p j.val * drawMoment p (n - j.val) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.val_last, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    show drawMoment p 0 = 1 by simp [drawMoment], mul_one]
  rw [drawCumulant.eq_1 p n]; ring

end
end MatrixCompletion.Online.Register
