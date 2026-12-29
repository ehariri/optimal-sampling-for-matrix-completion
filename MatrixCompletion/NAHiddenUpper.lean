import MatrixCompletion.NAAmplify
import MatrixCompletion.SamplingRecovery

/-! # Uniform sampling without a leverage oracle

The law stays uniform throughout. If μr exceeds the short dimension,
coupon coverage supplies the upper bound without narrowing the matrix class.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Sampling

variable {n m r k : ℕ} {μ δ : ℝ} {X : Mat n m}

def uniformLaw (hn : 0 < n) (hm : 0 < m) : Law n m where
  prob := fun _ => 1 / (↑(n*m) : ℝ)
  nonneg := fun _ => by positivity
  mass := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    simp only [Entry,Fintype.card_prod,Fintype.card_fin]
    field_simp

/-- The constant-weight record law agrees with the usual uniform tuple count. -/
theorem uniform_iid_eq (hn : 0 < n) (hm : 0 < m) (k : ℕ) (E : Sample n m → Prop) :
    (∑ x : Fin k → Entry n m, if E (univ.image x) then
      ∏ t, (uniformLaw hn hm).prob (x t) else 0) = iidSuccess k E := by
  unfold iidSuccess
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : E (univ.image x) <;> simp [uniformLaw, Entry, h, one_div]
  rw [← mul_inv_rev, inv_pow]

open private fail fail_eq batch_counts pooled from MatrixCompletion.NAAmplify in
private theorem uniform_from_batch (X : Mat n m) (hn : 0 < n) (hm : 0 < m)
    {R : ℝ} (hR : 1 ≤ R) (hd : 0 < δ) (hu : δ ≤ 1/10)
    (rate : 2^44 * (R * Real.log (((n:ℝ)+m)/δ)) ≤ (k:ℝ))
    (batch : ∀ b : ℕ, 2^43 * (R * Real.log ((n:ℝ)+m)) ≤ (b:ℝ) →
      1 - ((n:ℝ)+m)⁻¹^3 ≤ iidSuccess b (fun Ω => UniqueRecovery Ω X)) :
    1 - δ ≤ ∑ x : Fin k → Entry n m, if UniqueRecovery (univ.image x) X then
      ∏ t, (uniformLaw hn hm).prob (x t) else 0 := by
  have two : (2:ℝ) ≤ (n:ℝ)+m := by exact_mod_cast (show 2 ≤ n+m by omega)
  obtain ⟨b,T,base,count,tail⟩ := batch_counts two hR hd hu rate
  let E (Ω : Sample n m) := UniqueRecovery Ω X
  have prob : fail (uniformLaw hn hm) E b ≤ ((n:ℝ)+m)⁻¹^3 := by
    rw [fail_eq,sub_le_comm,uniform_iid_eq]
    exact batch b base
  have h := (pooled (uniformLaw hn hm) E (uniqueRecovery_monotone X)
    b T _ (by positivity) prob count).trans tail
  rw [fail_eq,sub_le_comm] at h
  exact h

/-- At coupon saturation every matrix, with no restriction on the singular
vectors, has a uniform-sampling recovery guarantee. -/
theorem uniform_coupon_confidence (X : Mat n m) (hn : 0 < n) (hm : 0 < m)
    (hd : 0 < δ) (hu : δ ≤ 1/10)
    (rate : 2^44 * (↑(n*m) * Real.log (((n:ℝ)+m)/δ)) ≤ (k:ℝ)) :
    1 - δ ≤ ∑ x : Fin k → Entry n m, if UniqueRecovery (univ.image x) X then
      ∏ t, (uniformLaw hn hm).prob (x t) else 0 := by
  have one : (1:ℝ) ≤ ↑(n*m) := by exact_mod_cast (show 1 ≤ n*m from Nat.mul_pos hn hm)
  refine uniform_from_batch X hn hm one hd hu rate ?_
  intro b hb
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero m := ⟨hm.ne'⟩
  have lg := Real.log_nonneg (show (1:ℝ) ≤ (n:ℝ)+m by exact_mod_cast
    (show 1 ≤ n+m by omega))
  let t := 6 * Real.log ((n:ℝ)+m)
  have hcnt : 2 * t * (Fintype.card (Entry n m) : ℝ) ≤ b := by
    simp only [Entry,Fintype.card_prod,Fintype.card_fin,t]
    linarith only [hb, mul_nonneg (Nat.cast_nonneg (α:=ℝ) (n*m)) lg]
  have trans := iid_transfer (uniqueRecovery_monotone X) (by unfold t; positivity) hcnt
  rw [bernSuccess_eq_eventProbability] at trans
  have cover := recovery_coupon hn hm X (t := t) le_rfl
  unfold successProbability at cover
  linarith only [trans,cover]

/-- Uniform draws attain the confidence-dependent incoherence bound. Only
the rate is capped at μr = m. The original incoherence assumption is retained. -/
theorem uniform_iid_confidence (S : CompactSVD X r) (hn : 0 < n) (hm : 0 < m)
    (hr : 0 < r) (_hrm : r ≤ m) (hmn : m ≤ n) (hμ : 1 ≤ μ) (hi : Incoherent S μ)
    (hd : 0 < δ) (hu : δ ≤ 1/10)
    (rate : 2^44 * (min (μ*r) (m:ℝ) * n * Real.log (((n:ℝ)+m)/δ)) ≤ (k:ℝ)) :
    1 - δ ≤ ∑ x : Fin k → Entry n m, if UniqueRecovery (univ.image x) X then
      ∏ t, (uniformLaw hn hm).prob (x t) else 0 := by
  rcases le_total (μ*r) (m:ℝ) with low | high
  · rw [min_eq_left low] at rate
    have one : (1:ℝ) ≤ μ*r*n := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hμ (by exact_mod_cast hr)) (by exact_mod_cast hn)
    refine uniform_from_batch X hn hm one hd hu rate ?_
    intro b hb
    apply recovery_with_replacement S hn hm hr hμ hi
    rw [max_eq_left hmn]
    have lg := Real.log_nonneg (show (1:ℝ) ≤ (n:ℝ)+m by exact_mod_cast
      (show 1 ≤ n+m by omega))
    have nn : 0 ≤ μ*r*n*Real.log ((n:ℝ)+m) := mul_nonneg (zero_le_one.trans one) lg
    linarith only [hb,nn]
  · rw [min_eq_right high, mul_comm (m:ℝ) (n:ℝ), ← Nat.cast_mul] at rate
    exact uniform_coupon_confidence X hn hm hd hu rate

end
end MatrixCompletion.Nonadaptive
