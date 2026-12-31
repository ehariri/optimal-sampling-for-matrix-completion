import Fast.DuhamelSlots
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Transfer through simultaneous tests

A bound on every deterministic word of contractions transfers to the
ordered integral. The test may combine any finite family of inputs
before taking a norm. This avoids any pointwise choice of a slot
representation depending on an observation mask.
-/
noncomputable section
namespace Fast.Duhamel
open Finset MeasureTheory Gevrey
open scoped Nat Classical

variable {A I V : Type*} [CStarAlgebra A] [Nontrivial A] {N Q : A}
  [Fintype I] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

private theorem good_cons {q : ℕ} {σ : Tags (q+1)} {D : Fin (q+1) → A}
    (hN : IsSelfAdjoint N) (hl : Q*N=N) (hr : N*Q=N)
    (hD : Good Q (Fin.tail σ) D) (s : ℝ) :
    Good Q σ (Fin.cons (slot N (σ 0) s) D) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero]
    cases hb : σ 0 with
    | false => simp [slot]
    | true => exact active_slot hN hl hr s
  | succ i =>
    rw [Fin.cons_succ]
    exact hD i

theorem branch_test (hN : IsSelfAdjoint N) (hl : Q*N=N) (hr : N*Q=N)
    (q : ℕ) (σ : Tags q) (b : I → Fin q → A) (T : (I → A) →L[ℂ] V) {C : ℝ}
    (test : ∀ D, Good Q σ D → ‖T (fun i => word q D (b i))‖ ≤ C) (t : ℝ) :
    ‖T (fun i => branch N q (b i) σ t)‖ ≤ |t|^q / (q ! : ℝ) * C := by
  induction q generalizing t T with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    apply test (fun j => slot N (σ j) t)
    intro j
    dsimp only
    cases h : σ j with
    | false => simp [slot]
    | true => exact active_slot hN hl hr t
  | succ q ih =>
    let v (s : ℝ) (i : I) := slot N (σ 0) ((1-s)*t) *
      (t • (Complex.I • b i 0)) * branch N q (Fin.tail (b i)) (Fin.tail σ) (s*t)
    have hc : Continuous v := by
      apply continuous_pi
      intro i
      have ha := slot_continuous N (σ 0)
      have hv := branch_continuous N q (Fin.tail (b i)) (Fin.tail σ)
      unfold v
      fun_prop
    have he : (fun i => branch N (q+1) (b i) σ t) = ∫ s : ℝ in 0..1, v s := by
      funext i
      exact (ContinuousLinearMap.proj i : (I → A) →L[ℂ] A).intervalIntegral_comp_comm
        (hc.intervalIntegrable 0 1)
    rw [he, ← T.intervalIntegral_comp_comm (hc.intervalIntegrable 0 1)]
    let c := |t|^(q+1) / (q ! : ℝ) * C
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s => s^q * c)
      (by norm_num : (0:ℝ) ≤ 1) ?_ ((by fun_prop : Continuous (fun s : ℝ => s^q*c)).intervalIntegrable ..)).trans_eq ?_
    · exact Filter.Eventually.of_forall fun s hs => by
        let X := slot N (σ 0) ((1-s)*t)
        let M := ContinuousLinearMap.mul ℂ (I → A) (fun i => X * b i 0)
        let b' := fun i => Fin.tail (b i)
        have htest : ∀ D, Good Q (Fin.tail σ) D →
            ‖(T.comp M) (fun i => word q D (b' i))‖ ≤ C := by
          intro D hd
          have h := test _ (good_cons hN hl hr hd ((1-s)*t))
          simpa only [word, Fin.cons_zero, Fin.tail_cons] using h
        have eq : T (v s) = (t : ℂ) • Complex.I •
            (T.comp M) (fun i => branch N q (b' i) (Fin.tail σ) (s*t)) := by
          rw [ContinuousLinearMap.comp_apply, ← map_smul, ← map_smul]
          congr 1
          funext i
          simp only [v, b', M, X, ContinuousLinearMap.mul_apply', Pi.smul_apply, Pi.mul_apply,
            Complex.coe_smul, smul_mul_assoc, mul_smul_comm]
        rw [eq, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, one_mul]
        refine (mul_le_mul_of_nonneg_left (ih (Fin.tail σ) b' (T.comp M) htest (s*t))
          (abs_nonneg t)).trans_eq ?_
        rw [abs_mul, abs_of_pos hs.1]
        unfold c
        ring
    · rw [intervalIntegral.integral_mul_const, integral_pow, one_pow,
        zero_pow (Nat.succ_ne_zero q), sub_zero, Nat.factorial_succ]
      unfold c
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

theorem branch_integral_test (hN : IsSelfAdjoint N) (hl : Q*N=N) (hr : N*Q=N)
    (q : ℕ) (σ : Tags q) (b : I → Fin q → A) (T : (I → A) →L[ℂ] V) {C : ℝ}
    (test : ∀ D, Good Q σ D → ‖T (fun i => word q D (b i))‖ ≤ C) :
    ‖T (fun i => ∫ t, ghat t • branch N q (b i) σ t)‖ ≤ moment q * C := by
  let v := fun (t : ℝ) (i : I) => ghat t • branch N q (b i) σ t
  have hi : Integrable v := Integrable.of_eval fun i => branch_integrable hN q (b i) σ
  have he : (fun i => ∫ t, ghat t • branch N q (b i) σ t) = ∫ t, v t := by
    funext i
    exact (eval_integral (f := v) (fun j => branch_integrable hN q (b j) σ) i).symm
  rw [he, ← T.integral_comp_comm hi]
  refine (norm_integral_le_of_norm_le
    ((integrable_fourier_moment q).mul_const (C / (q ! : ℝ))) ?_).trans_eq ?_
  · exact Filter.Eventually.of_forall fun t => by
      change ‖T (ghat t • (fun i => branch N q (b i) σ t))‖ ≤ _
      rw [map_smul, norm_smul]
      exact (mul_le_mul_of_nonneg_left (branch_test hN hl hr q σ b T test t)
        (norm_nonneg _)).trans_eq (by ring)
  · rw [integral_mul_const, moment]
    ring

/-- A deterministic linear test of an array of ordered coefficients.
All entries in the array share the same slot choices. -/
theorem coeff_test (hN : IsSelfAdjoint N) (hl : Q*N=N) (hr : N*Q=N)
    (q : ℕ) (b : I → Fin q → A) (T : (I → A) →L[ℂ] V) {C : ℝ} (hc : 0 ≤ C)
    (test : ∀ σ ∈ active q, ∀ D, Good Q σ D → ‖T (fun i => word q D (b i))‖ ≤ C) :
    ‖T (fun i => coeff hN q (b i))‖ ≤ (3^(q+1) * moment q) * C := by
  let v (σ : Tags q) (i : I) := ∫ t, ghat t • branch N q (b i) σ t
  have he : (fun i => coeff hN q (b i)) = ∑ σ ∈ active q, mass σ • v σ := by
    funext i
    rw [sum_apply, coeff_slots]
    rfl
  rw [he, map_sum]
  refine (norm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (slot_weight q) hc))
  rw [sum_mul]
  apply sum_le_sum
  intro σ hσ
  rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (mass_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (branch_integral_test hN hl hr q σ b T (test σ hσ)) (mass_nonneg _)

end Fast.Duhamel
