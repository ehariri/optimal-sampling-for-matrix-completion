import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic estimates for the small core and power sketch

All norms of maps are operator norms. A and B play the roles of a matrix
and its transpose. P and Q are the left and right low-subspace projections.
The statements use only their indicated algebraic identities and norm bounds.
-/

namespace Fast.Power
open ContinuousLinearMap

variable {D H K W : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {A : K →L[ℝ] H} {B : H →L[ℝ] K}
  {P : H →L[ℝ] H} {Q : K →L[ℝ] K} {S T : D →L[ℝ] D}

section Residuals
variable [FiniteDimensional ℝ D] {L : D →L[ℝ] H} {R : D →L[ℝ] K}

/-- A singular-value floor on the finite-dimensional core gives a bound
for composition on the right. -/
theorem core_floor (hS : ∀ x, 3 / 8 * ‖x‖ ≤ ‖S x‖) (X : D →L[ℝ] H) :
    3 / 8 * ‖X‖ ≤ ‖X.comp S‖ := by
  have hinj : Function.Injective S.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change S x = 0 at hx
    have h := hS x
    rw [hx, norm_zero] at h
    exact norm_eq_zero.mp (by linarith only [h, norm_nonneg x])
  have hsurj : Function.Surjective S := LinearMap.surjective_of_injective hinj
  have bound : ‖X‖ ≤ 8 / 3 * ‖X.comp S‖ := by
    apply opNorm_le_bound X (by positivity)
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    have h₁ : ‖X (S x)‖ ≤ ‖X.comp S‖ * ‖x‖ := (X.comp S).le_opNorm x
    linarith only [h₁, mul_le_mul_of_nonneg_left (hS x) (norm_nonneg (X.comp S))]
  linarith only [bound]

/-- The projected residual identity keeps the opposite frame inside the
opposite low subspace. -/
theorem one_side (hS : ∀ x, 3 / 8 * ‖x‖ ≤ ‖S x‖)
    (hP : ‖P‖ ≤ 1) (hred : P.comp A = (P.comp A).comp Q)
    (hlow : ‖P.comp A‖ ≤ 1 / 4) :
    3 / 8 * ‖P.comp L‖ ≤ 1 / 4 * ‖Q.comp R‖ + ‖A.comp R - L.comp S‖ := by
  let E := A.comp R - L.comp S
  have hres : P.comp E = (P.comp A).comp (Q.comp R) - (P.comp L).comp S := by
    unfold E
    rw [comp_sub, ← comp_assoc P A, ← comp_assoc P L, ← comp_assoc (P.comp A) Q, ← hred]
  have heq : (P.comp L).comp S = (P.comp A).comp (Q.comp R) - P.comp E := by
    rw [hres, sub_sub_cancel]
  refine (core_floor hS (P.comp L)).trans ?_
  rw [heq]
  apply (norm_sub_le _ _).trans
  refine add_le_add ((opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right hlow (norm_nonneg _))) ?_
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)

/-- Both frame leakages are at most eight times the larger singular-equation
residual. No internal gaps or upper bound on the core singular values occur. -/
theorem two_block_leakage (hS : ∀ x, 3 / 8 * ‖x‖ ≤ ‖S x‖)
    (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    (hA : P.comp A = (P.comp A).comp Q) (hB : Q.comp B = (Q.comp B).comp P)
    (ha : ‖P.comp A‖ ≤ 1 / 4) (hb : ‖Q.comp B‖ ≤ 1 / 4)
    (L : D →L[ℝ] H) (R : D →L[ℝ] K) :
    max ‖P.comp L‖ ‖Q.comp R‖ ≤ 8 * max ‖A.comp R - L.comp S‖ ‖B.comp L - R.comp S‖ := by
  have h₁ := one_side (L := L) (R := R) hS hP hA ha
  have h₂ := one_side (L := R) (R := L) hS hQ hB hb
  have e₁ := le_max_left ‖A.comp R - L.comp S‖ ‖B.comp L - R.comp S‖
  have e₂ := le_max_right ‖A.comp R - L.comp S‖ ‖B.comp L - R.comp S‖
  apply max_le <;> linarith only [h₁, h₂, e₁, e₂]

end Residuals

section Sketch

variable {U : D →L[ℝ] H} {V E : D →L[ℝ] K} {β τ : ℝ}

/-- The map applied to the starting block. -/
noncomputable def sketch (A : K →L[ℝ] H) (B : H →L[ℝ] K) (l : ℕ) : K →L[ℝ] H :=
  ((A.comp B) ^ l).comp A

@[simp] theorem sketch_zero : sketch A B 0 = A := by
  rw [sketch, pow_zero, one_def, id_comp]

theorem sketch_succ (l : ℕ) :
    sketch A B (l+1) = A.comp (B.comp (sketch A B l)) := by
  rw [sketch, pow_succ', mul_def, comp_assoc, comp_assoc, sketch]

/-- Inverse scaling on the right cancels all but a single singular factor,
even when some singular values are arbitrarily large. -/
theorem sketch_top (hU : A.comp V = U.comp S) (hV : B.comp U = V.comp S)
    (hT : S.comp T = ContinuousLinearMap.id ℝ D) (l : ℕ) :
    ((sketch A B l).comp V).comp (T ^ (2 * l)) = U.comp S := by
  induction l with
  | zero => rw [sketch_zero, mul_zero, pow_zero, one_def, comp_id, hU]
  | succ l ih =>
    rw [sketch_succ, Nat.mul_succ, pow_add, mul_def, ← comp_assoc,
      comp_assoc A, comp_assoc B, comp_assoc A, comp_assoc B, ih,
      ← comp_assoc B, hV, sq, mul_def]
    simp only [comp_assoc]
    rw [← comp_assoc S T T, hT, id_comp, hT, comp_id, hU]

/-- The low component of a lifted start stays low through all powers. -/
theorem sketch_low (hA : A.comp Q = P.comp A) (hB : B.comp P = Q.comp B)
    (ha : ‖A.comp Q‖ ≤ β) (hb : ‖B.comp P‖ ≤ β)
    (hE : Q.comp E = E) (l : ℕ) :
    P.comp ((sketch A B l).comp E) = (sketch A B l).comp E ∧
    ‖(sketch A B l).comp E‖ ≤ β ^ (2*l+1) * ‖E‖ := by
  have hβ := (norm_nonneg _).trans ha
  induction l with
  | zero =>
    rw [sketch_zero, Nat.mul_zero, Nat.zero_add, pow_one]
    constructor
    · rw [← comp_assoc, ← hA, comp_assoc, hE]
    · have heq : A.comp E = (A.comp Q).comp E := by rw [comp_assoc, hE]
      rw [heq]
      exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  | succ l ih =>
    let Z := (sketch A B l).comp E
    have hp : P.comp Z = Z := ih.1
    have hq : Q.comp (B.comp Z) = B.comp Z := by
      rw [← comp_assoc, ← hB, comp_assoc, hp]
    rw [sketch_succ, comp_assoc, comp_assoc]
    change P.comp (A.comp (B.comp Z)) = A.comp (B.comp Z) ∧ _
    constructor
    · rw [← comp_assoc, ← hA, comp_assoc, hq]
    · have h₁ : B.comp Z = (B.comp P).comp Z := by rw [comp_assoc, hp]
      have h₂ : A.comp (B.comp Z) = (A.comp Q).comp ((B.comp P).comp Z) := by
        rw [← h₁, comp_assoc, hq]
      calc
        ‖A.comp (B.comp Z)‖ = ‖(A.comp Q).comp ((B.comp P).comp Z)‖ := by rw [h₂]
        _ ≤ β * (β * (β ^ (2*l+1) * ‖E‖)) := by
          refine (opNorm_comp_le _ _).trans (mul_le_mul ha ?_ (norm_nonneg _) hβ)
          exact (opNorm_comp_le _ _).trans (mul_le_mul hb ih.2 (norm_nonneg _) hβ)
        _ = _ := by rw [Nat.mul_succ, pow_succ, pow_succ]; ring

private theorem norm_right_power (hT : ‖T‖ ≤ τ) (X : D →L[ℝ] H) (l : ℕ) :
    ‖X.comp (T ^ l)‖ ≤ ‖X‖ * τ ^ l := by
  induction l with
  | zero => rw [pow_zero, one_def, comp_id, pow_zero, mul_one]
  | succ l ih =>
    rw [pow_succ, mul_def, ← comp_assoc, pow_succ, ← mul_assoc]
    exact (opNorm_comp_le _ _).trans
      (mul_le_mul ih hT (norm_nonneg _) ((norm_nonneg _).trans ih))

/-- Z is the residual projection onto the complement of the computed left
space. If the starting space contains a lift V + E with E in the low
subspace, the *weighted* top-space error decays geometrically. The base
is βτ, with τ bounding the inverse singular values of the requested band. -/
theorem weighted_projection (l : ℕ) {Z : H →L[ℝ] H}
    (hU : A.comp V = U.comp S) (hV : B.comp U = V.comp S)
    (hT : S.comp T = ContinuousLinearMap.id ℝ D) (ht : ‖T‖ ≤ τ)
    (hA : A.comp Q = P.comp A) (hB : B.comp P = Q.comp B)
    (ha : ‖A.comp Q‖ ≤ β) (hb : ‖B.comp P‖ ≤ β)
    (hE : Q.comp E = E) (hZ : ‖Z‖ ≤ 1)
    (hspan : Z.comp ((sketch A B l).comp (V + E)) = 0) :
    ‖Z.comp (U.comp S)‖ ≤ β * (β * τ) ^ (2*l) * ‖E‖ := by
  rw [comp_add, comp_add] at hspan
  have heq : Z.comp ((sketch A B l).comp V) = -Z.comp ((sketch A B l).comp E) :=
    eq_neg_of_add_eq_zero_left hspan
  have hτ := (norm_nonneg _).trans ht
  have hlo := (sketch_low hA hB ha hb hE l).2
  rw [← sketch_top hU hV hT l, ← comp_assoc, heq]
  refine (norm_right_power ht _ _).trans ?_
  rw [norm_neg]
  have hres : ‖Z.comp ((sketch A B l).comp E)‖ ≤ β ^ (2*l+1) * ‖E‖ :=
    (opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hZ).trans hlo)
  exact (mul_le_mul_of_nonneg_right hres (pow_nonneg hτ (2*l))).trans_eq
    (by rw [pow_succ, mul_pow]; ring)

/-- A coefficient map J lifts the reference right vectors V from the
high component of the starting block G. This statement permits G to
have extra columns, and V to select only some high singular modes. -/
theorem weighted_lift (l : ℕ) {Z : H →L[ℝ] H} {G : W →L[ℝ] K} {J : D →L[ℝ] W}
    (hU : A.comp V = U.comp S) (hV : B.comp U = V.comp S)
    (hT : S.comp T = ContinuousLinearMap.id ℝ D) (ht : ‖T‖ ≤ τ)
    (hA : A.comp Q = P.comp A) (hB : B.comp P = Q.comp B)
    (ha : ‖A.comp Q‖ ≤ β) (hb : ‖B.comp P‖ ≤ β)
    (hQ : Q.comp Q = Q) (hZ : ‖Z‖ ≤ 1)
    (hlift : (G - Q.comp G).comp J = V)
    (hspan : Z.comp ((sketch A B l).comp G) = 0) :
    ‖Z.comp (U.comp S)‖ ≤ β * (β * τ) ^ (2*l) * (‖Q.comp G‖ * ‖J‖) := by
  let E := (Q.comp G).comp J
  have hE : Q.comp E = E := by
    unfold E
    rw [← comp_assoc, ← comp_assoc Q Q, hQ]
  have heq : V + E = G.comp J := by
    rw [← hlift, sub_comp]
    exact sub_add_cancel _ _
  have hx : Z.comp ((sketch A B l).comp (V + E)) = 0 := by
    rw [heq, ← comp_assoc (sketch A B l) G J, ← comp_assoc, hspan, zero_comp]
  have hβ := (norm_nonneg _).trans ha
  exact (weighted_projection l hU hV hT ht hA hB ha hb hE hZ hx).trans
    (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
      (mul_nonneg hβ (pow_nonneg (mul_nonneg hβ ((norm_nonneg _).trans ht)) _)))

/-- Correct an approximate right basis G by a small inverse in its column
space. The left inverse F coordinates the high space spanned by V. -/
theorem correct_basis [CompleteSpace D] {G : D →L[ℝ] K} {F : K →L[ℝ] D}
    (hF : F.comp V = ContinuousLinearMap.id ℝ D)
    (hQ : Q = ContinuousLinearMap.id ℝ K - V.comp F)
    (hf : ‖F‖ ≤ 1) (hq : ‖Q‖ ≤ 1) (hnear : ‖G - V‖ ≤ 1 / 2) :
    ∃ (J : D →L[ℝ] D) (E : D →L[ℝ] K),
      V + E = G.comp J ∧ Q.comp E = E ∧ ‖E‖ ≤ 2 * ‖G - V‖ := by
  let M := F.comp G
  have hsmall : ‖1 - M‖ ≤ 1 / 2 := by
    have hident : 1 - M = F.comp (V - G) := by
      rw [comp_sub, hF, one_def]
    rw [hident]
    exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hf).trans
      ((norm_sub_rev V G).le.trans hnear))
  have hu : IsUnit M := by
    have hu' := isUnit_one_sub_of_norm_lt_one (x := 1 - M) (show ‖1 - M‖ < 1 by linarith only [hsmall])
    rwa [sub_sub_cancel] at hu'
  let J := Ring.inverse M
  have hJM : J.comp M = ContinuousLinearMap.id ℝ D := Ring.inverse_mul_cancel _ hu
  have hMJ : M.comp J = ContinuousLinearMap.id ℝ D := Ring.mul_inverse_cancel _ hu
  let E := (Q.comp G).comp J
  have hV : Q.comp V = 0 := by
    rw [hQ, sub_comp, id_comp, comp_assoc, hF, comp_id, sub_self]
  have hfix : V + E = G.comp J := by
    unfold E
    rw [hQ, sub_comp, id_comp, sub_comp, comp_assoc V F, comp_assoc V, hMJ, comp_id,
      add_sub_cancel]
  have hlow : Q.comp E = E := by
    rw [show E = G.comp J - V from (eq_sub_of_add_eq' hfix), comp_sub, hV, sub_zero]
    exact (comp_assoc Q G J).symm.trans (eq_sub_of_add_eq' hfix)
  have hqg : ‖Q.comp G‖ ≤ ‖G - V‖ := by
    have hident : Q.comp (G - V) = Q.comp G := by rw [comp_sub, hV, sub_zero]
    rw [← hident]
    exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hq)
  have herr : ‖E - Q.comp G‖ ≤ ‖E‖ * (1 / 2) := by
    have hident : E.comp (1 - M) = E - Q.comp G := by
      rw [comp_sub, one_def, comp_id]
      unfold E
      rw [comp_assoc (Q.comp G) J, hJM, comp_id]
    rw [← hident]
    exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hsmall (norm_nonneg _))
  exact ⟨J, E, hfix, hlow, by linarith only [herr, hqg, norm_le_norm_sub_add E (Q.comp G)]⟩

/-- A warm right subspace can replace a fresh random start when it
approximates the full high basis V. The norm of S is unrestricted. -/
theorem warm_projection [CompleteSpace D] (l : ℕ)
    {Z : H →L[ℝ] H} {G : D →L[ℝ] K} {F : K →L[ℝ] D}
    (hU : A.comp V = U.comp S) (hV : B.comp U = V.comp S)
    (hT : S.comp T = ContinuousLinearMap.id ℝ D) (ht : ‖T‖ ≤ τ)
    (hA : A.comp Q = P.comp A) (hB : B.comp P = Q.comp B)
    (ha : ‖A.comp Q‖ ≤ β) (hb : ‖B.comp P‖ ≤ β)
    (hF : F.comp V = ContinuousLinearMap.id ℝ D)
    (hQ : Q = ContinuousLinearMap.id ℝ K - V.comp F)
    (hf : ‖F‖ ≤ 1) (hq : ‖Q‖ ≤ 1) (hnear : ‖G - V‖ ≤ 1 / 2)
    (hZ : ‖Z‖ ≤ 1) (hspan : Z.comp ((sketch A B l).comp G) = 0) :
    ‖Z.comp (U.comp S)‖ ≤ β * (β * τ) ^ (2*l) * (2 * ‖G - V‖) := by
  obtain ⟨J, E, heq, hE, he⟩ := correct_basis hF hQ hf hq hnear
  have hx : Z.comp ((sketch A B l).comp (V + E)) = 0 := by
    rw [heq, ← comp_assoc (sketch A B l) G J, ← comp_assoc, hspan, zero_comp]
  have hβ := (norm_nonneg _).trans ha
  exact (weighted_projection l hU hV hT ht hA hB ha hb hE hZ hx).trans
    (mul_le_mul_of_nonneg_left he (mul_nonneg hβ (pow_nonneg (mul_nonneg hβ
      ((norm_nonneg _).trans ht)) _)))

end Sketch
end Fast.Power
