import Fast.DuhamelFourier

/-!
# Differentiating the integrated spectral response

The derivative is the first ordered coefficient. Its error is quadratic
in the perturbation, with one insertion measured in a second (ideal) norm.
In particular this applies to the operator and Hilbert-Schmidt norms.
-/

noncomputable section
namespace Fast.Duhamel
open Filter Asymptotics
open scoped Topology

variable {A : Type*} [CStarAlgebra A] [Nontrivial A] {N : A}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {T : A →L[ℂ] F}

def linear (hN : IsSelfAdjoint N) : A →L[ℂ] A :=
  continuousMultilinearCurryFin1 ℂ A A (coeff hN 1)

theorem linear_apply (hN : IsSelfAdjoint N) (B : A) :
    linear hN B = coeff hN 1 (fun _ => B) := by
  rw [linear, continuousMultilinearCurryFin1_apply]
  congr 1

theorem linear_formula (hN : IsSelfAdjoint N) (B : A) :
    linear hN B = kernel N N 1 (fun _ => B) + B := by
  rw [linear_apply, coeff_apply, kernel_zero]
  simp [List.ofFn_succ]

theorem linear_ideal (hT : Ideal T) (hN : IsSelfAdjoint N) (B : A) :
    ‖T (linear hN B)‖ ≤ (moment 1 + 1) * ‖T B‖ := by
  rw [linear_formula, map_add, add_mul, one_mul]
  refine (norm_add_le ..).trans (add_le_add_right ?_ _)
  simpa using kernel_ideal hT hN hN 0 B

theorem first_order (hN : IsSelfAdjoint N) (B : A) (hZ : IsSelfAdjoint (N+B)) :
    response (N+B) - response N = kernel N (N+B) 1 (fun _ => B) + B := by
  have hs := expansion hN B hZ 1
  rw [Finset.sum_range_one, coeff_const, residual, if_pos le_rfl] at hs
  rw [← hs]
  abel

theorem lipschitz (hT : Ideal T) (hN : IsSelfAdjoint N) (B : A) (hZ : IsSelfAdjoint (N+B)) :
    ‖T (response (N+B) - response N)‖ ≤ (moment 1 + 1) * ‖T B‖ := by
  rw [first_order hN B hZ, map_add, add_mul, one_mul]
  refine (norm_add_le ..).trans (add_le_add_right ?_ _)
  simpa using kernel_ideal hT hN hZ 0 B

theorem second_order (hN : IsSelfAdjoint N) (B : A) (hZ : IsSelfAdjoint (N+B)) :
    response (N+B) - response N - linear hN B = kernel N (N+B) 2 (fun _ => B) := by
  rw [first_order hN B hZ, linear_formula, kernel_split hN B hZ 1]
  abel

theorem quadratic (hT : Ideal T) (hN : IsSelfAdjoint N) (B : A) (hZ : IsSelfAdjoint (N+B)) :
    ‖T (response (N+B) - response N - linear hN B)‖ ≤ moment 2 * (‖T B‖ * ‖B‖) := by
  rw [second_order hN B hZ]
  simpa using kernel_ideal hT hN hZ 1 B

/-- Differentiability on the real subspace of self-adjoint operators.
The ambient linear formula is evaluated on its real self-adjoint directions. -/
theorem hasFDeriv (hN : IsSelfAdjoint N) :
    HasFDerivAt (fun b : selfAdjoint.submodule ℝ A => response (N + (b : A)))
      (((linear hN).restrictScalars ℝ).comp (selfAdjoint.submodule ℝ A).subtypeL) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_id (show 1 < 2 by decide))
  apply isBigO_iff.mpr
  refine ⟨moment 2, Eventually.of_forall fun b => ?_⟩
  simp only [zero_add, ZeroMemClass.coe_zero, add_zero, ContinuousLinearMap.comp_apply,
    Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [pow_two] using quadratic ideal_id hN (b : A) (hN.add b.property)

/-- Directional formulation used to show the derivative kills the
discarded block. -/
theorem hasDeriv (hN : IsSelfAdjoint N) {B : A} (hB : IsSelfAdjoint B) :
    HasDerivAt (fun t : ℝ => response (N + t • B)) (linear hN B) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_id (show 1 < 2 by decide))
  apply isBigO_iff.mpr
  refine ⟨moment 2 * ‖B‖^2, Eventually.of_forall fun t => ?_⟩
  simp only [zero_add, zero_smul, add_zero, Real.norm_of_nonneg (sq_nonneg _)]
  have ht := quadratic ideal_id hN (t • B) (hN.add (IsSelfAdjoint.smul (show IsSelfAdjoint t from star_trivial t) hB))
  simp only [ContinuousLinearMap.id_apply, norm_smul,
    ← Complex.coe_smul, map_smul, Complex.norm_real] at ht
  exact ht.trans_eq (by ring)

end Fast.Duhamel
