import Fast.DuhamelResponse
import Fast.ComparisonTaylor
import Fast.RawFramesBasic

/-!
# Canonical jets of the square-matrix recovery process

There is one deterministic family for every target matrix. It works
simultaneously at all positive scales and degrees. The same maps appear
in both the real Taylor estimate and the complex trace expansion.
-/

noncomputable section
namespace Fast.Duhamel
open Recovery Numerics Isometry Windows RawFrames Comparison.Spectral Comparison.Canonical
open scoped Matrix.Norms.L2Operator Matrix

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {n : ℕ}

private theorem frame_single {q : ℕ} (A : MatrixCompletion.Mat n q) (i : Fin n) (j : Fin q) :
    frame A (EuclideanSpace.single j 1) i = A i j := by
  change (A *ᵥ WithLp.ofLp (EuclideanSpace.single j (1 : ℝ))) i = A i j
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single_apply]

theorem real_form (n : ℕ) : RealForm (complexifyL n n) := by
  refine ⟨conjugate _, conjugation_matrix, ?_⟩
  intro Z
  constructor
  · intro h
    let A : MatrixCompletion.Mat (2*n) (2*n) :=
      Matrix.of fun i j => (Z ((halves n).symm i) ((halves n).symm j)).re
    refine ⟨frame A, ?_⟩
    change complexify (frame A) = Z
    apply Matrix.ext
    intro i j
    rw [complexify_apply, frame_single]
    simp only [A, Matrix.of_apply, Equiv.symm_apply_apply]
    apply Complex.conj_eq_iff_re.mp
    exact congrArg (fun X => X i j) h
  · rintro ⟨X,rfl⟩
    apply Matrix.ext
    intro i j
    rw [conjugate_entry]
    exact Complex.conj_ofReal _

private theorem first_single (j : Idx n) :
    first n (EuclideanSpace.single (halves n j) 1) =
      Sum.elim (fun k => EuclideanSpace.single k 1) (fun _ => 0) j := by
  ext i
  change EuclideanSpace.single (halves n j) (1 : ℝ) (halves n (.inl i)) = _
  cases j <;> simp [EuclideanSpace.single_apply]

private theorem second_single (j : Idx n) :
    second n (EuclideanSpace.single (halves n j) 1) =
      Sum.elim (fun _ => 0) (fun k => EuclideanSpace.single k 1) j := by
  ext i
  change EuclideanSpace.single (halves n j) (1 : ℝ) (halves n (.inr i)) = _
  cases j <;> simp [EuclideanSpace.single_apply]

theorem complexify_double (X : Mat n) :
    complexify (double n X) = incl (dil X) := by
  apply Matrix.ext
  intro i j
  rw [complexify_apply, incl_apply, double_eq]
  cases i with
  | inl i =>
    change ((first n (dilation (matrix n X) (EuclideanSpace.single (halves n j) 1))) i : ℂ) = _
    rw [first_dilation, second_single]
    cases j <;> simp [dil, frame_single]
  | inr i =>
    change ((second n (dilation (matrix n X) (EuclideanSpace.single (halves n j) 1))) i : ℂ) = _
    rw [second_dilation, first_single]
    cases j <;> simp [dil, frame_single]

theorem complexify_double_self (X : Mat n) :
    IsSelfAdjoint (complexifyL n n (double n X)) := by
  change IsSelfAdjoint (complexify (double n X))
  rw [complexify_double]
  exact incl_self (dil_transpose _)

variable [NeZero n]

theorem response_double (X : Mat n) :
    response (complexifyL n n (double n X)) =
      complexifyL n n (double n (Comparison.Spectral.filter 1 X)) := by
  change response (complexify (double n X)) = complexify (double n _)
  rw [complexify_double, complexify_double, ← eigensystem_output zero_lt_one,
    ← eigensystem_base X]
  exact response_diagonalization _

/-- The analysis families are completely specified by the target. -/
def canonicalJets (M : MatrixCompletion.Mat n n) : Jets n :=
  jets (complexifyL n n) complexify_double_self M

theorem canonicalJets_agree (M : MatrixCompletion.Mat n n) :
    ∀ a : ℝ, 0 < a → ∃ hN : IsSelfAdjoint (complexify (a⁻¹ • dilation M)),
      ∀ q (v : Fin q → Sq (2*n)), complexify (canonicalJets M a q v) =
        coeff hN q (fun i => complexify (v i)) := by
  intro a _
  have he : double n (a⁻¹ • vector M) = a⁻¹ • dilation M := by
    rw [map_smul, double_eq, matrix_vector]
  rw [← he]
  refine ⟨complexify_double_self _, ?_⟩
  intro q v
  exact (real_form n).map_Q (complexify_double_self _) q v

theorem canonicalJets_taylor_of_moment {C : ℝ} (hC : 1 ≤ C)
    (hm : ∀ q : ℕ, moment q ≤ C^(q+1) * (q.factorial : ℝ)^Gevrey.alpha)
    (M : MatrixCompletion.Mat n n) (K : ℕ) :
    Taylor M (canonicalJets M) K (2*C) Gevrey.alpha :=
  taylor_of_estimates (real_form n) complexify_double_self response_double
    ((real_form n).estimates_of_moment hC hm) M K

/-- A dimension-independent Gevrey constant. -/
theorem canonicalJets_taylor :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (M : MatrixCompletion.Mat n n) (K : ℕ),
      Taylor M (canonicalJets M) K C Gevrey.alpha := by
  obtain ⟨C,hC,h⟩ := moment_growth
  exact ⟨2*C, one_le_mul_of_one_le_of_one_le (by norm_num) hC,
    fun _ _ M K => canonicalJets_taylor_of_moment hC h M K⟩

end Fast.Duhamel
