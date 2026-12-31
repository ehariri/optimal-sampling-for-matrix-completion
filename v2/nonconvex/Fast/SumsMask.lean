import Fast.Sums
import Fast.RawFramesBasic

/-! Exact identification of the two-sided mask on the real comparison recurrence. -/

noncomputable section
namespace Fast.Sums
open Fast.RawFrames Comparison Windows Numerics Recovery Coefficients Isometry
open Comparison.Canonical
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {n K : ℕ} {M : MatrixCompletion.Mat n n} {Q : Jets n} {C α p a : ℝ}
  {Ω : Finset (Entry n)}

theorem read_frame (A : MatrixCompletion.Mat n n) (i j : Fin n) :
    frame A (EuclideanSpace.single j 1) i = A i j := by
  change (A *ᵥ (WithLp.ofLp (EuclideanSpace.single j (1 : ℝ)))) i = _
  simp [Matrix.mulVec,dotProduct,EuclideanSpace.single_apply]

def lift (Ω : Finset (Entry n)) (p : ℝ) (X : Sq (2*n)) : Sq (2*n) :=
  frame (Matrix.of fun i j => (Oriented.cross p Ω).val
    ((halves n).symm i) ((halves n).symm j) * X (EuclideanSpace.single j 1) i)

theorem lift_entry (Ω : Finset (Entry n)) (p : ℝ) (X : Sq (2*n)) (i j : Oriented.Label n) :
    complexify (lift Ω p X) i j =
      ((Oriented.cross p Ω).val i j : ℂ) * complexify X i j := by
  simp [lift,read_frame]

def fullMask (Ω : Finset (Entry n)) (p : ℝ) : Sq (2*n) →ₗ[ℝ] Sq (2*n) where
  toFun := lift Ω p
  map_add' X Y := by
    apply complexify_injective
    rw [complexify_add]
    ext i j
    simp only [Matrix.add_apply,lift_entry,complexify_add,mul_add]
  map_smul' c X := by
    apply complexify_injective
    rw [RingHom.id_apply,complexify_smul]
    ext i j
    simp only [Matrix.smul_apply,lift_entry,complexify_smul,Complex.real_smul]
    ring

theorem blocks (X : Mat n) (i j : Oriented.Label n) :
    complexify (double n X) i j = match i,j with
      | .inl i,.inr j => (X (i,j) : ℂ)
      | .inr j,.inl i => (X (i,j) : ℂ)
      | _,_ => 0 := by
  have e₁ (j : Fin n) :
      first n (EuclideanSpace.single (halves n (.inl j)) 1) = EuclideanSpace.single j 1 := by
    ext i
    change EuclideanSpace.single (halves n (.inl j)) (1 : ℝ) (halves n (.inl i)) = _
    simp [EuclideanSpace.single_apply]
  have e₂ (j : Fin n) :
      second n (EuclideanSpace.single (halves n (.inr j)) 1) = EuclideanSpace.single j 1 := by
    ext i
    change EuclideanSpace.single (halves n (.inr j)) (1 : ℝ) (halves n (.inr i)) = _
    simp [EuclideanSpace.single_apply]
  have z₁ (j : Fin n) :
      first n (EuclideanSpace.single (halves n (.inr j)) 1) = 0 := by
    ext i
    change EuclideanSpace.single (halves n (.inr j)) (1 : ℝ) (halves n (.inl i)) = _
    simp [EuclideanSpace.single_apply]
  have z₂ (j : Fin n) :
      second n (EuclideanSpace.single (halves n (.inl j)) 1) = 0 := by
    ext i
    change EuclideanSpace.single (halves n (.inl j)) (1 : ℝ) (halves n (.inr i)) = _
    simp [EuclideanSpace.single_apply]
  cases i with
  | inl i =>
    rw [complexify_apply]
    change (first n (dilation (matrix n X) _) i : ℂ) = _
    cases j <;> simp [e₂,z₂,read_frame]; rfl
  | inr i =>
    rw [complexify_apply]
    change (second n (dilation (matrix n X) _) i : ℂ) = _
    cases j <;> simp [e₁,z₁,read_frame]; rfl

theorem fullMask_double (Ω : Finset (Entry n)) (p : ℝ) (X : Mat n) :
    fullMask Ω p (double n X) = double n (-perturbation Ω p X) := by
  apply complexify_injective
  change complexify (lift Ω p (double n X)) = _
  ext i j
  rw [lift_entry,blocks,blocks]
  cases i <;> cases j <;> simp [Oriented.cross,Oriented.side,Oriented.idx,
    perturbation,MaskAverage.xi]

def updates (M : MatrixCompletion.Mat n n) (p : ℝ) (Q : Jets n)
    (Ω : Finset (Entry n)) (a : ℝ) : Recurrence (Sq (2*n)) where
  initial := fullMask Ω p ((step a 0)⁻¹ • double n (vector M))
  L _ := (-2:ℝ) • fullMask Ω p
  Q k := Q (step a k)

theorem valid (t : Taylor M Q K C α) (hc : 0 ≤ C) (ha : 0 < a)
    (Ω : Finset (Entry n)) (p : ℝ) :
    (updates M p Q Ω a).Valid (array M p Q K Ω a) := by
  constructor
  · intro i
    simp only [updates,array,map_smul,fullMask_double]
    split <;> simp
  · intro k i
    let Z := composed (Q (step a k)) (array M p Q K Ω a k) i.val
    have e : double n ((upperRight n).extract Z) = Z :=
      composed_double t hc (step_pos ha k) (array_mem M p Q K Ω a k) i.isLt.le
    rw [array]
    change double n ((2:ℝ) • perturbation Ω p ((upperRight n).extract Z)) =
      (-2:ℝ) • fullMask Ω p Z
    conv_rhs => rw [← e,fullMask_double]
    rw [map_smul,map_neg]
    apply ContinuousLinearMap.ext
    intro z
    ext j
    simp [ContinuousLinearMap.smul_apply]

end Fast.Sums
