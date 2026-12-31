import Fast.DuhamelReal
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Complex matrix specialization

The ambient matrix norm throughout this file is the Euclidean operator
norm. Entrywise conjugation is separate from the adjoint. The calculus
acts on an arbitrary real eigenbasis by the scalar response.
-/

noncomputable section
namespace Fast.Duhamel
open NormedSpace MeasureTheory Gevrey
open scoped Matrix.Norms.L2Operator ComplexConjugate Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Bundling mathlib's operator norm and C⋆-ring instances. -/
def instCStarAlgebraMatrix : CStarAlgebra (Matrix ι ι ℂ) where

scoped[Matrix.Norms.L2Operator] attribute [instance] Fast.Duhamel.instCStarAlgebraMatrix

def conjugate (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  Complex.conjAe.mapMatrix.toLinearMap.toContinuousLinearMap

theorem conjugate_entry (X : Matrix ι ι ℂ) (i j : ι) :
    conjugate ι X i j = conj (X i j) := rfl

theorem conjugation_matrix : Conjugation (conjugate ι) where
  one := map_one (Complex.conjAe.mapMatrix (m := ι))
  mul X Y := map_mul (Complex.conjAe.mapMatrix (m := ι)) X Y
  smul c X := by
    ext i j
    simp only [conjugate_entry, Matrix.smul_apply, smul_eq_mul, map_mul]

end Fast.Duhamel
