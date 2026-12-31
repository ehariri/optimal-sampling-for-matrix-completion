import Fast.Coefficients

/-!
# Coordinate-dependent tests for the doubled frame

Only the normalization of the coordinate forests is changed. The
probabilistic tests concern fixed coefficients and fixed coordinates.
The conclusions use unit vectors in the two actual singular spaces.
-/

open Fast.Recovery Fast.Numerics Fast.Isometry Fast.Comparison Fast.Windows
noncomputable section
namespace Fast.SharpDet

variable {n r K : ℕ} {M : MatrixCompletion.Mat n n}

def scale (A : MatrixCompletion.Mat n r) (i : Fin n) :=
  Real.sqrt (max (1/(n:ℝ)) (∑ j, A i j ^ 2))

structure Tests (S : MatrixCompletion.CompactSVD M r) (η : ℝ)
    (B : Fin K → Sq (2*n)) : Prop where
  left : ∀ i, Forest η B ((1 / scale S.U i : ℝ) • ((coord i).comp (first n))) (block S.U S.V)
  right : ∀ i, Forest η B ((1 / scale S.V i : ℝ) • ((coord i).comp (second n))) (block S.U S.V)

def Listed (S : MatrixCompletion.CompactSVD M r) (η : ℝ)
    (X : Fast.Coefficients.Family n K) (Ω : Finset (Entry n)) : Prop :=
  ∀ a k, (a,k) ∈ casesList (vector M) S.σ K → Tests S η (X Ω a k)

def Leverage (A : MatrixCompletion.Mat n r) (b : Entry n ≃ Entry n) (X : Mat n) : Prop :=
  ∀ z ∈ spanAt b X, ‖z‖ = 1 → ∀ i, |z i|^2 ≤ 4 * max (1/(n:ℝ)) (∑ j, A i j ^ 2)

def Result (S : MatrixCompletion.CompactSVD M r) (X : ℕ → Mat n) : Prop :=
  ∀ k, 0 < k → Leverage S.V (rows n) (X k) ∧ Leverage S.U (cols n) (X k)

end Fast.SharpDet

