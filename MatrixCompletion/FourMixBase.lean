import MatrixCompletion.FrProject

/-! # Mixing the two columns of a full rank target -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Leverage

/-- Perturb both projective directions using the opposite column. -/
def mix {n : ℕ} (X : Mat n 2) (w : Fin 2 → ℝ) : Mat n 2 :=
  Matrix.of fun i j => X i j * w j + X i (1-j)

end
end MatrixCompletion.Nonadaptive.Four
