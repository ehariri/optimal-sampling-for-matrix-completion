import MatrixCompletion.FourMixBase
import MatrixCompletion.FourZeroPair
import MatrixCompletion.FourDiagonalPool
import MatrixCompletion.FourLawBase

/-! # Auxiliary labels for two-row observations after column mixing -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective
variable {n : ℕ} {X Y : Mat n 2} {Ω : Sample n 2} {w v : Fin 2 → ℝ}
  {a b : Fin n} {j : Fin 2}

def Preserves (X : Mat n 2) (w : Fin 2 → ℝ) : Prop :=
  ∀ i j, mix X w i j ≠ 0 ↔ X i j ≠ 0 ∨ X i (1-j) ≠ 0

private def coef (a b : Fin n) (j : Fin 2) (X : Mat n 2) : ℝ × ℝ :=
  let D := X b (1-j) * X a j - X b j * X a (1-j)
  (X a j ^ 2 / D, X a (1-j) * X a j / D)

def diff (a b : Fin n) (j : Fin 2) (X : Mat n 2) (w : Fin 2 → ℝ) :=
  mix X w b j / mix X w a j - X b j / X a j

def label (a b : Fin n) (j : Fin 2) (X : Mat n 2) (w : Fin 2 → ℝ) : ℝ :=
  if X a j ≠ 0 then diff a b j X w else if X b j ≠ 0 then diff b a j X w else
    if 0 ≤ X a (1-j) * X b (1-j) then 1 else -1

end
end MatrixCompletion.Nonadaptive.Four
