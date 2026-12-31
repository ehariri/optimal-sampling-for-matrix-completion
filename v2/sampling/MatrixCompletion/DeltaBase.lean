import MatrixCompletion.NAClass
import MatrixCompletion.NAGeometry

/-! # Success weights for hidden signs -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax
variable {n m k : ℕ}

/-- Each missed rectangle introduces one more independent ambiguity. -/
def survival (B : Fin k → Sample n m) (Ω : Sample n m) : ℝ :=
  ∏ i, if Disjoint Ω (B i) then (1/2 : ℝ) else 1

/-- Without any entries the arbitrary common scale cannot be learned. -/
def payoff (B : Fin k → Sample n m) (Ω : Sample n m) : ℝ :=
  if Ω = ∅ then 0 else survival B Ω

def rectangles {r : ℕ} (F : Geometry n m r) (σ : Equiv.Perm (Fin m)) (i : Fin F.k) :
    Sample n m := F.rows i ×ˢ (F.cols i).map σ.toEmbedding

end
end MatrixCompletion.Nonadaptive
