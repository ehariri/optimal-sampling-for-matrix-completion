import MatrixCompletion.LevModel

/-! # Common finite mask law for nonadaptive sampling -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
variable {n m r : ℕ}

abbrev Weight (n m : ℕ) := Sample n m → ℝ

def IsLaw (w : Weight n m) : Prop := (∀ Ω, 0 ≤ w Ω) ∧ ∑ Ω, w Ω = 1

def cost (w : Weight n m) : ℝ := ∑ Ω, w Ω * Ω.card

def chance (w : Weight n m) (E : Sample n m → Prop) : ℝ :=
  ∑ Ω, if E Ω then w Ω else 0

/-- Joint avoidance factors for every set. These probabilities determine the law. -/
def Independent (w : Weight n m) : Prop :=
  ∃ q : Entry n m → ℝ, (∀ e, 0 ≤ q e) ∧ (∀ e, q e ≤ 1) ∧
    ∀ B : Sample n m, chance w (fun Ω => Disjoint Ω B) = ∏ e ∈ B, q e

def Fixed (w : Weight n m) (k : ℕ) : Prop := ∀ Ω, w Ω ≠ 0 → Ω.card = k

def point (T : Sample n m) : Weight n m := fun Ω => if Ω = T then 1 else 0

def SameRankUnique (r : ℕ) (Ω : Sample n m) (X : Mat n m) : Prop :=
  ∀ Y : Mat n m, CompactSVD Y r → AgreesOn Ω Y X → Y = X

def maskRisk (w : Weight n m) (A : RectDecoder (Sample n m) n m) (X : Mat n m) : ℝ :=
  rectRecordRisk univ id w A X

def Realized (r : ℕ) (z : Scores n m) : Prop :=
  ∃ X : Mat n m, ∃ S : CompactSVD X r, scores S = z

def dimRate (n m r : ℕ) (δ : ℝ) : ℝ := ↑(r*n) * Real.log (((n:ℝ)+m)/δ)
def entryRate (n m r : ℕ) (δ : ℝ) : ℝ := min (↑(n*m) : ℝ) (dimRate n m r δ)
def jointRate (n m r : ℕ) (δ : ℝ) : ℝ :=
  min (↑(n*m) : ℝ) (↑(r*n) * Real.log ((r:ℝ)/δ))

end
end MatrixCompletion.Nonadaptive
