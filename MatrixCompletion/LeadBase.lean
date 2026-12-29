import MatrixCompletion.CutClassification

/-! # Variational quantities for the rare-success limit

The low-degree sum and the homogeneous term are multiplied by the family
size throughout. This lets us include empty families without dividing by zero.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage
variable {n m : ℕ}

/-- Counts contributed by masks of size below d. -/
def leadLow (d : ℕ) (G : Finset (Mat n m)) : ℝ :=
  ∑ A : Sample n m, if A.card < d then ((G.image (sampleProj A)).card : ℝ) else 0

/-- The degree-d term corresponding to an allocation x of the budget. -/
def leadTerm (d : ℕ) (x : Entry n m → ℝ) (G : Finset (Mat n m)) : ℝ :=
  ∑ A : Sample n m, if A.card = d then
    (∏ e ∈ A, x e) * ((G.image (sampleProj A)).card : ℝ) else 0

/-- A level h passes at tolerance ε when one simplex vector per finite
family works for all subfamilies with sufficiently small lower-order counts. -/
def LeadTest (n m r d : ℕ) (ε h : ℝ) : Prop :=
  ∀ z : Scores n m, Realized r z → ∀ F : Finset (Mat n m), InProfile r z F →
    ∃ x : Entry n m → ℝ, (∀ e, 0 ≤ x e) ∧ (∑ e, x e) = 1 ∧
      ∀ G ⊆ F, leadLow d G ≤ ε * G.card → h * G.card ≤ leadTerm d x G

/-- Optimal uniform success probability at expected cost at most b. -/
def bernValue (n m r : ℕ) (b : ℝ) : ℝ :=
  sSup {q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧ Feasible .bernoulli n m r (1-q) b}

/-- Supremum over all positive tolerances of the finite-test levels. -/
def leadStar (n m r d : ℕ) : ℝ :=
  sSup {h : ℝ | ∃ ε : ℝ, 0 < ε ∧ LeadTest n m r d ε h}

/-- The best uniform projection lower bound at size d. -/
def leadEta (n m r d : ℕ) : ℝ :=
  sSup {c : ℝ | ProjectionBound n m r d c}

end
end MatrixCompletion.Nonadaptive
