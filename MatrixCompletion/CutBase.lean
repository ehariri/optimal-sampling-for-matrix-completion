import MatrixCompletion.NACharacterization
import MatrixCompletion.NAClass

/-! # Finite projection tests for sampling and exact recovery

The family consists of targets sharing one pair of score vectors. There
is no restriction on how often a projected value occurs in that family.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage

/-- All targets in a finite test are admissible at this score profile. -/
def InProfile {n m : ℕ} (r : ℕ) (z : Scores n m) (F : Finset (Mat n m)) : Prop :=
  ∀ X ∈ F, ∃ S : CompactSVD X r, scores S = z

/-- One cut of the allocation problem. The projection includes zero entries. -/
def ObservationCut {n m : ℕ} (w : Weight n m) (q : ℝ) (G : Finset (Mat n m)) : Prop :=
  q * G.card ≤ ∑ Ω, w Ω * (G.image (sampleProj Ω)).card

/-- The inclusion vector can depend on the finite test, but is shared
by all its subfamilies. An empty test only imposes a nonnegative budget. -/
def BernCuts (n m r : ℕ) (δ b : ℝ) : Prop :=
  ∀ z : Scores n m, Realized r z → ∀ F : Finset (Mat n m), InProfile r z F →
    ∃ p : Entry n m → ℝ, (∀ e, 0 ≤ p e) ∧ (∀ e, p e ≤ 1) ∧
      (∑ e, p e) ≤ b ∧ ∀ G ⊆ F, ObservationCut (bern p) (1-δ) G

/-- A uniform positive lower bound for the sum of projection ratios at
size d. Division is cleared to include the empty test automatically. -/
def ProjectionBound (n m r d : ℕ) (c : ℝ) : Prop :=
  ∀ z : Scores n m, ∀ G : Finset (Mat n m), InProfile r z G →
    c * G.card ≤ ∑ Ω : Sample n m, if Ω.card = d then
      ((G.image (sampleProj Ω)).card : ℝ) else 0

end
end MatrixCompletion.Nonadaptive
