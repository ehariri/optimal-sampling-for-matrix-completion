import MatrixCompletion.FrEntryUpMiddle

/-!
# Ordered lists with a certificate of descent

Histories are stored in reverse order. Thus adjoining the next draw is
Fin.cons, and the dimension at a history can use the entire prefix.
The list and the law depend only on the supplied bounds. A separate
dimension certificate is allowed for each compatible target.
-/

namespace MatrixCompletion.Nonadaptive.FrUpper
noncomputable section
open Finset Classical Leverage Minimax
attribute [local instance] rectMatSpace rectMatSingleton

/-- The ordered-list hypothesis. At dimension zero the target occurs on
the Borel list. Unused slots can be filled by arbitrary repeated outputs.
The two descent bounds are stated separately to allow their independent use. -/
def OrderedLists (n m r : ℕ) (α : ℝ) : Prop :=
  ∀ (u : Fin n → ℝ) (v : Fin m → ℝ), (∑ i, u i) ≤ α*r → (∑ j, v j) ≤ α*r →
    EnvelopeRealized r u v →
    ∃ π : Law n m,
      (∀ e : Entry n m, min (u e.1) 1 + min (v e.2) 1 ≤ 4*B n m r α * π.prob e) ∧
    ∃ N : ℕ, 0 < N ∧ (N:ℝ) ≤ Real.exp (3*(r*(n:ℝ))) ∧
    ∃ F : ∀ k : ℕ, (Fin k → Entry n m) → Fin N → Mat n m → Mat n m,
      (∀ k x i, Measurable (F k x i)) ∧
      ∀ X : Mat n m, ∀ S : CompactSVD X r,
        (∀ i, (scores S).1 i ≤ u i) → (∀ j, (scores S).2 j ≤ v j) →
        ∃ d : ∀ k : ℕ, (Fin k → Entry n m) → ℕ,
          (∀ x, d 0 x ≤ r*(n+m-r)) ∧
          (∀ k x i, d (k+1) (Fin.cons i x) ≤ d k x) ∧
          (∀ k x, (d k x:ℝ)/(4*B n m r α) ≤
            ∑ i, if d (k+1) (Fin.cons i x) < d k x then π.prob i else 0) ∧
          (∀ k x, ((d k x - r*n : ℕ):ℝ)^2 / (8*((r:ℝ)*n)^2) ≤
            ∑ i, if d (k+1) (Fin.cons i x) < d k x then π.prob i else 0) ∧
          ∀ k x, d k x = 0 → ∃ i, F k x i (sampleProj (univ.image x) X) = X

end
end MatrixCompletion.Nonadaptive.FrUpper
