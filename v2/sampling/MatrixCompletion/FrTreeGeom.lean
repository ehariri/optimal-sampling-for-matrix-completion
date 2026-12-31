import MatrixCompletion.BorSpanLists

/-! # A score-independent list certificate for rank-r matrices -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Module SampleReuse
attribute [local instance] rectMatSpace rectMatSingleton

/-- The list can be based on just the mask and its revealed values. Its
certificate is a tangent subspace attached to the target. Each subspace
of the certificate with dimension above nr has large coordinate support. -/
def FrTreeGeom (n m r : ℕ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ (N:ℝ) ≤ Real.exp (3*(r*(n:ℝ))) ∧
    ∃ L : Sample n m → Fin N → Mat n m → Mat n m, (∀ Ω i, Measurable (L Ω i)) ∧
      ∀ X : Mat n m, ∀ S : CompactSVD X r,
        ∃ W : Submodule ℝ (Mat n m), W ≤ tangentSpace S ∧ finrank ℝ W ≤ r*(n+m-r) ∧
          (∀ V : Submodule ℝ (Mat n m), V ≤ W →
            ((finrank ℝ V - r*n : ℕ):ℝ)^2 ≤
              4*(r:ℝ)^2 * ((univ.filter (detects V)).card:ℝ)) ∧
          ∀ Ω : Sample n m, Set.InjOn (sampleProj Ω) (W : Set (Mat n m)) →
            ∃ i, L Ω i (sampleProj Ω X) = X

end
end MatrixCompletion.Nonadaptive
