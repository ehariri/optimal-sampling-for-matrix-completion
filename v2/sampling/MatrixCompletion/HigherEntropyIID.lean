import MatrixCompletion.HigherEntropyCompose
import MatrixCompletion.BorSecond

/-! # Measurable two-batch recovery from the normalized score sum -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r D k : ℕ} {a : ℝ}

/-- Two batches with the same per-entry law give one Borel decision rule on the
entire ordered record. This applies at all log-success values from 16r to rn. -/
theorem borel_iid_large (h : BorTangentLists n m r D 14)
    (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (hD : (D:ℝ) ≤ 2*(r*(n:ℝ)))
    (ha : 16*(r:ℝ) ≤ a) (hu : a ≤ r*(n:ℝ))
    (hk : 2*(r*(n:ℝ)) * (8 + Real.log ((r*(n:ℝ))/a)) ≤ k) :
    ∀ z, Realized r z → ∃ π : Law n m, ∃ A : (Fin (k+k) → Entry n m) → BorRule n m,
      ∀ X (S : CompactSVD X r), scores S = z →
        Real.exp (-a/2) ≤ ∑ x, (∏ j, π.prob (x j)) * (A x).success (univ.image x) X := by
  apply Entropy.borel_iid_via _ h hr hrm hmn hD ha hu hk
  intro N L B p z hN size hL hr hB dom k Ω F hF
  exact borel_second_batch hN size hL hr hB dom k Ω F hF

end
end MatrixCompletion.Nonadaptive
