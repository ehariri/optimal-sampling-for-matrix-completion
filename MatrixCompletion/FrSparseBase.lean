import MatrixCompletion.Foundations

/-! # A basis adapted to sparse vectors in a column space -/

namespace MatrixCompletion.Nonadaptive.FrSparse
noncomputable section
open Finset Matrix Module Classical

variable {n m r : ℕ}

/-- Row indices where column j is nonzero. -/
def supp (C : Mat n r) (j : Fin r) : Finset (Fin n) :=
  univ.filter fun i => C i j ≠ 0

/-- A normalized change of basis with minimal supports. -/
structure Sparse (U : Mat n r) where
  C : Mat n r
  T : Mat r r
  unit : IsUnit T
  eq : C = U*T
  inj : Function.Injective C.mulVec
  pivot : Fin r → Fin n
  first : ∀ j, IsLeast (↑(supp C j) : Set (Fin n)) (pivot j)
  one : ∀ j, C (pivot j) j = 1
  size : ∀ j, (supp C j).card ≤ n-r+1
  rigid : ∀ j x, (∀ i, i ∉ supp C j → (C *ᵥ x) i = 0) → (C *ᵥ x) (pivot j) = 0 → x = 0
  thin : ∀ H : Finset (Fin n), (univ.filter (fun j => H.card < (supp C j).card)).card ≤
    finrank ℝ (Submodule.span ℝ (C '' ((↑H)ᶜ : Set (Fin n))))

end
end MatrixCompletion.Nonadaptive.FrSparse
