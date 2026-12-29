import MatrixCompletion.NAHiddenBase

/-! # Coverage of a rank-one support -/

namespace MatrixCompletion.Nonadaptive

/-- Every active row and every active column is incident to an observation
whose two coordinates lie in the support of the matrix. -/
def CoversActive {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m))
    (Ω : Sample n m) : Prop :=
  (∀ i ∈ S, ∃ j ∈ T, (i,j) ∈ Ω) ∧ (∀ j ∈ T, ∃ i ∈ S, (i,j) ∈ Ω)

end MatrixCompletion.Nonadaptive
