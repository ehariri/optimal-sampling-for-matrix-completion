import MatrixCompletion.NAIncoherentGeometry
import MatrixCompletion.NAHiddenBase

/-! # Disjoint cells in the column side of an incoherent experiment -/

namespace MatrixCompletion.Nonadaptive
open Finset Classical

/-- A family of disjoint column blocks of width at most w. -/
structure FrCover (m h w : ℕ) where
  blocks : Fin h → Finset (Fin m)
  disj : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j)
  width : ∀ i, (blocks i).card ≤ w

namespace FrCover
variable {n m h w : ℕ} (F : FrCover m h w)

def cell (σ : Equiv.Perm (Fin m)) (u : Fin n × Fin h) : Sample n m :=
  ({u.1} : Finset _) ×ˢ ((F.blocks u.2).map σ.toEmbedding)

def hits (σ : Equiv.Perm (Fin m)) (Ω : Sample n m) : Prop :=
  ∀ u, ¬ Disjoint Ω (F.cell σ u)

theorem cell_disjoint (σ : Equiv.Perm (Fin m)) (u v : Fin n × Fin h) (ne : u ≠ v) :
    Disjoint (F.cell σ u) (F.cell σ v) := by
  refine disjoint_left.mpr fun e eq eq' => ?_
  simp only [cell,mem_product,mem_singleton] at eq eq'
  have neq : u.2 ≠ v.2 := fun h => ne (Prod.ext (eq.1.symm.trans eq'.1) h)
  exact disjoint_left.mp ((disjoint_map σ.toEmbedding).mpr (F.disj _ _ neq)) eq.2 eq'.2

theorem hits_mono (σ : Equiv.Perm (Fin m)) :
    Monotone (F.hits (n := n) σ) := by
  intro A B sub h u d
  exact h u (Disjoint.mono_left sub d)

end FrCover
end MatrixCompletion.Nonadaptive

