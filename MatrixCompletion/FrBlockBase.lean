import MatrixCompletion.FixPairs

/-! # Equally sized blocks for the two incidence counts -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical

/-- A collection of r disjoint blocks of equal size a among n labels. -/
structure FrBlock (n r a : ℕ) where
  sets : Fin r → Finset (Fin n)
  size : ∀ i, (sets i).card = a
  disj : ∀ i j, i ≠ j → Disjoint (sets i) (sets j)

namespace FrBlock
variable {n m r a b : ℕ}

theorem exists_of_fit (fit : r*a ≤ n) : Nonempty (FrBlock n r a) := by
  obtain ⟨f⟩ : Nonempty ((Fin r × Fin a) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using fit)
  let row (i : Fin r) : Fin a ↪ Fin n :=
    ⟨fun j => f (i,j),fun _ _ eq => (Prod.mk.inj (f.injective eq)).2⟩
  refine ⟨fun i => univ.map (row i),fun _ => by simp,?_⟩
  intro i j ne
  refine disjoint_left.mpr ?_
  intro z hi hj
  obtain ⟨k,_,rfl⟩ := mem_map.mp hi
  obtain ⟨l,_,eq⟩ := mem_map.mp hj
  exact ne (Prod.mk.inj (f.injective eq.symm)).1

variable (S : FrBlock n r a) (T : FrBlock m r b)

/-- Pull a fixed partition back along a permutation of the labels. -/
def relabel (σ : Equiv.Perm (Fin n)) : FrBlock n r a where
  sets i := (S.sets i).map σ.symm.toEmbedding
  size i := by rw [card_map,S.size]
  disj i j ne := (disjoint_map _).mpr (S.disj i j ne)

@[simp] theorem mem_relabel (σ : Equiv.Perm (Fin n)) (i : Fin r) (u : Fin n) :
    u ∈ (S.relabel σ).sets i ↔ σ u ∈ S.sets i := by
  simp [relabel]

/-- Every active label must be observed within its own block. -/
def Covered (Ω : Sample n m) : Prop :=
  ∀ i, CoversActive (S.sets i) (T.sets i) Ω

end FrBlock

end
end MatrixCompletion.Nonadaptive
