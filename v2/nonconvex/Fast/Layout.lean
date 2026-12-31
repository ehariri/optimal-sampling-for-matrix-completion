import Fast.TraceGraph
import Fast.PatternCount

/-!
# From an oriented trace to exact label patterns

A layout orders the two ends of each occurrence by row and column.
Either cross-block orientation in the dilation is allowed.
-/

noncomputable section
namespace Fast
open Finset TraceGraph
open scoped Classical

structure Layout (G : Graph) (X Y : Type*) where
  ids : (X ⊕ Y) ≃ Fin (G.n + 1)
  row : Fin G.s → X
  col : Fin G.s → Y
  ends : ∀ i, (G.edge i).ends =
    {(ids (Sum.inl (row i))).val, (ids (Sum.inr (col i))).val}

namespace Layout
variable {G : Graph} {X Y : Type*} (d : Layout G X Y) {c : ℕ}

def pin := d.ids.symm 0

theorem inj_row (h : G.Good c) : Set.InjOn d.row ↑G.chosen := by
  intro i hi j hj he
  apply h.matching (d.ids (.inl (d.row i))).val i hi j hj
  · rw [d.ends]; simp
  · rw [d.ends, he]; simp

theorem inj_col (h : G.Good c) : Set.InjOn d.col ↑G.chosen := by
  intro i hi j hj he
  apply h.matching (d.ids (.inr (d.col i))).val i hi j hj
  · rw [d.ends]; simp
  · rw [d.ends, he]; simp

theorem simple (h : G.Good c) : Palette.SimpleOn d.row d.col G.chosen := by
  intro i hi j hr hc
  by_contra hn
  apply h.no_parallel hi (Ne.symm hn)
  rw [d.ends, d.ends, hr, hc]

variable [Fintype X] [Fintype Y]

theorem symbols (d : Layout G X Y) : Fintype.card (X ⊕ Y) = G.n + 1 :=
  (Fintype.card_congr d.ids).trans (Fintype.card_fin _)

variable {L I : Type*} [Fintype L]

def code (a : X ⊕ Y → L) (m : ℕ) : ℕ :=
  if hm : m < G.n+1 then
    (Fintype.equivFin L (a (d.ids.symm ⟨m, hm⟩))).val
  else 0

omit [Fintype X] [Fintype Y] in
@[simp] theorem code_id (a : X ⊕ Y → L) (z : X ⊕ Y) :
    d.code a (d.ids z).val = (Fintype.equivFin L (a z)).val := by
  simp [code, (d.ids z).isLt]

theorem count_labels (a : X ⊕ Y → L) :
    (G.labels (d.code a)).card = Patterns.classes (Setoid.ker a) := by
  let B := fun l : L => (Fintype.equivFin L l).val
  have hinj : Function.Injective B := fun _ _ h =>
    (Fintype.equivFin L).injective (Fin.ext h)
  have heq : G.labels (d.code a) = (univ.image a).image B := by
    rw [Graph.labels, image_image]
    ext n
    constructor
    · intro hn
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
      let j : Fin (G.n + 1) := ⟨m, mem_range.mp hm⟩
      refine mem_image.mpr ⟨d.ids.symm j, mem_univ _, ?_⟩
      simpa only [Equiv.apply_symm_apply] using (d.code_id a (d.ids.symm j)).symm
    · intro hn
      obtain ⟨z,_,rfl⟩ := mem_image.mp hn
      exact mem_image.mpr ⟨(d.ids z).val, mem_range.mpr (d.ids z).isLt, d.code_id _ _⟩
  rw [heq, card_image_of_injective _ hinj, Patterns.classes_ker]

omit [Fintype X] [Fintype Y] in
theorem pair_code (a : X ⊕ Y → L) (i : Fin G.s) :
    Edge.code (d.code a) (G.edge i) =
      {(Fintype.equivFin L (a (.inl (d.row i)))).val,
       (Fintype.equivFin L (a (.inr (d.col i)))).val} := by
  have eq : Edge.code (d.code a) (G.edge i) = (G.edge i).ends.image (d.code a) := by
    simp [Edge.code, Edge.ends]
  rw [eq, d.ends]; simp

theorem excess (h : G.Good c) (a : X ⊕ Y → L) [DecidableEq I] (f : Fin G.s → I)
    (hf : ∀ i j, f i = f j → a (.inl (d.row i)) = a (.inl (d.row j)) ∧
        a (.inr (d.col i)) = a (.inr (d.col j))) :
    Patterns.classes (Setoid.ker a) + G.s ≤
      (univ.image f).card + Fintype.card (X ⊕ Y) + c := by
  have hcard : (G.pairs (d.code a)).card ≤ (univ.image f).card := by
    rw [Graph.pairs_eq, ← Patterns.classes_ker, ← Patterns.classes_ker]
    let y := fun i => Edge.code (d.code a) (G.edge i)
    have hy : ∀ i j, f i = f j → y i = y j := by
      intro i j hij
      obtain ⟨h₁,h₂⟩ := hf i j hij
      unfold y
      rw [d.pair_code, d.pair_code, h₁,h₂]
    let q : Quotient (Setoid.ker f) → Quotient (Setoid.ker y) :=
      Quotient.map' id (fun {i j} hij => hy i j hij)
    apply Nat.card_le_card_of_surjective q
    intro x
    obtain ⟨i,rfl⟩ := Quotient.mk_surjective x
    exact ⟨Quotient.mk _ i, rfl⟩
  have hb := h.budget (d.code a)
  rw [d.count_labels] at hb
  rw [d.symbols]
  omega

end Layout
end Fast
