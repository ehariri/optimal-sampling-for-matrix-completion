import MatrixCompletion.RectFrame
import MatrixCompletion.RectFamily
import MatrixCompletion.RectStack

/-! # Flat-score families with permuted column supports

The long-side row blocks are disjoint over all signs. The short-side
column blocks are disjoint within each group. Permuting the short side
preserves the score vectors and moves the designated rectangles.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Minimax

variable {n m r : ℕ}

/-- Columns seen by a fixed mask in a given set of rows. -/
def observed (Ω : Sample n m) (I : Finset (Fin n)) : Finset (Fin m) :=
  (Ω.filter (fun x => x.1 ∈ I)).image Prod.snd

theorem disjoint_observed (Ω : Sample n m) (I : Finset (Fin n)) (B : Finset (Fin m)) :
    Disjoint Ω (I ×ˢ B) ↔ Disjoint B (observed Ω I) := by
  rw [disjoint_left, disjoint_left]
  constructor
  · rintro h _ hb he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hi⟩ := mem_filter.mp hx
    exact h hx (mem_product.mpr ⟨hi,hb⟩)
  · intro h x hx hb
    obtain ⟨hi,hb⟩ := mem_product.mp hb
    exact h hb (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hi⟩,rfl⟩)

/-- The permutation of the columns is shared by all groups of rows.
The sign indices are also enumerated as a single finite set. -/
structure Geometry (n m r : ℕ) where
  k : ℕ
  many : n ≤ 4*k
  rows : Fin k → Finset (Fin n)
  cols : Fin k → Finset (Fin m)
  disj : ∀ i j, i ≠ j → Disjoint (rows i) (rows j)
  width : ∀ i, (cols i).card ≤ ⌈(m:ℝ)/r⌉₊
  shape : (Fin (n/r) × Fin ((r+1)/2)) ≃ Fin k
  colDisj : ∀ a i j, i ≠ j → Disjoint (cols (shape (a,i))) (cols (shape (a,j)))
  family : Equiv.Perm (Fin m) → HiddenFamily n m r 1
  hit : ∀ σ Ω, hitsAll (family σ).cells Ω ↔
    ∀ i, ¬ Disjoint ((cols i).map σ.toEmbedding) (observed Ω (rows i))

/-- Every observed entry is charged at most once over the row blocks. -/
theorem Geometry.observed_sum (F : Geometry n m r) (Ω : Sample n m) :
    ∑ i, (observed Ω (F.rows i)).card ≤ Ω.card := by
  let C (i : Fin F.k) := Ω.filter (fun x => x.1 ∈ F.rows i)
  have disj : (univ : Finset (Fin F.k)).toSet.PairwiseDisjoint C := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ hi hj =>
      disjoint_left.mp (F.disj i j ne) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  refine (sum_le_sum (g := fun i => (C i).card) fun i _ => card_image_le).trans ?_
  rw [← card_biUnion disj]
  exact card_le_card (biUnion_subset.mpr fun i _ => filter_subset _ Ω)

private def shortPerm {m r : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    (V : LocalizedFrame m r ((r:ℝ)/m) (⌈(m:ℝ)/r⌉₊ : ℝ))
    (σ : Equiv.Perm (Fin m)) :
    LocalizedFrame m r (1*(r:ℝ)/m) (2*m/min (1*(r:ℝ)) (m:ℝ)) := by
  refine ⟨V.U.submatrix σ.symm id,?_,?_,fun i => (V.blocks i).map σ.toEmbedding,?_,?_,?_⟩
  · rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,V.gram,Matrix.submatrix_id_id]
  · intro i
    rw [one_mul]
    exact V.leverage (σ.symm i)
  · intro i j ne
    exact (Finset.disjoint_map σ.toEmbedding).mpr (V.disj i j ne)
  · intro i
    rw [card_map, one_mul, min_eq_left (by exact_mod_cast hrm : (r:ℝ) ≤ m),mul_div_assoc]
    have one : 1 ≤ (m:ℝ)/r := (one_le_div (by positivity)).mpr (by exact_mod_cast hrm)
    have ceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/r)
    exact (V.size i).trans (by linarith only [one,ceil])
  · intro i x hx
    exact V.supp i (σ.symm x) (fun h => hx (mem_map.mpr ⟨_,h,σ.apply_symm_apply x⟩))

/-- For every tall orientation and rank, one fixed collection of row and
column sets yields flat-score families for every column permutation. -/
theorem geometry_cells (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) :
    ∃ F : Geometry n m r, ∀ σ, ∃ e : Fin F.k ≃ Fin (F.family σ).k,
      ∀ i, (F.family σ).cells (e i) = F.rows i ×ˢ (F.cols i).map σ.toEmbedding := by
  have frames (d : ℕ) (lo : r ≤ d) (hi : d < 2*r) :
      Nonempty (LocalizedFrame d r ((r:ℝ)/d) 2) := by
    obtain ⟨F⟩ := localized_frame hr lo
    have two : ⌈(d:ℝ)/r⌉₊ ≤ 2 := by
      apply Nat.ceil_le.mpr
      apply (div_le_iff₀ (by positivity : (0:ℝ) < r)).mpr
      exact_mod_cast hi.le
    exact ⟨⟨F.U,F.gram,F.leverage,F.blocks,F.disj,
      fun i => (F.size i).trans (by exact_mod_cast two),F.supp⟩⟩
  obtain ⟨U⟩ := stacked_frame hr (hrm.trans hmn) frames
  obtain ⟨V⟩ := localized_frame hr hrm
  let k := (n/r)*((r+1)/2)
  let e : Fin k ≃ (Fin (n/r) × Fin ((r+1)/2)) :=
    (Fintype.equivFinOfCardEq (by simp [k])).symm
  let rows (i : Fin k) := U.blocks (e i).1 (e i).2
  let cols (i : Fin k) := V.blocks (e i).2
  let family (σ : Equiv.Perm (Fin m)) :=
    combinedFamily hr hrm hmn (le_refl (1:ℝ)) U (shortPerm hr hrm V σ) e
  refine ⟨⟨k,?_,rows,cols,?_,?_,e.symm,?_,family,?_⟩,?_⟩
  · exact (le_max_left n m).trans (family 1).many
  · intro i j ne
    exact U.disj _ _ _ _ (fun h => ne (e.injective h))
  · intro i
    exact_mod_cast V.size (e i).2
  · intro a i j ne
    simpa only [cols,Equiv.apply_symm_apply] using V.disj i j ne
  · intro σ Ω
    change (¬ ∃ i : Fin k, Disjoint Ω (rows i ×ˢ (cols i).map σ.toEmbedding)) ↔ _
    simp only [not_exists,disjoint_observed]
  · exact fun σ => ⟨Equiv.refl _, fun _ => rfl⟩

theorem geometry (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) : Nonempty (Geometry n m r) := by
  obtain ⟨F,_⟩ := geometry_cells hr hrm hmn
  exact ⟨F⟩

end
end MatrixCompletion.Nonadaptive
