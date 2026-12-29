import MatrixCompletion.HigherEntryCore
import MatrixCompletion.GridTall

/-! # Equal-sized column blocks in the tall grid -/
namespace MatrixCompletion.Nonadaptive.Tall
noncomputable section
open Finset Classical Matrix Leverage Grid

variable {n m r h d w s : ℕ}

structure Layout (n m r h d w s : ℕ) where
  e : (Fin h ⊕ Fin r) ≃ Fin n
  pad : d ≤ r
  col : Fin s ↪ Fin m
  J : Fin r → Finset (Fin s)
  size : ∀ a, (J a).card = w
  part : ∀ a b, a ≠ b → Disjoint (J a) (J b)
  cover : ∀ j, ∃ a, j ∈ J a

def layout (eq : h+r=n) (pad : d ≤ r) (sm : r*w ≤ m) :
    Layout n m r h d w (r*w) := by
  let g : (Fin r × Fin w) ≃ Fin (r*w) := Fintype.equivFinOfCardEq (by simp)
  let f (a : Fin r) : Fin w ↪ Fin (r*w) :=
    ⟨fun b => g (a,b),fun _ _ e => (Prod.mk.inj (g.injective e)).2⟩
  refine ⟨Fintype.equivFinOfCardEq (by simp [eq]),pad,Fin.castLEEmb sm,
    fun a => univ.map (f a), fun _ => by simp,?_,?_⟩
  · intro a b hab
    refine disjoint_left.mpr fun x ha hb => ?_
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    obtain ⟨j,_,he⟩ := mem_map.mp hb
    exact hab (Prod.mk.inj (g.injective he.symm)).1
  · intro j
    obtain ⟨⟨a,b⟩,rfl⟩ := g.surjective j
    exact ⟨a,mem_map.mpr ⟨b,mem_univ _,rfl⟩⟩

abbrev Perm (s : ℕ) := Equiv.Perm (Fin s)

def idx (d h : ℕ) : Fin (d*h) ≃ Fin d × Fin h :=
  (Fintype.equivFinOfCardEq (by simp)).symm

variable (L : Layout n m r h d w s) (σ : Perm s)

def slice (a : Fin r) : Finset (Fin m) :=
  ((L.J a).map σ.toEmbedding).map L.col

theorem slice_disj (a b : Fin r) (ne : a ≠ b) : Disjoint (slice L σ a) (slice L σ b) :=
  (disjoint_map _).mpr ((disjoint_map _).mpr (L.part a b ne))

theorem slice_row {a : Fin r} {j : Fin m} (hj : j ∈ slice L σ a) (b : Fin r) :
    j ∈ slice L σ b ↔ a = b := by
  constructor
  · exact fun hb => by_contra fun ne => disjoint_left.mp (slice_disj L σ _ _ ne) hj hb
  · rintro rfl
    exact hj

theorem slice_cover (j : Fin m) :
    (∃ a, j ∈ slice L σ a) ↔ j ∈ univ.map L.col := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨u,_,rfl⟩ := mem_map.mp ha
    exact mem_map.mpr ⟨u,mem_univ _,rfl⟩
  · intro hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    obtain ⟨a,ha⟩ := L.cover (σ.symm i)
    exact ⟨a,mem_map.mpr ⟨i,mem_map.mpr ⟨_,ha,σ.apply_symm_apply i⟩,rfl⟩⟩

def row (i : Fin h) : Fin n := L.e (.inl i)

def block (i : Fin (d*h)) : Sample n m :=
  {row L (idx d h i).2} ×ˢ slice L σ (Fin.castLE L.pad (idx d h i).1)

theorem disj (i j : Fin (d*h)) (ne : i ≠ j) : Disjoint (block L σ i) (block L σ j) := by
  refine disjoint_left.mpr ?_
  intro p hi hj
  obtain ⟨ai,bi⟩ := mem_product.mp hi
  obtain ⟨aj,bj⟩ := mem_product.mp hj
  apply ne
  apply (idx d h).injective
  apply Prod.ext
  · exact Fin.castLE_inj.mp ((slice_row L σ bi _).mp bj)
  · exact Sum.inl.inj (L.e.injective ((mem_singleton.mp ai).symm.trans (mem_singleton.mp aj)))

def W : Mat m r := fun j a => if j ∈ slice L σ a then 1 else 0

theorem gramW : (W L σ).transpose * W L σ = (w:ℝ) • (1 : Mat r r) := by
  ext a b
  by_cases hab : a = b
  · subst b
    have eq (j) : W L σ j a * W L σ j a = if j ∈ slice L σ a then 1 else 0 := by
      unfold W
      split <;> simp
    simp only [Matrix.mul_apply,Matrix.transpose_apply,eq,sum_boole,filter_mem_eq_inter,
      univ_inter,slice,card_map,L.size,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
  · simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,Matrix.one_apply,
      if_neg hab,smul_zero]
    apply sum_eq_zero
    intro j _
    by_cases hj : j ∈ slice L σ a
    · simp [W,hj,(slice_row L σ hj b).not.mpr hab]
    · simp [W,hj]

theorem scoreW (j : Fin m) : (∑ a, (W L σ j a)^2) =
    if j ∈ univ.map L.col then (1:ℝ) else 0 := by
  split
  · next h =>
      obtain ⟨a,ha⟩ := (slice_cover L σ j).mpr h
      simp [W,slice_row L σ ha]
  · next h =>
      have eq : ∀ a, j ∉ slice L σ a := fun a ha => h ((slice_cover L σ j).mp ⟨a,ha⟩)
      simp [W,eq]

theorem read_row {a : Fin r} {j : Fin m} (hj : j ∈ slice L σ a) (Y : Mat n r) (i : Fin n) :
    (Y * (W L σ).transpose) i j = Y i a := by
  simp [Matrix.mul_apply,W,slice_row L σ hj]

end
end MatrixCompletion.Nonadaptive.Tall
