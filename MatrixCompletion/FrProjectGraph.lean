import MatrixCompletion.FrProjectTests

/-! # Relabelling the restricted column -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset

private theorem permute_matching {A B : Finset (Fin 4)}
    (ha : A.card = 2) (hb : B.card = 2) (d : Disjoint A B) :
    ∃ R : Equiv.Perm (Fin 4), A = {R 0,R 2} ∧ B = {R 1,R 3} := by
  obtain ⟨a,c,ac,rfl⟩ := card_eq_two.mp ha
  obtain ⟨b,e,be,rfl⟩ := card_eq_two.mp hb
  have ab : a ≠ b := fun eq => (disjoint_left.mp d) (mem_insert_self ..) (by simp [eq])
  have ae : a ≠ e := fun eq => (disjoint_left.mp d) (mem_insert_self ..) (by simp [eq])
  have cb : c ≠ b := fun eq => (disjoint_left.mp d) (mem_insert_of_mem (mem_singleton_self _))
    (by simp [eq])
  have ce : c ≠ e := fun eq => (disjoint_left.mp d) (mem_insert_of_mem (mem_singleton_self _))
    (by simp [eq])
  let f : Fin 4 → Fin 4 := ![a,b,c,e]
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,ac,be,ab,ae,cb,ce,Ne.symm ac,Ne.symm be,Ne.symm ab,Ne.symm ae,Ne.symm cb,Ne.symm ce]
  exact ⟨Equiv.ofBijective f inj.bijective_of_finite,rfl,rfl⟩

private theorem ordered_pair {a b i j : Fin 4} (h : ({i,j} : Finset _) = {a,b})
    (ij : i < j) (ab : a < b) : i = a ∧ j = b := by
  have hi : i ∈ ({a,b} : Finset _) := h ▸ mem_insert_self ..
  have hj : j ∈ ({a,b} : Finset _) := h ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at hi hj
  omega

theorem normalize_edges (P : Finset (Finset (Fin 4)))
    (two : ∀ A ∈ P, A.card = 2)
    (thin : P.card ≤ 2 ∨ ∃ i, ∀ A ∈ P, i ∈ A) :
    ∃ (R : Equiv.Perm (Fin 4)) (star : Bool),
      ∀ i j, i < j → ({R i,R j} : Finset _) ∈ P → allowed star i j := by
  by_cases hit : ∃ i, ∀ A ∈ P, i ∈ A
  · obtain ⟨i,hi⟩ := hit
    let R := Equiv.swap (0:Fin 4) i
    refine ⟨R,true,fun a b ab h => ?_⟩
    have mem : R 0 ∈ ({R a,R b} : Finset _) := by simpa only [R,Equiv.swap_apply_left] using hi _ h
    rw [mem_insert,mem_singleton] at mem
    have : 0 = a ∨ 0 = b := mem.imp (fun e => R.injective e) (fun e => R.injective e)
    change a = 0
    omega
  have sz := thin.resolve_right hit
  push_neg at hit
  obtain ⟨A,ha,_⟩ := hit 0
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < A.card by rw [two A ha]; decide)
  obtain ⟨B,hb,hn⟩ := hit u
  have ne : A ≠ B := fun e => hn (e ▸ hu)
  have seteq : ({A,B} : Finset _) = P := by
    apply eq_of_subset_of_card_le
    · exact insert_subset ha (singleton_subset_iff.mpr hb)
    · simpa [ne] using sz
  have dis : Disjoint A B := by
    by_contra no
    obtain ⟨i,ha',hb'⟩ := not_disjoint_iff.mp no
    obtain ⟨D,hd,bad⟩ := hit i
    rw [← seteq,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl <;> contradiction
  obtain ⟨R,r,s⟩ := permute_matching (two _ ha) (two _ hb) dis
  refine ⟨R,false,fun i j ij h => ?_⟩
  rw [← seteq,mem_insert,mem_singleton,r,s] at h
  have aux {a b : Fin 4} (e : ({R i,R j} : Finset _) = {R a,R b}) (ab : a < b) :
      i = a ∧ j = b := by
    apply ordered_pair _ ij ab
    apply image_injective R.injective
    simp only [image_insert,image_singleton,e]
  exact h.imp (fun e => aux e (by decide)) (fun e => aux e (by decide))

/-- Rows of a column in the original labelling. -/
def column (Ω : Sample 4 2) (j : Fin 2) := univ.filter (fun i => (i,j) ∈ Ω)

/-- Only positive-mass masks with two entries in the selected column
contribute to this collection. -/
def used (w : Weight 4 2) (j : Fin 2) :=
  (univ.filter (fun Ω => 0 < w Ω ∧ (column Ω j).card = 2)).image (fun Ω => column Ω j)

theorem normalize_law {w : Weight 4 2} (fixed : Fixed w 4) (j : Fin 2)
    (thin : (used w j).card ≤ 2 ∨ ∃ i, ∀ A ∈ used w j, i ∈ A) :
    ∃ (R : Equiv.Perm (Fin 4)) (C : Equiv.Perm (Fin 2)) (star : Bool),
      respects R C (fun Ω => 0 < w Ω) (allowed star) := by
  have two : ∀ A ∈ used w j, A.card = 2 := by
    intro A ha
    obtain ⟨Ω,hΩ,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hΩ).2.2
  obtain ⟨R,star,h⟩ := normalize_edges _ two thin
  let C := Equiv.swap (0:Fin 2) j
  refine ⟨R,C,star,fun Ω hp => ⟨fixed Ω hp.ne',?_⟩⟩
  intro i k ik e
  have eq : column Ω j = {R i,R k} := by
    have f : column Ω j = (rows R C Ω 0).image R := by
      ext a
      obtain ⟨z,rfl⟩ := R.surjective a
      simp [column,R.injective.eq_iff,C]
    rw [f,e,image_insert,image_singleton]
  apply h i k ik
  refine mem_image.mpr ⟨Ω,mem_filter.mpr ⟨mem_univ _,hp,?_⟩,eq⟩
  rw [eq]
  simp [R.injective.ne ik.ne]

end
end MatrixCompletion.Nonadaptive.Four
