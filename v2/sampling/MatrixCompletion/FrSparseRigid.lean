import MatrixCompletion.FrSparseMin

/-! # Rigidity and column size in the sparse chart -/

namespace MatrixCompletion.Nonadaptive.FrSparse
noncomputable section
open Finset Matrix Module Classical

variable {n r : ℕ} {C : Mat n r} {j : Fin r} {p : Fin n}

private theorem proper (h : Minimal C) (x : Fin r → ℝ)
    (van : ∀ i, i ∉ supp C j → (C *ᵥ x) i = 0)
    (mem : p ∈ supp C j) (zero : (C *ᵥ x) p = 0) : x j = 0 := by
  by_contra ne
  apply (h j x ne).not_gt
  apply card_lt_card
  constructor
  · intro i hi
    exact by_contra fun no => (mem_filter.mp hi).2 (van i no)
  · exact fun sub => (mem_filter.mp (sub mem)).2 zero

theorem Minimal.rigid (h : Minimal C) (inj : Function.Injective C.mulVec)
    (mem : p ∈ supp C j) (x : Fin r → ℝ) (van : ∀ i, i ∉ supp C j → (C *ᵥ x) i = 0)
    (zero : (C *ᵥ x) p = 0) : x = 0 := by
  have xj := proper h x van mem zero
  apply inj
  rw [mulVec_zero]
  funext i
  by_contra ne
  change (C *ᵥ x) i ≠ 0 at ne
  have hin : i ∈ supp C j := by_contra fun no => ne (van i no)
  let z := C i j / (C *ᵥ x) i
  let y := Pi.single j (1:ℝ) - z • x
  have form (a : Fin n) : (C *ᵥ y) a = C a j - z * (C *ᵥ x) a := by
    simp only [y,mulVec_sub,mulVec_smul,mulVec_single_one,Pi.sub_apply,col_apply,
      Pi.smul_apply,smul_eq_mul]
  have vanish (a : Fin n) (ha : a ∉ supp C j) : (C *ᵥ y) a = 0 := by
    have ca : C a j = 0 := not_ne_iff.mp fun nz => ha (mem_filter.mpr ⟨mem_univ _,nz⟩)
    rw [form,van a ha,ca,mul_zero,sub_zero]
  have kill : (C *ᵥ y) i = 0 := by rw [form,div_mul_cancel₀ _ ne,sub_self]
  have bad := proper h y vanish hin kill
  simp [y,xj] at bad

theorem Minimal.size (h : Minimal C) (inj : Function.Injective C.mulVec)
    (mem : p ∈ supp C j) : (supp C j).card ≤ n-r+1 := by
  let T := insert p (supp C j)ᶜ
  let A := C.submatrix (fun i : T => i.1) id
  have iso : Function.Injective A.mulVecLin := by
    intro x y eq
    have zero (i) (hi : i ∈ T) : (C *ᵥ (x-y)) i = 0 := by
      have z : A.mulVecLin (x-y) = 0 := by rw [map_sub,eq,sub_self]
      exact congrFun z ⟨i,hi⟩
    exact sub_eq_zero.mp (h.rigid inj mem (x-y)
      (fun i hi => zero i (mem_insert_of_mem (mem_compl.mpr hi))) (zero p (mem_insert_self _ _)))
  have dim := LinearMap.finrank_le_finrank_of_injective iso
  simp only [finrank_pi,Fintype.card_fin,Fintype.card_coe] at dim
  have sub : (supp C j).card ≤ n := by simpa using card_le_univ (supp C j)
  have out : p ∉ (supp C j)ᶜ := notMem_compl.mpr mem
  rw [show T = insert p (supp C j)ᶜ from rfl,card_insert_of_notMem out,card_compl,
    Fintype.card_fin] at dim
  omega

end
end MatrixCompletion.Nonadaptive.FrSparse
