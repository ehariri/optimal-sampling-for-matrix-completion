import MatrixCompletion.FrSparseMin

/-! # Large columns remain independent on the light rows -/

namespace MatrixCompletion.Nonadaptive.FrSparse
noncomputable section
open Finset Matrix Module Classical

variable {n r : ℕ} {C : Mat n r}

/-- Any dependence restricted to rows outside H would replace a large
column by a combination supported inside H. -/
theorem Minimal.thin (h : Minimal C) (H : Finset (Fin n)) :
    (univ.filter (fun j => H.card < (supp C j).card)).card ≤
      finrank ℝ (Submodule.span ℝ (C '' ((↑H)ᶜ : Set (Fin n)))) := by
  let D := univ.filter (fun j => H.card < (supp C j).card)
  let L := ((↑H)ᶜ : Set (Fin n))
  let A := C.submatrix (fun i : L => i.1) id
  let Q := A.submatrix id (fun j : D => j.1)
  have indep : LinearIndependent ℝ Q.col := by
    rw [Fintype.linearIndependent_iff]
    intro y zero
    let x (j : Fin r) := if hj : j ∈ D then y ⟨j,hj⟩ else 0
    have van (i : Fin n) (hi : i ∉ H) : (C *ᵥ x) i = 0 := by
      have at_i := congrFun zero (⟨i,hi⟩ : L)
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at at_i
      change ∑ j, C i j * x j = 0
      rw [← sum_subset (subset_univ D) (fun j _ hj => by simp [x,hj]),
        sum_subtype D (fun j => Iff.rfl)]
      refine Eq.trans (sum_congr rfl fun j _ => ?_) at_i
      change C i j.1 * x j.1 = y j * C i j.1
      simp only [x,dif_pos j.2,mul_comm]
    intro j
    by_contra ne
    have xj : x j.1 ≠ 0 := by simpa [x,j.2] using ne
    have less := h j.1 x xj
    refine (mem_filter.mp j.2).2.not_ge (less.trans (card_le_card ?_))
    intro i hi
    exact by_contra fun no => (mem_filter.mp hi).2 (van i no)
  have card : D.card = Q.rank := by
    rw [Q.rank_eq_finrank_span_cols,← Fintype.card_coe]
    exact linearIndependent_iff_card_eq_finrank_span.mp indep
  have le : Q.rank ≤ A.rank := by
    rw [← Q.rank_transpose,← A.rank_transpose]
    exact Matrix.rank_submatrix_le (fun j : D => j.1) (Equiv.refl L) A.transpose
  have eq : Set.range A.transpose.col = C '' L := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.1,i.2,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  rw [← A.rank_transpose,A.transpose.rank_eq_finrank_span_cols,eq] at le
  exact card.le.trans le

end
end MatrixCompletion.Nonadaptive.FrSparse
