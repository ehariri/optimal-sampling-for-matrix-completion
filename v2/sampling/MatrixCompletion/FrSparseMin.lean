import MatrixCompletion.FrSparseBase

/-! # Minimal column support by an exchange argument

Among all bases choose one of least total support. Replacing a column
by a linear combination with nonzero coefficient at that column preserves
invertibility. This minimizes the support in each such direction.
-/

namespace MatrixCompletion.Nonadaptive.FrSparse
noncomputable section
open Finset Matrix Module Classical

variable {n r : ℕ}

def Minimal (C : Mat n r) : Prop :=
  ∀ (j : Fin r) (x : Fin r → ℝ), x j ≠ 0 →
    (supp C j).card ≤ (univ.filter fun i => (C *ᵥ x) i ≠ 0).card

private theorem exchange (T : Mat r r) (unit : IsUnit T) (j : Fin r)
    (x : Fin r → ℝ) (ne : x j ≠ 0) : IsUnit (T.updateCol j (T *ᵥ x)) := by
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← cramer_apply,cramer_eq_adjugate_mulVec,
    mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det T).mp unit)) ne

private theorem exists_minimal (U : Mat n r) : ∃ T : Mat r r, IsUnit T ∧ Minimal (U*T) := by
  let wt (T : Mat r r) := ∑ j, (supp (U*T) j).card
  have has : ∃ d : ℕ, ∃ T : Mat r r, IsUnit T ∧ wt T = d :=
    ⟨_,1,isUnit_one,rfl⟩
  obtain ⟨T,hT,g⟩ := Nat.find_spec has
  refine ⟨T,hT,fun j x ne => ?_⟩
  let T' := T.updateCol j (T *ᵥ x)
  have rep : U*T' = (U*T).updateCol j ((U*T) *ᵥ x) := by
    unfold T'
    rw [mul_updateCol,mulVec_mulVec]
  have same (i) (hi : i ≠ j) : supp (U*T') i = supp (U*T) i := by
    ext k
    simp [supp,rep,hi]
  have newcol : supp (U*T') j = univ.filter fun i => ((U*T) *ᵥ x) i ≠ 0 := by
    ext k
    simp [supp,rep]
  rw [← newcol]
  by_contra! lt
  have decrease : wt T' < wt T := by
    apply sum_lt_sum _ ⟨j,mem_univ _,lt⟩
    intro i _
    by_cases hi : i = j
    · exact hi.symm ▸ lt.le
    · rw [same _ hi]
  exact Nat.find_min has (g ▸ decrease) ⟨T',exchange _ hT _ x ne,rfl⟩

private theorem normalized {C : Mat n r} (min : Minimal C) (a : Fin r → ℝ)
    (ha : ∀ j, a j ≠ 0) :
    Minimal (C*diagonal a) ∧ ∀ j, supp (C*diagonal a) j = supp C j := by
  have eq (j) : supp (C*diagonal a) j = supp C j := by
    ext i
    simp [supp,Matrix.mul_diagonal,ha]
  refine ⟨fun j x ne => ?_,eq⟩
  rw [eq,← mulVec_mulVec]
  apply min
  rw [mulVec_diagonal]
  exact mul_ne_zero (ha j) ne

theorem change_inj {U : Mat n r} (gram : U.transpose*U = 1) (T : Mat r r)
    (unit : IsUnit T) : Function.Injective (U*T).mulVec := by
  intro x y h
  have hh := congrArg U.transpose.mulVec h
  rw [mulVec_mulVec,mulVec_mulVec,← Matrix.mul_assoc,gram,Matrix.one_mul] at hh
  exact mulVec_injective_iff_isUnit.mpr unit hh

theorem normalized_minimal (U : Mat n r) (gram : U.transpose*U = 1) :
    ∃ (T : Mat r r) (p : Fin r → Fin n), IsUnit T ∧ Minimal (U*T) ∧
      (∀ j, IsLeast (↑(supp (U*T) j) : Set (Fin n)) (p j)) ∧
      ∀ j, (U*T) (p j) j = 1 := by
  obtain ⟨T,unit,mini⟩ := exists_minimal U
  have inj := change_inj gram T unit
  have nonempty (j : Fin r) : (supp (U*T) j).Nonempty := by
    by_contra miss
    have eq : (U*T).col j = 0 := by
      funext i
      exact not_ne_iff.mp fun h => miss ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have z : (Pi.single j (1:ℝ)) = 0 := inj (by rw [mulVec_single_one,mulVec_zero,eq])
    simpa using congrFun z j
  let p := fun j => (supp (U*T) j).min' (nonempty j)
  have first (j) : IsLeast (↑(supp (U*T) j) : Set (Fin n)) (p j) :=
    ⟨min'_mem _ _,fun _ h => min'_le _ _ h⟩
  have ne (j) : (U*T) (p j) j ≠ 0 := (mem_filter.mp (first j).1).2
  let a := fun j => ((U*T) (p j) j)⁻¹
  have ha (j) : a j ≠ 0 := inv_ne_zero (ne j)
  have ua : IsUnit (diagonal a) := by
    rw [isUnit_iff_isUnit_det,det_diagonal,isUnit_iff_ne_zero]
    exact prod_ne_zero_iff.mpr fun j _ => ha j
  obtain ⟨s,eq⟩ := normalized mini a ha
  refine ⟨T*diagonal a,p,unit.mul ua,?_,?_,?_⟩
  · rw [← Matrix.mul_assoc]
    exact s
  · intro j
    rw [← Matrix.mul_assoc,eq]
    exact first j
  · intro j
    rw [← Matrix.mul_assoc,Matrix.mul_diagonal]
    exact mul_inv_cancel₀ (ne j)

end
end MatrixCompletion.Nonadaptive.FrSparse
