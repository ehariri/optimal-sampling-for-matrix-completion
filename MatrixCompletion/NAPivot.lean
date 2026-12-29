import MatrixCompletion.NACUR

/-! # A deterministic cross at rank one

The scores alone identify a nonzero row and column. Their union determines
the matrix among rank-one inputs with no information about the signs.
-/

namespace MatrixCompletion.Nonadaptive
open Finset Leverage

variable {n m : ℕ} {X : Mat n m}

private theorem positive_row (U : Mat n 1) (gram : U.transpose * U = 1) :
    ∃ i, 0 < ∑ j, (U i j)^2 := by
  have col : ∑ i, (U i 0)^2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, pow_two, Matrix.one_apply_eq]
      using congrFun (congrFun gram 0) 0
  by_contra! bad
  have h := sum_nonpos (s := univ) (fun i _ => bad i)
  rw [show (∑ i, ∑ j, (U i j)^2) = 1 by simp only [Fin.sum_univ_one, col]] at h
  exact not_le_of_gt zero_lt_one h

private theorem one_span (U : Mat n 1) (i : Fin n) (pos : 0 < ∑ j, (U i j)^2) :
    Submodule.span ℝ (Set.range (fun _ : Fin 1 => U i)) = ⊤ := by
  have hn : U i 0 ≠ 0 := by
    intro h
    simp [h] at pos
  apply top_unique
  intro x _
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
  refine ⟨fun _ => x 0 / U i 0, ?_⟩
  rw [Fin.sum_univ_one]
  funext j
  rw [Subsingleton.elim j 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hn]

/-- Every row and column with strictly positive leverage form a sufficient
cross at rank one, even when other rows or columns vanish. -/
theorem pivot_recovery (S : CompactSVD X 1) (i : Fin n) (j : Fin m)
    (hi : 0 < (scores S).1 i) (hj : 0 < (scores S).2 j) {Ω : Sample n m}
    (row : ∀ b, (i,b) ∈ Ω) (col : ∀ a, (a,j) ∈ Ω) : SameRankUnique 1 Ω X :=
  cross_recovery S (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
    (one_span S.U i hi) (one_span S.V j hj) (fun _ => row) (fun a _ => col a)

/-- A single mask of n + m − 1 entries works for the entire score profile. -/
theorem pivot_mask (z : Scores n m) (hz : Realized 1 z) :
    ∃ T : Sample n m, T.card + 1 = n+m ∧
      ∀ X : Mat n m, ∀ S : CompactSVD X 1, scores S = z → SameRankUnique 1 T X := by
  obtain ⟨Y,S,rfl⟩ := hz
  obtain ⟨i,hi⟩ := positive_row S.U S.orthU
  obtain ⟨j,hj⟩ := positive_row S.V S.orthV
  let R : Sample n m := {i} ×ˢ univ
  let C : Sample n m := univ ×ˢ {j}
  refine ⟨R ∪ C, ?_, ?_⟩
  · have meet : R ∩ C = {(i,j)} := by
      ext e
      simp [R,C,Prod.ext_iff,eq_comm]
    have h := card_union_add_card_inter R C
    rw [meet, card_singleton] at h
    simpa [R,C,add_comm] using h
  · intro Z T eq
    apply pivot_recovery T i j
    · rw [eq]; exact hi
    · rw [eq]; exact hj
    · intro b
      exact mem_union_left _ (by simp [R])
    · intro a
      exact mem_union_right _ (by simp [C])

/-- On a tall matrix the pivot cross costs at most twice the longer side. -/
theorem rank_one_cross (_hm : 0 < m) (hmn : m ≤ n) (z : Scores n m) (hz : Realized 1 z) :
    ∃ T : Sample n m, T.card ≤ 2*n ∧
      ∀ X : Mat n m, ∀ S : CompactSVD X 1, scores S = z → SameRankUnique 1 T X := by
  obtain ⟨T,size,ok⟩ := pivot_mask z hz
  exact ⟨T,by omega,ok⟩

end MatrixCompletion.Nonadaptive
