import MatrixCompletion.HigherDetFrame

/-! # Two lightly observed rows with a common missed set -/
namespace MatrixCompletion.Nonadaptive.HigherDet
noncomputable section
open Finset Classical Leverage Minimax

variable {n m r g h : ℕ} {S : Finset (Fin n)} {T : Finset (Fin m)}

/-- A sparse mask leaves enough untouched active columns in two rows
for both coordinate blocks involved in a plane rotation. -/
theorem cheap (hr : 3 ≤ r) (hg : 0 < g) (hh : 0 < h)
    (cs : S.card = r*g) (ct : T.card = r*h)
    (hn : n < 2*S.card) (hm : m < T.card + r)
    (Ω : Sample n m) (small : 16*Ω.card < n*m) :
    ∃ L ⊆ S, 2 ≤ L.card ∧ ∀ i ∈ L, 2*(observed Ω {i}).card + 2*h ≤ T.card := by
  let d (i : Fin n) := (observed Ω {i}).card
  let good (i) := 2*d i + 2*h ≤ T.card
  let B := S.filter fun i => ¬ good i
  refine ⟨S.filter good,filter_subset _ _,?_,fun i hi => (mem_filter.mp hi).2⟩
  by_contra! few
  have partition : (S.filter good).card + B.card = S.card :=
    filter_card_add_filter_neg_card_eq_card good
  have rs : r ≤ S.card := cs.symm ▸ Nat.le_mul_of_pos_right r hg
  have rows : 2*n ≤ 5*B.card := by omega
  have dim : 3*h + r ≤ T.card + 3 := by
    rw [ct]
    nlinarith only [Nat.mul_le_mul hr (show 1 ≤ h from hh),hr,hh]
  have each (i) (hi : i ∈ B) : m ≤ 6*d i := by
    have bad : ¬ 2*d i + 2*h ≤ T.card := (mem_filter.mp hi).2
    omega
  have total : ∑ i, d i = Ω.card := by exact_mod_cast imp_row_sum Ω
  have lower : B.card * m ≤ 6*Ω.card := by
    calc
      _ = ∑ _i ∈ B, m := by simp
      _ ≤ ∑ i ∈ B, 6*d i := sum_le_sum each
      _ ≤ ∑ i, 6*d i := sum_le_sum_of_subset (subset_univ _)
      _ = _ := by rw [← mul_sum,total]
  nlinarith only [small,lower,Nat.mul_le_mul_right m rows,Nat.zero_le Ω.card]

/-- Arrange that the two changing coordinates on the right vanish at
every observed column in either specified row. -/
theorem hide (ct : T.card = r*h) (Ω : Sample n m)
    (i j : Fin n) (a b : Fin r) (ne : a ≠ b)
    (hi : 2*(observed Ω {i}).card + 2*h ≤ T.card)
    (hj : 2*(observed Ω {j}).card + 2*h ≤ T.card) :
    ∃ v : (Fin r × Fin h) ≃ T,
      ∀ c : Fin m, (i,c) ∈ Ω ∨ (j,c) ∈ Ω → base v c a = 0 ∧ base v c b = 0 := by
  let C := observed Ω {i} ∪ observed Ω {j}
  let D := ({a,b} : Finset (Fin r)) ×ˢ (univ : Finset (Fin h))
  have fit : D.card ≤ (T \ C).card := by
    have lim : C.card ≤ (observed Ω {i}).card + (observed Ω {j}).card := card_union_le _ _
    apply le_trans _ (le_card_sdiff C T)
    rw [show D.card = 2*h by simp [D,ne]]
    omega
  obtain ⟨v,hv⟩ := place ct D (T \ C) sdiff_subset fit
  refine ⟨v,fun c hc => ?_⟩
  have mem : c ∈ C := by
    rcases hc with hc|hc
    · exact mem_union_left _ (mem_image.mpr ⟨(i,c),mem_filter.mpr ⟨hc,mem_singleton_self _⟩,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(j,c),mem_filter.mpr ⟨hc,mem_singleton_self _⟩,rfl⟩)
  have vanish (x : Fin r) (hx : x ∈ ({a,b} : Finset (Fin r))) : base v c x = 0 := by
    refine base_zero v x c (fun y eq => ?_)
    exact (mem_sdiff.mp (hv (x,y) (mem_product.mpr ⟨hx,mem_univ _⟩))).2 (eq.symm ▸ mem)
  exact ⟨vanish a (by simp),vanish b (by simp)⟩

end
end MatrixCompletion.Nonadaptive.HigherDet
