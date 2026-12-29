import MatrixCompletion.HigherDetSigns
import MatrixCompletion.ImpHyper

/-! # Large empty rectangles at rank two -/
namespace MatrixCompletion.Nonadaptive.HigherDet
noncomputable section
open Finset Classical Leverage Minimax
variable {n m g h d : ℕ} {S : Finset (Fin n)} {T : Finset (Fin m)}
  {δ : ℝ} {Ω : Sample n m}

theorem choose_light (hg : 0 < g) (cs : S.card = 2*g) (Ω : Sample n m) :
    ∃ L ⊆ S, L.card = g ∧ ∀ i ∈ L, (observed Ω {i}).card ≤ Ω.card/g := by
  let f (i : Fin n) := (observed Ω {i}).card
  let B := S.filter fun i => ¬ f i ≤ Ω.card/g
  have total : ∑ i, f i = Ω.card := by exact_mod_cast imp_row_sum Ω
  have small : B.card < g := by
    by_contra! many
    have lower : g * (Ω.card/g+1) ≤ Ω.card := by
      calc
        _ ≤ B.card * (Ω.card/g+1) := Nat.mul_le_mul_right _ many
        _ = ∑ _i ∈ B, (Ω.card/g+1) := by simp
        _ ≤ ∑ i ∈ B, f i := sum_le_sum fun _ hi => Nat.succ_le_of_lt
          (lt_of_not_ge (mem_filter.mp hi).2)
        _ ≤ _ := (sum_le_sum_of_subset (subset_univ _)).trans_eq total
    rw [mul_comm] at lower
    exact Nat.not_succ_le_self _ ((Nat.le_div_iff_mul_le hg).mpr lower)
  have parts : (S.filter fun i => f i ≤ Ω.card/g).card + B.card = S.card :=
    filter_card_add_filter_neg_card_eq_card _
  obtain ⟨L,sub,size⟩ := exists_subset_card_eq
    (show g ≤ (S.filter fun i => f i ≤ Ω.card/g).card by omega)
  exact ⟨L,sub.trans (filter_subset _ _),size,fun i hi => (mem_filter.mp (sub hi)).2⟩

variable {L : Finset (Fin n)}

/-- A collection of h/d light rows misses at least h active columns. -/
theorem width_bound (hg : 0 < g) (hh : 0 < h) (le : h ≤ g)
    (cs : S.card = 2*g) (ct : T.card = 2*h)
    (hu : δ < 1) (ok : Solves 2 δ (rowScores S g,rowScores T h) (point Ω))
    (sub : L ⊆ S) (size : L.card = g) (light : ∀ i ∈ L, (observed Ω {i}).card ≤ d) :
    ((h/d:ℕ):ℝ) ≤ 2*(1-Real.log (1-δ)) := by
  obtain ⟨A,sa,ca⟩ := exists_subset_card_eq ((Nat.div_le_self h d).trans
    (le.trans size.symm.le))
  let J := A.biUnion fun i => observed Ω {i}
  have card : J.card ≤ h := by
    calc
      _ ≤ ∑ i ∈ A, (observed Ω {i}).card := card_biUnion_le
      _ ≤ ∑ _i ∈ A, d := sum_le_sum fun i hi => light i (sa hi)
      _ = h/d*d := by rw [sum_const,smul_eq_mul,ca]
      _ ≤ _ := Nat.div_mul_le_self _ _
  have fit : h ≤ (T \ J).card := (show h ≤ T.card-J.card by omega).trans (le_card_sdiff _ _)
  rw [← ca]
  apply count_bound hu
  apply signs hg hh cs ct ok A (T \ J) (sa.trans sub) sdiff_subset
    ((card_le_card sa).trans_eq size) fit
  intro i hi j hj he
  exact (mem_sdiff.mp hj).2 (mem_biUnion.mpr ⟨i,hi,mem_image.mpr
    ⟨(i,j),mem_filter.mpr ⟨he,mem_singleton_self _⟩,rfl⟩⟩)

private theorem avoid_mass (ct : T.card = 2*h) (short : 2*d ≤ h)
    (R : Finset (Fin m)) (cr : R.card ≤ d) :
    ((T.card.choose h):ℝ) * (1/4:ℝ)^d ≤
      ∑ B ∈ T.powersetCard h, if Disjoint R B then (1:ℝ) else 0 := by
  have eq : (T.powersetCard h).filter (Disjoint R) = (T \ R).powersetCard h := by
    ext B
    simp only [mem_filter,mem_powersetCard,subset_sdiff,disjoint_comm (a := R)]
    tauto
  rw [sum_boole,eq,card_powersetCard]
  have step (i : ℕ) (hi : i < d) :
      (1/4:ℝ) * ((T.card:ℝ)-i) ≤ (T.card:ℝ)-i-h := by
    have lim : 2*(i:ℝ) ≤ h := by exact_mod_cast (show 2*i ≤ h by omega)
    rw [ct,Nat.cast_mul,Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) h]
  have lower := imp_hyper_lower (by omega : h ≤ T.card) (by omega : d ≤ T.card-h)
    (by norm_num : (0:ℝ) ≤ 1/4) step
  exact lower.trans (Nat.cast_le.mpr (Nat.choose_le_choose h
    ((Nat.sub_le_sub_left cr T.card).trans (le_card_sdiff R T))))

/-- Average the number of light rows missed by a uniform half of the
active columns, without any independence assumption on those row events. -/
theorem average_bound (hg : 0 < g) (hh : 0 < h) (short : 2*d ≤ h)
    (cs : S.card = 2*g) (ct : T.card = 2*h)
    (hu : δ < 1) (ok : Solves 2 δ (rowScores S g,rowScores T h) (point Ω))
    (sub : L ⊆ S) (size : L.card = g) (light : ∀ i ∈ L, (observed Ω {i}).card ≤ d) :
    (g:ℝ) * (1/4:ℝ)^d ≤ 2*(1-Real.log (1-δ)) := by
  let C := T.powersetCard h
  have cp : (0:ℝ) < C.card := by
    exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr (by omega : h ≤ T.card))
  have per (B) (hb : B ∈ C) :
      (∑ i ∈ L, if Disjoint (observed Ω {i}) B then (1:ℝ) else 0) ≤
        2*(1-Real.log (1-δ)) := by
    rw [sum_boole]
    apply count_bound hu
    have hB := mem_powersetCard.mp hb
    apply signs hg hh cs ct ok _ B ((filter_subset _ _).trans sub) hB.1
      ((card_filter_le _ _).trans_eq size) hB.2.ge
    intro i hi j hj he
    exact disjoint_right.mp (mem_filter.mp hi).2 hj (mem_image.mpr
      ⟨(i,j),mem_filter.mpr ⟨he,mem_singleton_self _⟩,rfl⟩)
  apply le_of_mul_le_mul_left _ cp
  calc
    _ = ∑ _i ∈ L, ((T.card.choose h):ℝ) * (1/4:ℝ)^d := by
      rw [sum_const,nsmul_eq_mul,size]
      unfold C
      rw [card_powersetCard]
      ring
    _ ≤ ∑ i ∈ L, ∑ B ∈ C, if Disjoint (observed Ω {i}) B then (1:ℝ) else 0 :=
      sum_le_sum fun i hi => avoid_mass ct short _ (light i hi)
    _ = ∑ B ∈ C, ∑ i ∈ L, if Disjoint (observed Ω {i}) B then (1:ℝ) else 0 := sum_comm
    _ ≤ ∑ _B ∈ C, 2*(1-Real.log (1-δ)) := sum_le_sum per
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end
end MatrixCompletion.Nonadaptive.HigherDet
