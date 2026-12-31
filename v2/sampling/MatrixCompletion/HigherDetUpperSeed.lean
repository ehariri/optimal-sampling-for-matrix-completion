import MatrixCompletion.HigherDetUpperAxis

/-! # Seed vertices suffice to propagate agreement through the graph -/
namespace MatrixCompletion.Nonadaptive.HigherDet
noncomputable section
open Finset Classical Leverage
variable {n m p : ℕ} {u : Fin n → ℝ} {v : Fin m → ℝ} {H : Sample n m}
  {i : Fin n} {j : Fin m}

private theorem high {A : Finset (Fin n)} (h : 3/4 ≤ ∑ k ∈ A, u k) : A ∈ heavy u :=
  mem_filter.mpr ⟨mem_univ _, by linarith only [h]⟩

private theorem hit_both {R : Finset (Fin n)} {C : Finset (Fin m)}
    (g : HitGraph u v p H) (hr : 1 ≤ ∑ k ∈ R, u k) (hc : 1 ≤ ∑ l ∈ C, v l) :
    (∃ a ∈ R, ∃ b ∈ C, (a,b) ∈ H) ∧
    3/4 ≤ ∑ k ∈ R.filter (fun k => ∃ l ∈ C, (k,l) ∈ H), u k ∧
    3/4 ≤ ∑ l ∈ C.filter (fun l => ∃ k ∈ R, (k,l) ∈ H), v l := by
  have hh : R ∈ heavy u := high (by linarith only [hr])
  have vh : C ∈ heavy v := high (by linarith only [hc])
  obtain ⟨⟨a,b⟩,he,mem⟩ := not_disjoint_iff.mp (g.mass R hh C vh)
  refine ⟨⟨a,(mem_product.mp mem).1,b,(mem_product.mp mem).2,he⟩,?_,?_⟩
  · let D := R.filter (fun k => ¬ ∃ l ∈ C, (k,l) ∈ H)
    have low : (∑ k ∈ D, u k) < 1/4 := by
      by_contra! large
      apply g.mass D (mem_filter.mpr ⟨mem_univ _,large⟩) C vh
      refine disjoint_left.mpr fun ⟨k,l⟩ e h => ?_
      obtain ⟨hk,hl⟩ := mem_product.mp h
      exact (mem_filter.mp hk).2 ⟨l,hl,e⟩
    unfold D at low
    linarith only [low,hr,sum_filter_add_sum_filter_not R (fun k => ∃ l ∈ C, (k,l) ∈ H) u]
  · let D := C.filter (fun l => ¬ ∃ k ∈ R, (k,l) ∈ H)
    have low : (∑ l ∈ D, v l) < 1/4 := by
      by_contra! large
      apply g.mass R hh D (mem_filter.mpr ⟨mem_univ _,large⟩)
      refine disjoint_left.mpr fun ⟨k,l⟩ e h => ?_
      obtain ⟨hk,hl⟩ := mem_product.mp h
      exact (mem_filter.mp hl).2 ⟨k,hk,e⟩
    unfold D at low
    linarith only [low,hc,sum_filter_add_sum_filter_not C (fun l => ∃ k ∈ R, (k,l) ∈ H) v]

theorem informative (g : HitGraph u v p H) {X : Mat n m} (P : CompactSVD X 2)
    (eq : scores P = (u,v)) (hi : 0 < u i) (hj : 0 < v j) :
    ∃ a b A B, (a,b) ∈ H ∧ minor X i j a b ≠ 0 ∧
      (3/4 ≤ ∑ k ∈ A, u k) ∧ (3/4 ≤ ∑ l ∈ B, v l) ∧
      (∀ k ∈ A, ∃ l, (k,l) ∈ H ∧ minor X i j k l ≠ 0) ∧
      (∀ l ∈ B, ∃ k, (k,l) ∈ H ∧ minor X i j k l ≠ 0) := by
  have eu : lev P.U = u := congrArg Prod.fst eq
  have ev : lev P.V = v := congrArg Prod.snd eq
  let R := univ.filter (fun k => wedge P.U i k ≠ 0)
  let C := univ.filter (fun l => wedge P.V j l ≠ 0)
  have hr : 1 ≤ ∑ k ∈ R, u k := by
    rw [← eu]
    exact wedge_mass _ P.orthU i (by rwa [eu])
  have hc : 1 ≤ ∑ l ∈ C, v l := by
    rw [← ev]
    exact wedge_mass _ P.orthV j (by rwa [ev])
  have nz (k) (hk : k ∈ R) (l) (hl : l ∈ C) : minor X i j k l ≠ 0 := by
    rw [minor_eq P]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (P.positive 0).ne' (P.positive 1).ne')
      (mem_filter.mp hk).2) (mem_filter.mp hl).2
  obtain ⟨⟨a,ha,b,hb,he⟩,ar,bc⟩ := hit_both g hr hc
  refine ⟨a,b,_,_,he,nz a ha b hb,ar,bc,?_,?_⟩
  · intro k hk
    obtain ⟨h1,l,h2,h3⟩ := mem_filter.mp hk
    exact ⟨l,h3,nz k h1 l h2⟩
  · intro l hl
    obtain ⟨h1,k,h2,h3⟩ := mem_filter.mp hl
    exact ⟨k,h3,nz k h2 l h1⟩

/-- At most p informative rows determine columns of large mass. They in turn
determine all but p rows. Seed those exceptions and then the last columns. -/
theorem seed (g : HitGraph u v p H) {A : Finset (Fin n)} {B : Finset (Fin m)}
    (ha : 3/4 ≤ ∑ k ∈ A, u k) (hb : 3/4 ≤ ∑ l ∈ B, v l) :
    ∃ I : Finset (Fin n), ∃ J : Finset (Fin m), I.card ≤ 2*p ∧ J.card ≤ p ∧
      ∀ (r : Fin n → Prop) (c : Fin m → Prop),
      (∀ k ∈ I, r k) → (∀ l ∈ J, c l) →
      (∀ k ∈ A, ∀ l, (k,l) ∈ H → r k → c l) →
      (∀ l ∈ B, ∀ k, (k,l) ∈ H → c l → r k) →
      (∀ k, r k) ∧ ∀ l, c l := by
  obtain ⟨P,sub,size⟩ := exists_subset_card_eq (min_le_right p A.card)
  let adjacent (l) := ∃ k ∈ P, (k,l) ∈ H
  let D := B.filter fun l => ¬ adjacent l
  have low : (∑ l ∈ D, v l) < 1/4 := by
    by_contra! bad
    have hd : D ∈ heavy v := mem_filter.mpr ⟨mem_univ _,bad⟩
    have miss : Disjoint H (P ×ˢ D) := by
      refine disjoint_left.mpr fun ⟨k,l⟩ h hz => ?_
      obtain ⟨hk,hl⟩ := mem_product.mp hz
      exact (mem_filter.mp hl).2 ⟨k,hk,h⟩
    by_cases h : p ≤ A.card
    · exact g.rows P (by omega) D hd miss
    have eq : P = A := eq_of_subset_of_card_le sub (by omega)
    rw [eq] at miss
    exact g.mass A (high ha) D hd miss
  let W := B.filter adjacent
  have hw : W ∈ heavy v := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold W
    unfold D at low
    linarith only [low,hb,sum_filter_add_sum_filter_not B adjacent v]
  let Q := univ.filter fun k => ¬ ∃ l ∈ W, (k,l) ∈ H
  let J := univ.filter fun l => ¬ ∃ k ∈ A, (k,l) ∈ H
  have cq : Q.card < p := by
    by_contra! bad
    apply g.rows Q bad W hw
    refine disjoint_left.mpr fun ⟨k,l⟩ h hz => ?_
    obtain ⟨hk,hl⟩ := mem_product.mp hz
    exact (mem_filter.mp hk).2 ⟨l,hl,h⟩
  have cj : J.card < p := by
    by_contra! bad
    apply g.cols J bad A (high ha)
    refine disjoint_left.mpr fun ⟨k,l⟩ h hz => ?_
    obtain ⟨hk,hl⟩ := mem_product.mp hz
    exact (mem_filter.mp hl).2 ⟨k,hk,h⟩
  refine ⟨P ∪ Q,J,(card_union_le _ _).trans (by omega),cj.le,?_⟩
  intro r c ir jc stepR stepC
  have allR (k) : r k := by
    by_cases e : ∃ l ∈ W, (k,l) ∈ H
    · obtain ⟨l,hl,edge⟩ := e
      obtain ⟨hlB,k',hk',edge'⟩ := mem_filter.mp hl
      exact stepC l hlB k edge (stepR k' (sub hk') l edge' (ir k' (mem_union_left _ hk')))
    exact ir k (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩))
  refine ⟨allR, fun l => ?_⟩
  by_cases e : ∃ k ∈ A, (k,l) ∈ H
  · obtain ⟨k,hk,edge⟩ := e
    exact stepR k hk l edge (allR k)
  exact jc l (mem_filter.mpr ⟨mem_univ _,e⟩)

end
end MatrixCompletion.Nonadaptive.HigherDet
