import MatrixCompletion.ImpRandom

/-! # Rank-one crosses with different row and column draw counts

Use normalized score bounds on each axis unless the uniform law gives a
better guarantee. Draw the two records independently and pad their cross
to the required number of distinct entries before observing the matrix.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage

variable {n m k s t : ℕ} {α δ : ℝ}

/-- On an axis of length d the effective envelope factor never exceeds d. -/
private def axisLaw (α : ℝ) (u : Fin n → ℝ) : Fin n → ℝ :=
  if α ≤ n then fun i => u i / ∑ j, u j else fun _ => 1/(n:ℝ)

open private normalized_scores from MatrixCompletion.NAApproxCross in
private theorem axis_bound (hn : 0 < n) (U : Mat n 1) (gram : U.transpose * U = 1)
    (u : Fin n → ℝ) (hu : ∀ i, lev U i ≤ u i) (su : ∑ i, u i ≤ α*(↑(1:ℕ):ℝ)) :
    (∀ i, 0 ≤ axisLaw α u i) ∧ (∑ i, axisLaw α u i = 1) ∧
      ∀ i, lev U i ≤ min α (n:ℝ) * axisLaw α u i := by
  by_cases small : α ≤ (n:ℝ)
  · simpa only [axisLaw,if_pos small,min_eq_left small,Nat.cast_one,mul_one] using
      normalized_scores U gram one_pos u hu su
  simp only [axisLaw,if_neg small,min_eq_right (le_of_not_ge small)]
  refine ⟨fun _ => by positivity,by simp [hn.ne'],?_⟩
  intro i
  rw [mul_div_cancel₀ _ (by positivity)]
  have h := single_le_sum (f := lev U) (fun j _ => lev_nonneg U j) (mem_univ i)
  simpa only [sum_lev U gram,Nat.cast_one] using h

private def rectCross (x : Fin s → Fin n) (y : Fin t → Fin m) : Sample n m :=
  ((univ.image x) ×ˢ univ) ∪ (univ ×ˢ (univ.image y))

private theorem rectCross_bound (hs : 0 < s) (ht : 0 < t)
    (x : Fin s → Fin n) (y : Fin t → Fin m) :
    (rectCross x y).card ≤ min (n*m) (s*m+t*n-1) := by
  let R : Sample n m := (univ.image x) ×ˢ univ
  let C : Sample n m := univ ×ˢ (univ.image y)
  have hit : 0 < (R ∩ C).card := by
    refine card_pos.mpr ⟨(x ⟨0,hs⟩,y ⟨0,ht⟩),mem_inter.mpr ⟨?_,?_⟩⟩
    · exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _),mem_univ _⟩
    · exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ (mem_univ _)⟩
  have rb : R.card ≤ s*m := by
    unfold R; rw [card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (by simpa using (card_image_le (f:=x) (s:=univ)))
  have cb : C.card ≤ t*n := by
    unfold C; rw [card_product,card_univ,Fintype.card_fin,mul_comm]
    exact Nat.mul_le_mul_right _ (by simpa using (card_image_le (f:=y) (s:=univ)))
  refine le_min (by simpa [Entry] using card_le_univ (rectCross x y)) ?_
  change (R ∪ C).card ≤ _
  have h := card_union_add_card_inter R C
  omega

private def rectCrossLaw (p : Fin n → ℝ) (q : Fin m → ℝ) (s t : ℕ) : Weight n m := fun Ω =>
  ∑ x : Fin s → Fin n, ∑ y : Fin t → Fin m,
    if rectCross x y = Ω then (∏ j, p (x j)) * (∏ j, q (y j)) else 0

private theorem rectCross_chance (p : Fin n → ℝ) (q : Fin m → ℝ) (s t : ℕ)
    (E : Sample n m → Prop) :
    chance (rectCrossLaw p q s t) E =
      ∑ x : Fin s → Fin n, ∑ y : Fin t → Fin m,
        if E (rectCross x y) then (∏ j, p (x j)) * (∏ j, q (y j)) else 0 := by
  unfold chance rectCrossLaw
  rw [← sum_filter,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp [sum_ite_eq]

private theorem rectCross_law {p : Fin n → ℝ} {q : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (sq : ∑ i, q i = 1)
    (s t : ℕ) : IsLaw (rectCrossLaw p q s t) := by
  constructor
  · intro Ω
    refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
    exact ite_nonneg (mul_nonneg (prod_nonneg fun _ _ => hp _) (prod_nonneg fun _ _ => hq _)) le_rfl
  · have h := rectCross_chance p q s t (fun _ => True)
    simp only [chance,if_true] at h
    rw [h]
    simp_rw [← mul_sum,← Fintype.sum_pow,sq,one_pow,mul_one]
    rw [← Fintype.sum_pow,sp,one_pow]

open private imp_frame from MatrixCompletion.ImpRandom in
private theorem rectCross_good {X : Mat n m} (S : CompactSVD X 1)
    {p : Fin n → ℝ} {q : Fin m → ℝ} {a b : ℝ}
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (sq : ∑ i, q i = 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (domU : ∀ i, lev S.U i ≤ a * p i) (domV : ∀ i, lev S.V i ≤ b * q i)
    (ok : 1-δ ≤ (1-(1-1/a)^s)*(1-(1-1/b)^t)) :
    1 - δ ≤ chance (rectCrossLaw p q s t) (fun Ω => SameRankUnique 1 Ω X) := by
  have pu := imp_frame S.U S.orthU hp sp ha domU s
  have pv := imp_frame S.V S.orthV hq sq hb domV t
  have bp : 0 < b := zero_lt_one.trans_le hb
  have lo : 0 ≤ 1 - (1 - 1/b)^t :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr ((div_le_one bp).mpr hb))
      (sub_le_self _ (by positivity)))
  rw [rectCross_chance]
  refine ok.trans ((mul_le_mul pu pv lo
    (sum_nonneg fun _ _ => ite_nonneg (prod_nonneg fun _ _ => hp _) le_rfl)).trans ?_)
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  have nn : 0 ≤ (∏ j, p (x j)) * (∏ j, q (y j)) :=
    mul_nonneg (prod_nonneg fun _ _ => hp _) (prod_nonneg fun _ _ => hq _)
  by_cases hx : rowSpan S.U x = ⊤
  · by_cases hy : rowSpan S.V y = ⊤
    · have recov : SameRankUnique 1 (rectCross x y) X :=
        cross_recovery S x y hx hy
          (fun i j => mem_union_left _ (mem_product.mpr ⟨mem_image_of_mem _ (mem_univ i),mem_univ j⟩))
          (fun i j => mem_union_right _ (mem_product.mpr ⟨mem_univ i,mem_image_of_mem _ (mem_univ j)⟩))
      simp only [if_pos hx,if_pos hy,if_pos recov,le_refl]
    rw [if_neg hy,mul_zero]
    exact ite_nonneg nn le_rfl
  rw [if_neg hx,zero_mul]
  exact ite_nonneg nn le_rfl

/-- The two span probabilities multiply. At least one intersection is
shared by the row and column samples, even when the records have repeats. -/
theorem fix_cross (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α) (hs : 0 < s) (ht : 0 < t)
    (size : min (n*m) (s*m+t*n-1) ≤ k) (cap : k ≤ n*m)
    (ok : 1-δ ≤ (1-(1-1/min α (n:ℝ))^s)*(1-(1-1/min α (m:ℝ))^t)) :
    EnvelopeFeasible .fixed n m 1 α δ (k:ℝ) := by
  have hn := hm.trans_le hmn
  refine ⟨k,?_⟩
  intro u v su sv realized
  obtain ⟨X₀,S₀,h₁,h₂⟩ := realized
  obtain ⟨hp,sp,_⟩ := axis_bound hn S₀.U S₀.orthU u h₁ su
  obtain ⟨hq,sq,_⟩ := axis_bound hm S₀.V S₀.orthV v h₂ sv
  have law := rectCross_law hp sp hq sq s t
  have bound (Ω) (nw : rectCrossLaw (axisLaw α u) (axisLaw α v) s t Ω ≠ 0) : Ω.card ≤ k := by
    by_contra! lt
    refine nw (sum_eq_zero fun x _ => sum_eq_zero fun y _ => if_neg ?_)
    rintro rfl
    exact lt.not_ge ((rectCross_bound hs ht x y).trans size)
  obtain ⟨w,hw,fixed,dom⟩ := pad law cap bound
  refine ⟨w,hw,fixed,(fixed_cost hw fixed).le,Sample n m,inferInstance,id,w,
    hw.1,hw.2,fun _ => rfl,rankDecoder n m 1,?_⟩
  intro X S hU hV
  have du := (axis_bound hn S.U S.orthU u hU su).2.2
  have dv := (axis_bound hm S.V S.orthV v hV sv).2.2
  have good := rectCross_good S hp sp hq sq
    (le_min ha (by exact_mod_cast hn)) (le_min ha (by exact_mod_cast hm)) du dv ok
  exact (rankDecoder_risk hw S).trans (sub_le_comm.mp (good.trans (dom _ (sameRank_mono 1 X))))

end
end MatrixCompletion.Nonadaptive
