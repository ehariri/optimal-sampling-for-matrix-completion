import MatrixCompletion.FrProjectFirst
import MatrixCompletion.FrProjectRational

/-! # The two coordinate-pair projections and the 36 paired ratios -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset

abbrev Triple := ℝ × ℝ × ℝ
def leftDir (a : Triple) := (a.1,a.2.1)
def rightDir (a : Triple) := (a.1,a.2.2)
def pairs (i j u v : Fin 4) (a : Triple) :=
  (ratio i j a.1 a.2.1,ratio u v a.1 a.2.2)

/-- A version of the 38 tests with the first-column pairs restricted
to a set of edges. Taking every edge gives all 38 tests. -/
def Sparse (edges : Fin 4 → Fin 4 → Prop) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ T : Finset Triple, T.Nonempty ∧
    (∀ a ∈ T, valid a.1 a.2.1 a.2.2) ∧
    K * (T.image leftDir).card < T.card ∧ K * (T.image rightDir).card < T.card ∧
    ∀ i j u v, i < j → u < v → edges i j →
      K * (T.image (pairs i j u v)).card < T.card

theorem sparse_restricted (star : Bool) : Sparse (allowed star) := by
  intro K kp
  obtain ⟨B,A,ab,ane,small,props⟩ := rational_pool (4*K)
  have ap : 0 < A.card := card_pos.mpr ane
  have bp : 0 < (B.card:ℝ) := lt_trans (by positivity) ab
  obtain ⟨N,hn⟩ := exists_nat_gt K
  obtain ⟨E,U,he,hu,ok,hpair⟩ := first_pool star B N (fun b hb =>
    ⟨(props b hb).1,(props b hb).2.1⟩)
  have ep : 0 < E.card := (Nat.zero_le N).trans_lt he
  let f (x : (ℝ × ℝ) × ℝ) : Triple := (x.1.1,input star x.1.1 x.2,x.1.2)
  let T := (B ×ˢ E).image f
  have inj : Set.InjOn f (↑(B ×ˢ E) : Set _) := by
    rintro ⟨⟨t,y⟩,w⟩ h ⟨⟨s,z⟩,v⟩ _ eq
    simp only [f,Prod.mk.injEq] at eq
    obtain ⟨rfl,e,rfl⟩ := eq
    have ht := (props _ (mem_product.mp h).1).1.1
    rw [input_inj star ht.ne' e]
  have size : (T.card:ℝ) = (B.card:ℝ) * E.card := by
    unfold T; rw [card_image_of_injOn inj,card_product,Nat.cast_mul]
  have main : K * (4 * (E.card:ℝ) * A.card) < T.card := by
    rw [size]
    linarith only [mul_lt_mul_of_pos_right ab (show 0 < (E.card:ℝ) by positivity)]
  refine ⟨T,?_,?_,?_,?_,?_⟩
  · exact card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (by rw [size]; positivity))
  · intro a ha
    obtain ⟨⟨b,w⟩,h,rfl⟩ := mem_image.mp ha
    exact ok _ (mem_product.mp h).1 _ (mem_product.mp h).2
  · have sub : T.image leftDir ⊆ ((B.image Prod.fst) ×ˢ E).image
        (fun p => (p.1,input star p.1 p.2)) := by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      obtain ⟨⟨b,w⟩,h,rfl⟩ := mem_image.mp ha
      obtain ⟨hb,hw⟩ := mem_product.mp h
      exact mem_image.mpr ⟨(b.1,w),mem_product.mpr ⟨mem_image.mpr ⟨b,hb,rfl⟩,hw⟩,rfl⟩
    have bnd := (card_le_card sub).trans card_image_le
    rw [card_product] at bnd
    have le : (T.image leftDir).card ≤ 4*E.card*A.card :=
      bnd.trans ((Nat.mul_le_mul_right E.card small).trans (by nlinarith))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast le) kp.le) main
  · have sub : T.image rightDir ⊆ B := by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      obtain ⟨⟨b,w⟩,h,rfl⟩ := mem_image.mp ha
      exact (mem_product.mp h).1
    rw [size,mul_comm K]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (Nat.cast_le.mpr (card_le_card sub))
      (hn.trans (Nat.cast_lt.mpr he)) kp.le bp
  · intro i j u v ij _ edge
    obtain ⟨D,hd,dh⟩ := hpair i j ij edge
    have sub : T.image (pairs i j u v) ⊆ D ×ˢ A := by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      obtain ⟨⟨b,w⟩,h,rfl⟩ := mem_image.mp ha
      obtain ⟨hb,hw⟩ := mem_product.mp h
      exact mem_product.mpr ⟨dh b hb w hw,(props b hb).2.2 u v⟩
    have le := card_le_card sub
    rw [card_product] at le
    have bnd := le.trans (Nat.mul_le_mul_right A.card (hd.trans hu))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast bnd) kp.le) main

end
end MatrixCompletion.Nonadaptive.Four
