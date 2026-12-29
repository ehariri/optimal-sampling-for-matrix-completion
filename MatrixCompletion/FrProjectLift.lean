import MatrixCompletion.FrProjectBox
import MatrixCompletion.FrProjectScale

/-! # Independent finite sets of column scales -/
namespace MatrixCompletion.Nonadaptive.Projective
noncomputable section
open Classical Finset Leverage
variable {n r : ℕ} {E A : Finset ℝ} {F : Finset (Mat n r)} {z : Scores n r}

private def full (F : Finset (Mat n r)) (E : Finset ℝ) : Finset (Mat n r) :=
  (F ×ˢ Fintype.piFinset (fun _ : Fin r => E)).image (fun x => stretch x.1 x.2)

private theorem full_card (good : InProfile r z F) (can : ∀ X ∈ F, normal X = X)
    (nz : ∀ e ∈ E, e ≠ 0) : (full F E).card = F.card * E.card ^ r := by
  unfold full
  rw [card_image_of_injOn,card_product,Fintype.card_piFinset]
  · simp
  rintro ⟨X,u⟩ hx ⟨Y,v⟩ hy eq
  obtain ⟨x,h⟩ := mem_product.mp hx
  obtain ⟨y,g⟩ := mem_product.mp hy
  have nu := fun j => nz _ (Fintype.mem_piFinset.mp h j)
  have nv := fun j => nz _ (Fintype.mem_piFinset.mp g j)
  change stretch X u = stretch Y v at eq
  have e : X = Y := by
    simpa only [normal_stretch _ nu,normal_stretch _ nv,can X x,can Y y] using congrArg normal eq
  subst Y
  obtain ⟨S,_⟩ := good X x
  refine Prod.ext rfl (funext fun j => ?_)
  obtain ⟨i,hi⟩ := col_nonzero S j
  exact mul_left_cancel₀ hi (congrFun (congrFun eq i) j)

private theorem full_good (good : InProfile r z F) (nz : ∀ e ∈ E, e ≠ 0) :
    InProfile r z (full F E) := by
  intro Y hy
  obtain ⟨⟨X,u⟩,h,rfl⟩ := mem_image.mp hy
  obtain ⟨hx,hu⟩ := mem_product.mp h
  obtain ⟨S,hs⟩ := good X hx
  obtain ⟨T,ht⟩ := stretch_profile S (fun j => nz _ (Fintype.mem_piFinset.mp hu j))
  exact ⟨T,ht.trans hs⟩

private theorem full_hit {s Ω : Sample n r} (support : ∀ X ∈ F, supp X = s)
    (nz : ∀ e ∈ E, e ≠ 0) (hit : meets s Ω)
    (box : ∀ X ∈ F, ∀ i j, X i j ≠ 0 → ∀ e ∈ E, X i j * e ∈ A) :
    ((full F E).image (sampleProj Ω)).card ≤ (F.image (obs Ω)).card * A.card ^ r := by
  let U := Fintype.piFinset (fun _ : Fin r => A)
  have eq : U.card = A.card ^ r := by simp [U,Fintype.card_piFinset]
  rw [← eq,← card_product]
  apply card_le_card_of_surjOn (fun p => stretch p.1 p.2)
  intro Z hz
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨⟨X,u⟩,h,rfl⟩ := mem_image.mp hy
  obtain ⟨hx,hu⟩ := mem_product.mp h
  have mem : ∀ j, u j ∈ E := Fintype.mem_piFinset.mp hu
  let W := sampleProj Ω (stretch X u)
  have u0 : ∀ j, u j ≠ 0 := fun j => nz _ (mem j)
  refine ⟨(normal W,anchor W),mem_product.mpr ⟨?_,?_⟩,restore W⟩
  · exact mem_image.mpr ⟨X,hx,(obs_stretch Ω X u0).symm⟩
  · refine Fintype.mem_piFinset.mpr fun j => ?_
    have nonempty : ∃ i, W i j ≠ 0 := by
      obtain ⟨i,hi,ho⟩ := hit j
      have nei : X i j ≠ 0 := mem_supp.mp (by rwa [support X hx])
      exact ⟨i,by simp [W,sampleProj,ho,nei,u0]⟩
    obtain ⟨i,hi,e⟩ := anchor_eq nonempty
    change anchor W j ∈ A
    rw [e]
    dsimp only [W,sampleProj,stretch_apply] at hi ⊢
    split at hi
    · next hi' =>
      rw [if_pos hi']
      exact box X hx i j (left_ne_zero_of_mul hi) _ (mem j)
    · exact False.elim (hi rfl)

private theorem full_miss {s Ω : Sample n r} (support : ∀ X ∈ F, supp X = s)
    (miss : ¬meets s Ω) : ((full F E).image (sampleProj Ω)).card * E.card ≤
      F.card * E.card ^ r := by
  unfold meets at miss
  push_neg at miss
  obtain ⟨j,hj⟩ := miss
  let U := Fintype.piFinset (fun _ : Fin r => E)
  have eq : U.card = E.card ^ r := by simp [U,Fintype.card_piFinset]
  rw [← eq,← card_product,← card_product]
  apply card_le_card_of_surjOn (fun p => (sampleProj Ω (stretch p.1 p.2),p.2 j))
  rintro ⟨Y,e⟩ h
  obtain ⟨hy,he⟩ := mem_product.mp h
  obtain ⟨Z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨⟨X,u⟩,hxu,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,hu⟩ := mem_product.mp hxu
  refine ⟨(X,Function.update u j e),mem_product.mpr ⟨hx,Fintype.mem_piFinset.mpr ?_⟩,
    Prod.ext (sample_same.mpr ?_) (Function.update_self ..)⟩
  · intro l
    change Function.update u j e l ∈ E
    by_cases hl : l = j
    · subst l
      rw [Function.update_self]
      exact he
    · rw [Function.update_of_ne hl]
      exact Fintype.mem_piFinset.mp hu l
  · rintro ⟨i,l⟩ ho
    by_cases hl : l = j
    · subst l
      have zero : X i j = 0 := by
        by_contra hn
        exact hj i (by rw [← support X hx]; exact mem_supp.mpr hn) ho
      simp [zero]
    · simp [hl]

private theorem full_bound {p : Sample n r → Prop} {s : Sample n r}
    (support : ∀ X ∈ F, supp X = s)
    (nz : ∀ e ∈ E, e ≠ 0) (ep : 0 < E.card) (small : A.card ≤ 2 * E.card)
    (box : ∀ X ∈ F, ∀ i j, X i j ≠ 0 → ∀ e ∈ E, X i j * e ∈ A) :
    raw p (full F E) ≤ test p s F * (2 * (E.card:ℝ))^r +
      Fintype.card (Sample n r) * (F.card * (E.card:ℝ)^r / E.card) := by
  unfold raw test
  rw [sum_mul]
  conv_rhs => rhs; rw [← card_univ,← nsmul_eq_mul,← sum_const]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro Ω _
  have rem : 0 ≤ F.card * (E.card:ℝ)^r / E.card := by positivity
  by_cases hp : p Ω
  · rw [if_pos hp]
    by_cases h : meets s Ω
    · rw [if_pos ⟨hp,h⟩]
      refine le_add_of_le_of_nonneg ?_ rem
      have b := (full_hit support nz h box).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left small r))
      exact_mod_cast b
    · rw [if_neg (show ¬(p Ω ∧ meets s Ω) from fun z => h z.2),zero_mul,zero_add,
        le_div_iff₀ (by positivity)]
      exact_mod_cast full_miss (E:=E) support h
  · simpa only [if_neg hp,if_neg (show ¬(p Ω ∧ meets s Ω) from fun z => hp z.1),
      zero_mul,zero_add] using rem

/-- Arbitrarily large multiplicative boxes suppress the masks that miss
a column, while costing a factor at most two in each met column. -/
theorem proj_of_raw {p : Sample n r → Prop} {profiles : Scores n r → Prop} {c : ℝ}
    (hc : 0 < c) (bound : RawBound p profiles c) :
    ProjBound p profiles ((c/2) / 2^r) := by
  intro z hz s F good support can
  let M := Fintype.card (Sample n r)
  obtain ⟨N,hN⟩ := exists_nat_gt ((M:ℝ)/(c/2))
  let C := (F ×ˢ (univ : Sample n r)).image (fun p => p.1 p.2.1 p.2.2)
  obtain ⟨E,A,he,ha,nz,box⟩ := real_box C N
  have ep : 0 < E.card := (Nat.zero_le N).trans_lt he
  have sm : (M:ℝ) ≤ c/2 * E.card := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp (hN.trans (Nat.cast_lt.mpr he))).le
  have box' (X) (hx : X ∈ F) (i j) : X i j ≠ 0 → ∀ e ∈ E, X i j * e ∈ A :=
    box _ (mem_image.mpr ⟨(X,i,j),mem_product.mpr ⟨hx,mem_univ _⟩,rfl⟩)
  have b := (bound _ hz _ (full_good good nz)).trans
    (full_bound (p:=p) support nz ep ha box')
  rw [full_card good can nz,Nat.cast_mul,Nat.cast_pow,mul_pow] at b
  have rem : (M:ℝ) * (F.card * (E.card:ℝ)^r / E.card) ≤ c/2 * F.card * (E.card:ℝ)^r := by
    refine (mul_le_mul_of_nonneg_right sm (by positivity)).trans_eq ?_
    field_simp
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (E.card:ℝ)^r by positivity)
  change _ ≤ _ + (M:ℝ) * _ at b
  linarith only [b,rem]

end
end MatrixCompletion.Nonadaptive.Projective
