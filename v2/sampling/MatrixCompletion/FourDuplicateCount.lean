import MatrixCompletion.FourDuplicateBase

/-! # Counts for the twelve planes with signed duplicate rows -/
namespace MatrixCompletion.Nonadaptive.Four.Duplicate
noncomputable section
open Classical Finset Leverage Projective

def pool (A : Finset ℝ) := (Fintype.piFinset (fun _ : Entry 2 2 => A)).filter valid
def tests (A : Finset ℝ) :=
  ((univ : Finset Label) ×ˢ pool A).image fun p => make p.1 p.2

variable {A : Finset ℝ}

theorem pool_mem {d : Grid} (h : d ∈ pool A) : ∀ a, d a ∈ A :=
  Fintype.mem_piFinset.mp (mem_filter.mp h).1

theorem count_pool (nz : ∀ a ∈ A, a ≠ 0) : A.card^4 ≤ (pool A).card + A.card^3 := by
  let T := Fintype.piFinset (fun _ : Entry 2 2 => A)
  let B := T.filter (fun d => ¬ valid d)
  let f (d : Grid) := (d (0,0),d (0,1),d (1,0))
  have b : B.card ≤ (A ×ˢ A ×ˢ A).card := by
    apply card_le_card_of_injOn f
    · intro d hd
      have h := Fintype.mem_piFinset.mp (mem_filter.mp hd).1
      exact mem_product.mpr ⟨h _,mem_product.mpr ⟨h _,h _⟩⟩
    · intro d hd e he eq
      obtain ⟨h,d0⟩ := mem_filter.mp hd
      have e0 := (mem_filter.mp he).2
      simp only [valid,not_not] at d0 e0
      obtain ⟨da,db,dc⟩ : d (0,0) = e (0,0) ∧ d (0,1) = e (0,1) ∧ d (1,0) = e (1,0) :=
        by simpa only [f,Prod.mk.injEq] using eq
      have dd : d (1,1) = e (1,1) := by
        apply mul_left_cancel₀ (nz _ (Fintype.mem_piFinset.mp h (0,0)))
        rw [d0,da,db,dc,e0]
      funext a
      obtain ⟨i,j⟩ := a
      fin_cases i <;> fin_cases j
      · exact da
      · exact db
      · exact dc
      · exact dd
  rw [card_product,card_product,←pow_two,←pow_succ'] at b
  have total : (pool A).card + B.card = A.card^4 := by
    unfold pool B T
    rw [filter_card_add_filter_neg_card_eq_card]
    simp [Fintype.card_piFinset,Entry]
  exact total.symm.le.trans (Nat.add_le_add_left b _)

theorem count_tests (nz : ∀ a ∈ A, a ≠ 0) : (tests A).card = 12 * (pool A).card := by
  unfold tests
  rw [card_image_of_injOn,card_product,card_univ]
  · simp [Label]
  rintro ⟨p,d⟩ _ ⟨q,e⟩ he eq
  have h := (mem_product.mp he).2
  obtain ⟨rfl,rfl⟩ := make_inj (mem_filter.mp h).2 (fun a => nz _ (pool_mem h a)) eq
  rfl

theorem tests_flat (A : Finset ℝ) : InProfile 2 (flat 4 2 2) (tests A) := by
  intro X hx
  obtain ⟨⟨p,d⟩,h,rfl⟩ := mem_image.mp hx
  exact good p d (mem_filter.mp (mem_product.mp h).2).2

theorem project_count (symm : ∀ a ∈ A, -a ∈ A) {Ω : Sample 4 2} (sz : Ω.card = 4) :
    ((tests A).image (sampleProj Ω)).card ≤ A.card ^ 4 := by
  let code (X : Mat 4 2) (a : Ω) := X a.val.1 a.val.2
  let T := Fintype.piFinset (fun _ : Ω => A)
  have sub : (tests A).image code ⊆ T := by
    intro y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨⟨p,d⟩,h,rfl⟩ := mem_image.mp hx
    have hit := pool_mem (mem_product.mp h).2
    apply Fintype.mem_piFinset.mpr
    intro a
    simp only [code,make,Matrix.of_apply,signOf]
    split
    · rw [neg_one_mul]; exact symm _ (hit _)
    · rw [one_mul]; exact hit _
  have imp (X) (_ : X ∈ tests A) (Y) (_ : Y ∈ tests A) (e : code X = code Y) :
      sampleProj Ω X = sampleProj Ω Y :=
    sample_same.mpr fun a ha => congrFun e ⟨a,ha⟩
  refine (count_mono (tests A) _ code imp).trans ((card_le_card sub).trans ?_)
  simp [T,Fintype.card_piFinset,sz]


private def visible (t : Fin 3) (e : Entry 4 2) : Entry 2 2 := (row t e.1,e.2)

open private unbalanced_short from MatrixCompletion.FourUnbalanced in
private theorem short_visible (t : Fin 3) {Ω : Sample 4 2} (sz : Ω.card = 4)
    (no : ¬Balanced Ω) : (Ω.image (visible t)).card ≤ 3 := by
  obtain ⟨j,short⟩ := unbalanced_short sz no
  by_contra! large
  have all : Ω.image (visible t) = univ := eq_univ_of_card _ (by
    have h := card_image_le (s:=Ω) (f:=visible t)
    rw [show Fintype.card (Entry 2 2) = 4 by simp [Entry]]
    omega)
  have hit (i : Fin 2) : (i,j) ∈ Ω.image (visible t) := by rw [all]; exact mem_univ _
  obtain ⟨x,hx,ex⟩ := mem_image.mp (hit 0)
  obtain ⟨y,hy,ey⟩ := mem_image.mp (hit 1)
  have xy := card_le_one.mp short x (mem_filter.mpr ⟨hx,congrArg Prod.snd ex⟩)
    y (mem_filter.mpr ⟨hy,congrArg Prod.snd ey⟩)
  rw [xy,ey] at ex
  exact one_ne_zero (congrArg Prod.fst ex : (1:Fin 2) = 0)

theorem short_count (pos : 1 ≤ A.card) {Ω : Sample 4 2} (sz : Ω.card = 4)
    (no : ¬Balanced Ω) :
    ((tests A).image (sampleProj Ω)).card ≤ 12 * A.card ^ 3 := by
  let G (p : Label) := (pool A).image fun d => sampleProj Ω (make p d)
  have part (p : Label) : (G p).card ≤ A.card ^ 3 := by
    let V := Ω.image (visible p.1)
    let c (d : Grid) (a : V) := d a
    let T := Fintype.piFinset (fun _ : V => A)
    have sub : (pool A).image c ⊆ T := by
      intro y hy
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
      exact Fintype.mem_piFinset.mpr fun a => pool_mem hd a
    have imp (d) (_ : d ∈ pool A) (e) (_ : e ∈ pool A) (eq : c d = c e) :
        sampleProj Ω (make p d) = sampleProj Ω (make p e) := by
      refine sample_same.mpr fun a ha => ?_
      exact congrArg (fun u => signOf (flip p a.1) * u)
        (congrFun eq ⟨visible p.1 a,mem_image_of_mem _ ha⟩)
    refine (count_mono (pool A) _ c imp).trans ((card_le_card sub).trans ?_)
    simpa only [T,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_coe] using
      Nat.pow_le_pow_right pos (short_visible p.1 sz no)
  have sub : (tests A).image (sampleProj Ω) ⊆ univ.biUnion G := by
    intro y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨⟨p,d⟩,h,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨p,mem_univ _,mem_image.mpr ⟨d,(mem_product.mp h).2,rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun p _ => part p)).trans ?_
  simp [Label]

end
end MatrixCompletion.Nonadaptive.Four.Duplicate
