import MatrixCompletion.FourCross
import MatrixCompletion.FourUnbalanced

/-! # Two-row observations after simultaneous mixing -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective
variable {n : ℕ} {X Y : Mat n 2} {Ω s : Sample n 2} {F : Finset (Mat n 2)}
  {E A : Finset ℝ} {z : Scores n 2}

private theorem congruent (sup : supp X = supp Y)
    (h : ∀ j i k, (i,j) ∈ Ω → (k,j) ∈ Ω → X i j * Y k j = Y i j * X k j) :
    obs Ω X = obs Ω Y := by
  have scale (j : Fin 2) : ∃ u : ℝ, u ≠ 0 ∧ ∀ i, (i,j) ∈ Ω → X i j = Y i j * u := by
    have iff (i : Fin n) : X i j ≠ 0 ↔ Y i j ≠ 0 := by rw [← mem_supp,← mem_supp,sup]
    by_cases hit : ∃ k, (k,j) ∈ Ω ∧ X k j ≠ 0
    · obtain ⟨k,hk,nz⟩ := hit
      have ny := (iff k).mp nz
      refine ⟨X k j / Y k j,div_ne_zero nz ny,fun i hi => ?_⟩
      rw [← mul_div_assoc,eq_div_iff ny,h j i k hi hk]
    push_neg at hit
    refine ⟨1,one_ne_zero,fun i hi => ?_⟩
    have zero := not_not.mp (mt (iff i).mpr (not_not.mpr (hit i hi)))
    rw [hit i hi,zero,zero_mul]
  choose u hu val using scale
  rw [← obs_stretch Ω Y hu]
  exact congrArg normal (sample_same.mpr (fun e he => val _ _ he))

theorem balanced_count (prof : InProfile 2 z F) (sup : ∀ X ∈ F, supp X = s)
    (ok : ∀ X ∈ F, ∀ w : Fin 2 → ℝ, (∀ j, w j ∈ E) → Preserves X w)
    (box : ∀ X ∈ F, ∀ w : Fin 2 → ℝ, (∀ j, w j ∈ E) → Preserves X w →
      ∀ a b j, label a b j X w ∈ A) (bal : Balanced Ω) :
    ((thick F E).image (obs Ω)).card ≤ (F.image (obs Ω)).card * A.card ^ 2 := by
  choose a b ne pair using fun j => card_eq_two.mp (bal j)
  have rows (j i) : (i,j) ∈ Ω ↔ i = a j ∨ i = b j := by
    have h := Finset.ext_iff.mp (pair j) i
    simpa using h
  let P := F ×ˢ Fintype.piFinset (fun _ : Fin 2 => E)
  let L := Fintype.piFinset (fun _ : Fin 2 => A)
  let g (p : Mat n 2 × (Fin 2 → ℝ)) :=
    (obs Ω p.1, fun j => label (a j) (b j) j p.1 p.2)
  have sub : P.image g ⊆ F.image (obs Ω) ×ˢ L := by
    intro y hy
    obtain ⟨⟨X,w⟩,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hw⟩ := mem_product.mp hp
    have wE := Fintype.mem_piFinset.mp hw
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,Fintype.mem_piFinset.mpr
      (fun j => box X hx w wE (ok X hx w wE) _ _ j)⟩
  have sz : L.card = A.card ^ 2 := by simp [L,Fintype.card_piFinset]
  unfold thick
  rw [image_image,← sz,← card_product]
  refine le_trans (count_mono P _ g ?_) (card_le_card sub)
  rintro ⟨X,w⟩ hp ⟨Y,v⟩ hq e
  obtain ⟨hx,hw⟩ := mem_product.mp hp
  obtain ⟨hy,hv⟩ := mem_product.mp hq
  have px := ok X hx w (Fintype.mem_piFinset.mp hw)
  have py := ok Y hy v (Fintype.mem_piFinset.mp hv)
  have sy := (sup X hx).trans (sup Y hy).symm
  obtain ⟨S,hs⟩ := prof _ hx
  obtain ⟨T,ht⟩ := prof _ hy
  simp only [Function.comp_apply,obs_normal]
  apply congruent
  · ext ⟨i,j⟩
    rw [mem_supp,mem_supp,px i j,py i j,← mem_supp,← mem_supp,← mem_supp,← mem_supp,sy]
  intro j i k hi hk
  have eq := label_cross S T (hs.trans ht.symm) sy
    ((rows j (a j)).mpr (Or.inl rfl)) ((rows j (b j)).mpr (Or.inr rfl))
    px py (Prod.mk.inj e).1 (congrFun (Prod.mk.inj e).2 j)
  rcases (rows j i).mp hi with rfl|rfl <;> rcases (rows j k).mp hk with rfl|rfl <;>
    linarith

end
end MatrixCompletion.Nonadaptive.Four
