import MatrixCompletion.FourProfile
import MatrixCompletion.FrProjectGraph
import MatrixCompletion.FrProjectObs

/-! # A 38-projection test across all leverage profiles

The witnesses in the global test may change their profile as the desired
compression increases. Each individual finite set must use one profile,
one support, and canonical representatives of the two projective columns.
-/

namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective
variable {X Y : Mat 4 2} {z : Scores 4 2} {F : Finset (Mat 4 2)} {s Ω : Sample 4 2}
  {j k : Fin 2}

/-- A complete projective direction on the normalized matrix. -/
def direction (j : Fin 2) (X : Mat 4 2) : Fin 4 → ℝ := fun a => X a j

/-- The two full directions and the 36 ordered pairs of two-row
restrictions all have arbitrarily small relative image size. Zero
restrictions are permitted and no mask has to be discarded. -/
def GlobalSparse : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (z : Scores 4 2) (s : Sample 4 2) (F : Finset (Mat 4 2)),
    F.Nonempty ∧ InProfile 2 z F ∧ (∀ X ∈ F, supp X = s) ∧ (∀ X ∈ F, normal X = X) ∧
    (∀ j, ((F.image (direction j)).card : ℝ) < ε * F.card) ∧
    ∀ Ω : Sample 4 2, Ω.card = 4 → (column Ω 0).card = 2 →
      ((F.image (obs Ω)).card : ℝ) < ε * F.card

private theorem align_small_col (same : supp X = supp Y) (short : (column Ω j).card ≤ 1) :
    ∃ u : ℝ, u ≠ 0 ∧ ∀ i, (i,j) ∈ Ω → X i j = Y i j * u := by
  by_cases hit : ∃ i, (i,j) ∈ Ω ∧ X i j ≠ 0
  · obtain ⟨i,hi,hx⟩ := hit
    have hy : Y i j ≠ 0 := mem_supp.mp (by rw [← same]; exact mem_supp.mpr hx)
    refine ⟨_,div_ne_zero hx hy,fun a ha => ?_⟩
    have e : a = i := card_le_one.mp short a (mem_filter.mpr ⟨mem_univ _,ha⟩)
      i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    rw [e,mul_div_cancel₀ _ hy]
  · push_neg at hit
    refine ⟨1,one_ne_zero,fun i hi => ?_⟩
    have ye : Y i j = 0 := by
      by_contra e
      exact (mem_supp.mp (show (i,j) ∈ supp X by rw [same]; exact mem_supp.mpr e)) (hit i hi)
    rw [ye,hit i hi,zero_mul]

/-- For a 3+1 mask, the longer direction determines the projective observation. -/
private theorem image_short (jk : j ≠ k) (sup : ∀ X ∈ F, supp X = s)
    (short : (column Ω j).card ≤ 1) :
    (F.image (obs Ω)).card ≤ (F.image (direction k)).card := by
  apply count_mono
  intro X hx Y hy same
  obtain ⟨u,hu,val⟩ := align_small_col ((sup _ hx).trans (sup _ hy).symm) short
  let w (l : Fin 2) := if l = j then u else 1
  have nz : ∀ l, w l ≠ 0 := by intro l; unfold w; split <;> simp [hu]
  rw [← obs_stretch Ω Y nz]
  apply congrArg normal
  apply sample_same.mpr
  rintro ⟨a,l⟩ hl
  change X a l = Y a l * w l
  by_cases e : l = j
  · subst l; simpa [w] using val a hl
  · have h : l = k := by omega
    subst l
    simpa [w,e,direction] using congrFun same a

private theorem image_miss (jk : j ≠ k) (sup : ∀ X ∈ F, supp X = s)
    (miss : ∀ i, (i,j) ∈ s → (i,j) ∉ Ω) :
    (F.image (obs Ω)).card ≤ (F.image (direction k)).card := by
  apply count_mono
  intro X hx Y hy same
  apply congrArg normal
  apply sample_same.mpr
  rintro ⟨a,l⟩ hl
  change X a l = Y a l
  by_cases e : l = k
  · subst l; exact congrFun same a
  · have h : l = j := by omega
    subst l
    have zero (Z) (hz : Z ∈ F) : Z a j = 0 := by
      by_contra nz
      exact miss a (by rw [← sup Z hz]; exact mem_supp.mpr nz) hl
    rw [zero X hx,zero Y hy]

private theorem either_other (j : Fin 2) : ∃ k : Fin 2, j ≠ k := by
  fin_cases j
  · exact ⟨1,by decide⟩
  · exact ⟨0,by decide⟩

/-- No single positive bound for all profiles can survive simultaneous
compression of the 38 images. -/
theorem GlobalSparse.no_bound (h : GlobalSparse) :
    ¬ ∃ c : ℝ, 0 < c ∧ ProjBound (fun Ω : Sample 4 2 => Ω.card = 4) (fun _ => True) c := by
  rintro ⟨c,hc,bound⟩
  let M := Fintype.card (Sample 4 2)
  have mp : 0 < M := Fintype.card_pos
  let ε : ℝ := c / M
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨z,s,F,ne,good,sup,can,dirs,pr⟩ := h ε ep
  have low := bound z trivial s F good sup can
  have up : test (fun Ω => Ω.card = 4) s F < (M:ℝ) * (ε * F.card) := by
    unfold test M
    rw [← card_univ,← nsmul_eq_mul,← sum_const]
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro Ω _
    split
    · next hΩ =>
      have eq : (column Ω 0).card + (column Ω 1).card = 4 :=
        (rows_card (Equiv.refl _) (Equiv.refl _) Ω).trans hΩ.1
      by_cases a : (column Ω 0).card ≤ 1
      · exact lt_of_le_of_lt (Nat.cast_le.mpr (image_short (k:=1) (by decide) sup a)) (dirs _)
      by_cases b : (column Ω 1).card ≤ 1
      · exact lt_of_le_of_lt (Nat.cast_le.mpr (image_short (k:=0) (by decide) sup b)) (dirs _)
      exact pr _ hΩ.1 (by omega)
    · exact mul_pos ep (Nat.cast_pos.mpr (card_pos.mpr ne))
  rw [← mul_assoc,show (M:ℝ) * ε = c from mul_div_cancel₀ _ (by positivity)] at up
  exact up.not_ge low

private theorem canonical_dir {u v : ℝ} (hx : normal X = X) (hy : normal Y = Y)
    (hs : supp X = supp Y) (nz : ∃ i, X i j ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (e : ∀ a, X a j * u = Y a j * v) :
    direction j X = direction j Y := by
  have ax : anchor X j * u = anchor Y j * v := by
    unfold anchor
    rw [← hs]
    have hit : ∃ i, (i,j) ∈ supp X := by simpa using nz
    change (if h : ∃ i, (i,j) ∈ supp X then X h.choose j else 1) * u =
      (if h : ∃ i, (i,j) ∈ supp X then Y h.choose j else 1) * v
    rw [dif_pos hit,dif_pos hit]
    exact e _
  funext a
  change X a j = Y a j
  calc
    _ = normal X a j := by rw [hx]
    _ = X a j * u / (anchor X j * u) := by
      rw [mul_div_mul_right _ _ hu,div_eq_mul_inv]; rfl
    _ = normal Y a j := by
      rw [e a,ax,mul_div_mul_right _ _ hv,div_eq_mul_inv]; rfl
    _ = _ := by rw [hy]

private theorem direction_fiber (sv : InProfile 2 z F)
    (sup : ∀ X ∈ F, supp X = s) (can : ∀ X ∈ F, normal X = X)
    {i : Fin 4} (lt : z.1 i < 1) (incl : ∀ a, a ≠ i → (a,j) ∈ Ω)
    (eq : ∀ X ∈ F, ∀ Y ∈ F, obs Ω X = obs Ω Y) :
    (F.image (direction j)).card ≤ 16 := by
  let w (X : Mat 4 2) := factor X Ω j
  have nz (X) (_ : X ∈ F) : w X ≠ 0 := factor_ne X Ω j
  have b := scaled_column_fiber (j:=j) sv lt w nz
    (fun X hx Y hy a ha => measured (eq X hx Y hy) (incl a ha))
  apply le_trans _ b
  apply count_mono
  intro X hx Y hy e
  obtain ⟨S,_⟩ := sv _ hx
  exact canonical_dir (can _ hx) (can _ hy) ((sup _ hx).trans (sup _ hy).symm)
    (col_nonzero S j) (nz X hx) (nz Y hy) (congrFun e)

private theorem low_row (S : CompactSVD X 2) (e : scores S = z) (b : Fin 4) :
    ∃ i, i ≠ b ∧ z.1 i < 1 := by
  have total : ∑ i, z.1 i = 2 := by
    rw [← e]
    change ∑ i, lev S.U i = 2
    simpa using sum_lev S.U S.orthU
  have bn : 0 ≤ z.1 b := by rw [← e]; exact lev_nonneg _ _
  by_contra! no
  have ge := sum_le_sum (s:=(univ : Finset (Fin 4)).erase b)
    (f:=fun _ => (1:ℝ)) (g:=z.1) (fun i h => no i (mem_erase.mp h).1)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at ge
  have eq := sum_erase_add _ z.1 (mem_univ b)
  norm_num at ge
  linarith

private theorem choose_long (sv : InProfile 2 z F) (ne : F.Nonempty) (sup : ∀ X ∈ F, supp X = s)
    (j : Fin 2) : ∃ (i : Fin 4) (Ω : Sample 4 2), z.1 i < 1 ∧
      Ω.card = 4 ∧ meets s Ω ∧ ∀ a, a ≠ i → (a,j) ∈ Ω := by
  obtain ⟨X,hx⟩ := ne
  obtain ⟨S,e⟩ := sv X hx
  obtain ⟨k,jk⟩ := either_other j
  obtain ⟨b,hb⟩ := col_nonzero S j
  obtain ⟨i,ib,lt⟩ := low_row S e b
  obtain ⟨a,ha⟩ := col_nonzero S k
  let f (l : Fin 4) := (l,j)
  let A := ((univ : Finset (Fin 4)).erase i).image f
  let Ω : Sample 4 2 := insert (a,k) A
  have incl (l) (li : l ≠ i) : (l,j) ∈ Ω := mem_insert_of_mem
    (mem_image_of_mem f (mem_erase.mpr ⟨li,mem_univ _⟩))
  have sz : Ω.card = 4 := by
    have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    have no : (a,k) ∉ A := by simp [A,f,jk]
    unfold Ω
    rw [card_insert_of_notMem no]
    unfold A
    rw [card_image_of_injective _ inj,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  refine ⟨i,Ω,lt,sz,?_,incl⟩
  rw [← sup _ hx]
  intro l
  have : l = j ∨ l = k := by omega
  rcases this with rfl|rfl
  · exact ⟨b,mem_supp.mpr hb,incl _ ib.symm⟩
  · exact ⟨a,mem_supp.mpr ha,mem_insert_self ..⟩

private theorem image_paid (sz : Ω.card = 4) (hit : meets s Ω) (F : Finset (Mat 4 2)) :
    ((F.image (obs Ω)).card : ℝ) ≤ amount s F := by
  unfold amount test
  refine le_trans ?_ (single_le_sum (by intro i _; split <;> positivity) (mem_univ Ω))
  rw [if_pos (And.intro sz hit)]

/-- A uniform factor of 16 controls transmission of a whole projective
column by four-entry observations. -/
theorem direction_le (sv : InProfile 2 z F)
    (sup : ∀ X ∈ F, supp X = s) (can : ∀ X ∈ F, normal X = X) (ne : F.Nonempty) (j : Fin 2) :
    ((F.image (direction j)).card : ℝ) ≤ 16 * amount s F := by
  obtain ⟨i,Ω,lt,sz,hit,incl⟩ := choose_long sv ne sup j
  let pre (W : Mat 4 2) := F.filter fun X => obs Ω X = W
  let D (W : Mat 4 2) := (pre W).image (direction j)
  have each (W) (_ : W ∈ F.image (obs Ω)) : (D W).card ≤ 16 := by
    have sub : pre W ⊆ F := filter_subset _ _
    exact direction_fiber (fun X hx => sv X (sub hx)) (fun X hx => sup X (sub hx))
      (fun X hx => can X (sub hx)) lt incl
      (fun X hx Y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have sub : F.image (direction j) ⊆ (F.image (obs Ω)).biUnion D := by
    intro d hd
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hd
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem (obs Ω) hx,mem_image_of_mem _
      (show X ∈ pre (obs Ω X) from mem_filter.mpr ⟨hx,rfl⟩)⟩
  have b := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ each)
  rw [mul_comm]
  exact (Nat.cast_le (α:=ℝ) |>.mpr b).trans (by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (image_paid sz hit F) (by norm_num))

/-- A failed four-entry projection bound has witnesses small in every
one of the 38 images, even for pairs missing one column's support. -/
theorem sparse_of_failure
    (bad : ¬ ∃ c : ℝ, 0 < c ∧ ProjBound (fun Ω : Sample 4 2 => Ω.card = 4)
      (fun _ => True) c) : GlobalSparse := by
  rw [← projective_reduction,projective_zero] at bad
  intro ε ep
  obtain ⟨z,_,s,F,ne,sv,sup,can,low⟩ := bad (ε/16) (by positivity)
  change amount s F < _ at low
  have b : 16 * amount s F < ε * F.card := by linarith
  have dir (j) := (direction_le sv sup can ne j).trans_lt b
  refine ⟨z,s,F,ne,sv,sup,can,dir,?_⟩
  intro Ω sz _
  by_cases hit : meets s Ω
  · exact (image_paid sz hit F).trans_lt (by linarith [amount_nn s F])
  unfold meets at hit
  push_neg at hit
  obtain ⟨j,miss⟩ := hit
  obtain ⟨k,jk⟩ := either_other j
  exact lt_of_le_of_lt (Nat.cast_le.mpr (image_miss jk sup miss)) (dir k)

end
end MatrixCompletion.Nonadaptive.Four
