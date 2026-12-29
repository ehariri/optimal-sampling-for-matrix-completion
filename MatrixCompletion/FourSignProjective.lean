import MatrixCompletion.FourSign

/-! # Projective sign test

Fixing both signs in the first row gives 24 representatives. If a
four-entry mask meets both columns, normalizing one measured sign in
each leaves at most four observable values on the representatives.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Finset Leverage Projective
namespace Four

private def tailRows : SignSet := (univ : SignSet).erase 0

/-- Representatives whose two first-row entries are both one. -/
def positiveSigns := (tailRows.powerset ×ˢ tailRows.powersetCard 2).image signTarget

private theorem positive_first {X} (hx : X ∈ positiveSigns) (j) : X 0 j = 1 := by
  obtain ⟨⟨A,B⟩,h,rfl⟩ := mem_image.mp hx
  obtain ⟨a,b⟩ := mem_product.mp h
  have na : 0 ∉ A := fun h => notMem_erase 0 _ ((mem_powerset.mp a) h)
  have nb : 0 ∉ B := fun h => notMem_erase 0 _ ((mem_powersetCard.mp b).1 h)
  simp [signTarget,polarity,na,nb]

private theorem positive_sq {X} (hx : X ∈ positiveSigns) (i j) : X i j * X i j = 1 := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp hx
  exact target_sq ..

private theorem positive_inj : Set.InjOn normal (positiveSigns : Set (Mat 4 2)) := by
  intro X hx Y hy e
  have same : anchor X = anchor Y := by
    funext j
    have v := congrFun (congrFun e 0) j
    simpa only [normal,stretch_apply,positive_first hx,positive_first hy,one_mul,inv_inj] using v
  calc
    X = stretch (normal X) (anchor X) := (restore X).symm
    _ = Y := by rw [e,same,restore]

private theorem visible_code {Ω : Sample 4 2} (size : Ω.card = 4) (hit : meets univ Ω) :
    (positiveSigns.image (obs Ω)).card ≤ 4 := by
  choose k _ hk using hit
  let E : Sample 4 2 := {(k 0,0),(k 1,1)}
  have subset : E ⊆ Ω := by
    exact insert_subset (hk 0) (singleton_subset_iff.mpr (hk 1))
  have sz : (Ω \ E).card = 2 := by rw [card_sdiff_of_subset subset,size]; simp [E]
  let w (X : Mat 4 2) (j) := X (k j) j
  let F := positiveSigns.image (fun X => stretch X (w X))
  have sq (X) (hx : X ∈ F) (i j) : X i j * X i j = 1 := by
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp hx
    rw [stretch_apply,mul_mul_mul_comm,positive_sq hz]
    exact (one_mul _).trans (positive_sq hz _ _)
  have small := signs_observed sq (Ω \ E)
  rw [sz] at small
  unfold F at small
  rw [image_image] at small
  refine le_trans (count_mono positiveSigns _ _ ?_) small
  intro X hx Y hy e
  have nx (j) : w X j ≠ 0 := left_ne_zero_of_mul ((positive_sq hx _ _).trans_ne one_ne_zero)
  have ny (j) : w Y j ≠ 0 := left_ne_zero_of_mul ((positive_sq hy _ _).trans_ne one_ne_zero)
  rw [← obs_stretch Ω X nx,← obs_stretch Ω Y ny]
  apply congrArg normal
  refine sample_same.mpr fun a ha => ?_
  by_cases h : a ∈ E
  · have pivot (j) : stretch X (w X) (k j) j = stretch Y (w Y) (k j) j :=
      (positive_sq hx _ _).trans (positive_sq hy _ _).symm
    rcases mem_insert.mp h with rfl|h'
    · exact pivot 0
    obtain rfl := mem_singleton.mp h'
    exact pivot 1
  exact sample_same.mp e _ (mem_sdiff.mpr ⟨ha,h⟩)

def canonicalSigns : Finset (Mat 4 2) := positiveSigns.image normal

theorem canonical_signs : canonicalSigns.card = 24 ∧
    InProfile 2 (flat 4 2 2) canonicalSigns ∧
    (∀ X ∈ canonicalSigns, supp X = univ ∧ normal X = X) ∧
    ∀ Ω : Sample 4 2, Ω.card = 4 → meets univ Ω →
      (canonicalSigns.image (obs Ω)).card ≤ 4 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold canonicalSigns
    rw [card_image_of_injOn positive_inj]
    unfold positiveSigns
    rw [card_image_of_injective _ signTarget_inj,card_product,card_powerset,card_powersetCard]
    have size : tailRows.card = 3 := by simp [tailRows]
    rw [size]
    decide
  · intro X hx
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨S,hs⟩ := signs_flat p (mem_powersetCard.mp (mem_product.mp hp).2).2
    obtain ⟨T,ht⟩ := normal_profile S
    exact ⟨T,ht.trans hs⟩
  · intro X hx
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp hx
    constructor
    · rw [normal_supp]
      apply eq_univ_of_forall
      rintro ⟨i,j⟩
      exact mem_supp.mpr (left_ne_zero_of_mul ((positive_sq hz i j).trans_ne one_ne_zero))
    exact normal_stretch _ (fun j => inv_ne_zero (anchor_ne _ _))
  · intro Ω size hit
    unfold canonicalSigns
    rw [image_image]
    have e : obs Ω ∘ normal = obs Ω := by
      funext X
      exact obs_stretch Ω X (fun j => inv_ne_zero (anchor_ne _ _))
    rw [e]
    exact visible_code size hit

end Four
end
end MatrixCompletion.Nonadaptive
