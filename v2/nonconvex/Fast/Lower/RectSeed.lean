import Fast.Lower.BlockSeed
import Fast.Lower.BlockEqualize

/-!
Adapted from the local proof project `optimal-sampling-for-matrix-completion-four`,
module `MatrixCompletion.RectSeed`. This copy uses the present project's
definitions of masks, compact singular decompositions and incoherence.
-/

/-! # Localizing prescribed columns in disjoint blocks of any feasible size -/

namespace MatrixCompletion.Minimax
noncomputable section
open Finset Classical

/-- There is room for k blocks of w rows. Each block has enough target
energy to accommodate one orthonormal column, including when w = 1. -/
theorem localize_blocks {n r k w : ℕ} (hn : 0 < n) (hrn : r ≤ n) (hkr : k ≤ r)
    (hw : 1 ≤ w) (fit : k*w ≤ n) (high : n ≤ w*r) :
    ∃ U : Mat n r, ∃ B : Fin k → Finset (Fin n), ∃ f : Fin k ↪ Fin r,
      U.transpose * U = 1 ∧ (∀ i, energy U i = (r : ℝ)/n) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ (∀ i, (B i).card = w) ∧
      (∀ i, ∀ a ∉ B i, U a (f i) = 0) := by
  let a := (r : ℝ)/n
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have lo : 1 ≤ w*a := by
    unfold a
    rw [← mul_div_assoc, le_div_iff₀ np, one_mul]
    exact_mod_cast high
  have hi : a ≤ 1 := by
    apply (div_le_iff₀ np).mpr
    simpa using (show (r:ℝ) ≤ n by exact_mod_cast hrn)
  obtain ⟨ix⟩ : Nonempty ((Fin k × Fin w) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using fit)
  let z : Fin w := ⟨0,hw⟩
  let B (b : Fin k) := univ.image (fun u : Fin w => ix (b,u))
  let c : Fin k ↪ Fin n := ⟨fun b => ix (b,z), fun _ _ eq => congrArg Prod.fst (ix.injective eq)⟩
  have cm (b) : c b ∈ B b := mem_image.mpr ⟨z,mem_univ _,rfl⟩
  have size (b) : (B b).card = w := by
    have inj : Function.Injective (fun u : Fin w => ix (b,u)) :=
      fun _ _ eq => congrArg Prod.snd (ix.injective eq)
    simp [B,card_image_of_injective _ inj]
  have disj (b j) (hne : b ≠ j) : Disjoint (B b) (B j) := by
    apply disjoint_left.mpr
    intro i h1 h2
    obtain ⟨u,_,rfl⟩ := mem_image.mp h1
    obtain ⟨v,_,eq⟩ := mem_image.mp h2
    exact hne (congrArg Prod.fst (ix.injective eq.symm))
  obtain ⟨t,tr,tbal⟩ : ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ ((w:ℝ)-1)*t = w*a-1 := by
    rcases eq_or_lt_of_le (show (1:ℝ) ≤ w by exact_mod_cast hw) with eq | lt
    · refine ⟨0,by norm_num,?_⟩
      rw [← eq] at lo ⊢
      linarith
    · have pos : (0:ℝ) < w - 1 := sub_pos.mpr lt
      refine ⟨(w*a-1)/((w:ℝ)-1),⟨div_nonneg (sub_nonneg.mpr lo) pos.le,?_⟩,
        mul_div_cancel₀ _ pos.ne'⟩
      apply (div_le_iff₀ pos).mpr
      linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) w)]
  let d (i : Fin n) : ℝ := a + ∑ b : Fin k,
    if i ∈ B b then (if c b = i then -a else t-a) else 0
  have db (b) (i) (h : i ∈ B b) : d i = if c b = i then 0 else t := by
    unfold d
    rw [sum_eq_single b]
    · simp only [if_pos h]
      split <;> ring
    · intro j _ ne
      exact if_neg (disjoint_right.mp (disj j b ne) h)
    · simp
  have dout (i) (h : ∀ b, i ∉ B b) : d i = a := by simp [d,h]
  have ranged (i) : 0 ≤ d i ∧ d i ≤ 1 := by
    by_cases hc : ∃ b, i ∈ B b
    · obtain ⟨b,h⟩ := hc
      rw [db b i h]
      split
      · norm_num
      · exact tr
    push_neg at hc
    rw [dout i hc]
    exact ⟨by unfold a; positivity,hi⟩
  have sumd : ∑ i, d i = ((r-k : ℕ) : ℝ) := by
    have one (b : Fin k) :
        (∑ i, if i ∈ B b then (if c b = i then -a else t-a) else 0) = -1 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [← add_sum_erase _ _ (cm b), if_pos rfl]
      have erase : ∑ i ∈ (B b).erase (c b), (if c b = i then -a else t-a) =
          ∑ _i ∈ (B b).erase (c b), (t-a) :=
        sum_congr rfl fun _ hi => if_neg (mem_erase.mp hi).1.symm
      rw [erase,sum_const,card_erase_of_mem (cm b),size]
      rw [nsmul_eq_mul, Nat.cast_sub hw, Nat.cast_one]
      linarith only [tbal]
    unfold d
    rw [sum_add_distrib, sum_comm (f := fun i b => if i ∈ B b then
      (if c b = i then -a else t-a) else 0)]
    simp_rw [one]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hkr]
    unfold a
    field_simp
    ring
  obtain ⟨U,f,g,e,supp⟩ := frame_seed hkr c d ranged (fun b => by simp [db b _ (cm b)]) sumd
  have en (b) (i) (h : i ∈ B b) : energy U i = if c b = i then 1 else t := by
    rw [e,db b i h]
    have iff : (∃ j, c j = i) ↔ c b = i := by
      constructor
      · rintro ⟨j,rfl⟩
        by_contra ne
        exact disjoint_left.mp (disj b j (by rintro rfl; exact ne rfl)) h (cm j)
      exact fun eq => ⟨b,eq⟩
    by_cases he : c b = i <;> simp [iff,he]
  have totals (b) : ∑ i ∈ B b, energy U i = (B b).card * a := by
    rw [← add_sum_erase _ _ (cm b), en b _ (cm b), if_pos rfl]
    have erase : ∑ i ∈ (B b).erase (c b), energy U i =
        ∑ _i ∈ (B b).erase (c b), t := by
      apply sum_congr rfl
      intro i h
      rw [en b i (mem_erase.mp h).2,if_neg (mem_erase.mp h).1.symm]
    rw [erase,sum_const,card_erase_of_mem (cm b),size]
    rw [nsmul_eq_mul, Nat.cast_sub hw, Nat.cast_one]
    linarith only [tbal]
  have out (i) (h : ∀ b, i ∉ B b) : energy U i = a := by
    have none : ¬∃ b, c b = i := by rintro ⟨b,rfl⟩; exact h b (cm b)
    rw [e,if_neg none,zero_add,dout i h]
  obtain ⟨V,vg,ve,vs⟩ := equalize_blocks U B disj a totals out f
    (fun b i h => supp b i (by rintro rfl; exact h (cm b)))
  exact ⟨V,B,f,vg.trans g,ve,disj,size,vs⟩

end
end MatrixCompletion.Minimax
