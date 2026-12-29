import MatrixCompletion.FourAlphabet
import MatrixCompletion.FourBalancedCount
import MatrixCompletion.FourLaw
import MatrixCompletion.FourMissing
import MatrixCompletion.FourMix

/-! # Balanced masks suffice for positive success at cost four

The sampler need only draw a uniform pair of rows in each of the two
columns, independently. This equivalence holds for arbitrary row count
and for every prescribed collection of exact profiles. -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective
variable {n : ℕ} {profiles : Scores n 2 → Prop} {c : ℝ}

/-- Thickening a family makes all unbalanced images negligible. -/
theorem thick_bound (hc : 0 < c)
    (pr : ProjBound (fun Ω : Sample n 2 => Ω.card = 4) profiles c)
    {z : Scores n 2} (hz : profiles z) {F : Finset (Mat n 2)} {s : Sample n 2}
    (prof : InProfile 2 z F) (sup : ∀ X ∈ F, supp X = s) (can : ∀ X ∈ F, normal X = X)
    {B : ℝ} (bn : 0 ≤ B) (bd : ∀ Ω : Sample n 2, Balanced Ω →
      ((F.image (obs Ω)).card : ℝ) ≤ B) :
    c * F.card ≤ 98 * Fintype.card (Sample n 2) * B := by
  let D := Fintype.card (Sample n 2)
  obtain ⟨N,hn⟩ := exists_nat_gt ((D:ℝ)/(c/2))
  obtain ⟨M,mp,keep,inj⟩ := mix_far prof can
  obtain ⟨E,A,he,ha,large,box⟩ := label_pool F N mp
  have ep : 0 < (E.card:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt he)
  have small : (D:ℝ) ≤ c/2 * E.card := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp (hn.trans (Nat.cast_lt.mpr he))).le
  have far (w : Fin 2 → ℝ) (h : ∀ j, w j ∈ E) : ∀ j, M ≤ |w j| := fun j => large _ (h j)
  have pre : ∀ X ∈ F, ∀ w : Fin 2 → ℝ, (∀ j, w j ∈ E) → Preserves X w :=
    fun X hx w hw => (keep X hx w (far w hw)).2
  let t : Sample n 2 := univ.filter (fun e => e ∈ s ∨ (e.1,1-e.2) ∈ s)
  have su : ∀ X ∈ F, ∀ w : Fin 2 → ℝ, (∀ j, w j ∈ E) → supp (mix X w) = t := by
    intro X hx w hw
    ext ⟨i,j⟩
    simp only [mem_supp,pre X hx w hw i j,t,mem_filter,mem_univ,true_and,← sup _ hx]
  have count : (thick F E).card = F.card * E.card ^ 2 := by
    unfold thick
    rw [card_image_of_injOn,card_product]
    · simp [Fintype.card_piFinset]
    rintro ⟨X,w⟩ hx ⟨Y,v⟩ hy eq
    obtain ⟨hX,hw⟩ := mem_product.mp hx
    obtain ⟨hY,hv⟩ := mem_product.mp hy
    obtain ⟨rfl,rfl⟩ := inj X hX Y hY w v (far w (Fintype.mem_piFinset.mp hw))
      (far v (Fintype.mem_piFinset.mp hv)) eq
    rfl
  have lower : c * (thick F E).card ≤ test (fun Ω => Ω.card = 4) t (thick F E) := by
    apply pr z hz
    · intro Y hy
      obtain ⟨⟨X,w⟩,h,rfl⟩ := mem_image.mp hy
      obtain ⟨hx,hw⟩ := mem_product.mp h
      obtain ⟨S,e⟩ := (keep _ hx w (far w (Fintype.mem_piFinset.mp hw))).1
      obtain ⟨T,k⟩ := normal_profile S
      exact ⟨T,k.trans e⟩
    · intro Y hy
      obtain ⟨⟨X,w⟩,h,rfl⟩ := mem_image.mp hy
      obtain ⟨hx,hw⟩ := mem_product.mp h
      exact (normal_supp _).trans (su X hx w (Fintype.mem_piFinset.mp hw))
    · intro Y hy
      obtain ⟨p,_,rfl⟩ := mem_image.mp hy
      exact normal_normal _
  have upper : test (fun Ω => Ω.card = 4) t (thick F E) ≤
      (D:ℝ) * (B * (7*E.card)^2 + F.card * E.card) := by
    apply sum_bound
    intro Ω
    split
    · next h =>
      by_cases b : Balanced Ω
      · refine le_add_of_le_of_nonneg ?_ (by positivity)
        have c₁ := (balanced_count prof sup pre box b).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left ha 2))
        refine le_trans (Nat.cast_le.mpr c₁) ?_
        push_cast
        exact mul_le_mul_of_nonneg_right (bd Ω b) (sq_nonneg _)
      refine le_add_of_nonneg_of_le (by positivity) ?_
      exact_mod_cast unbalanced_count su h.1 b
    · positivity
  have both := lower.trans upper
  rw [count,Nat.cast_mul,Nat.cast_pow] at both
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ep)
  change _ ≤ 98 * (D:ℝ) * B * _
  linarith only [both,mul_le_mul_of_nonneg_right small
    (show 0 ≤ (F.card:ℝ)*E.card by positivity)]

theorem balanced_reduction (hc : 0 < c)
    (pr : ProjBound (fun Ω : Sample n 2 => Ω.card = 4) profiles c) :
    ProjBound Balanced profiles (c / (98 * Fintype.card (Sample n 2))) := by
  intro z hz s F prof sup can
  have nn : 0 ≤ test Balanced s F := sum_nonneg fun _ _ => ite_nonneg (Nat.cast_nonneg _) le_rfl
  rcases F.eq_empty_or_nonempty with h|⟨X,hx⟩
  · simpa [h] using nn
  have nz (j : Fin 2) : ∃ i, (i,j) ∈ s := by
    obtain ⟨S,_⟩ := prof _ hx
    obtain ⟨i,hi⟩ := col_nonzero S j
    exact ⟨i,by rw [← sup X hx]; exact mem_supp.mpr hi⟩
  have dp : 0 < Fintype.card (Sample n 2) := Fintype.card_pos
  rw [div_mul_eq_mul_div,div_le_iff₀' (by positivity)]
  exact thick_bound hc pr hz prof sup can nn fun _ => paired_change sup nz

/-- Any successful four-entry experiment can be replaced, at a possibly
smaller but still positive success level, by uniform balanced masks. -/
theorem balanced_iff_four (hn : 2 ≤ n) :
    (∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ Feasible .fixed n 2 2 δ 4) ↔
    (∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ ∀ z, Solves 2 δ z (balancedWeight n)) := by
  rw [balanced_iff_projective hn]
  refine ⟨?_,balanced_feasible hn⟩
  intro h
  have ok := (fixed_positive_projective (show 4 ≤ n*2 by omega)).mp (by simpa using h)
  obtain ⟨c,hc,pr⟩ := ok
  have dp : 0 < Fintype.card (Sample n 2) := Fintype.card_pos
  exact ⟨_,by positivity,balanced_reduction hc pr⟩

end
end MatrixCompletion.Nonadaptive.Four
