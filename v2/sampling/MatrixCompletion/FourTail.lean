import MatrixCompletion.FourDuplicate

/-! # Flat-profile success for arbitrary random mask sizes

Only masks with at least five observations escape the bound from the
twelve signed duplicate planes. The argument uses the cut directly
with one family for all mask sizes.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Finset Leverage Projective Four Four.Duplicate

private theorem alphabet_bound {A : Finset ℝ} (symm : ∀ a ∈ A, -a ∈ A) {Ω : Sample 4 2} :
    ((tests A).image (sampleProj Ω)).card ≤ A.card ^ Ω.card := by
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
  simp [T,Fintype.card_piFinset]


private theorem mask_bound {w : Weight 4 2} (hw : IsLaw w) {A : Finset ℝ}
    (pos : 1 ≤ A.card) (neg : ∀ a ∈ A, -a ∈ A) (Ω : Sample 4 2) :
    w Ω * ((tests A).image (sampleProj Ω)).card ≤
      (if Balanced Ω then w Ω else 0) * (A.card:ℝ)^4 + w Ω * (12 * (A.card:ℝ)^3) +
      (if 5 ≤ Ω.card then w Ω else 0) * (tests A).card := by
  have wn := hw.1 Ω
  have first : 0 ≤ (if Balanced Ω then w Ω else 0) * (A.card:ℝ)^4 :=
    mul_nonneg (ite_nonneg wn le_rfl) (by positivity)
  have second : 0 ≤ w Ω * (12 * (A.card:ℝ)^3) := by positivity
  by_cases big : 5 ≤ Ω.card
  · rw [if_pos big]
    refine le_add_of_nonneg_of_le (add_nonneg first second)
      (mul_le_mul_of_nonneg_left ?_ wn)
    exact Nat.cast_le.mpr card_image_le
  rw [if_neg big,zero_mul,add_zero]
  by_cases bal : Balanced Ω
  · rw [if_pos bal]
    refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ wn) second
    exact_mod_cast project_count neg (balanced_card bal)
  refine le_add_of_nonneg_of_le first (mul_le_mul_of_nonneg_left ?_ wn)
  have b : ((tests A).image (sampleProj Ω)).card ≤ 12 * A.card^3 := by
    by_cases eq : Ω.card = 4
    · exact short_count pos eq bal
    have h := (alphabet_bound (Ω:=Ω) neg).trans (Nat.pow_le_pow_right pos
      (by omega : Ω.card ≤ 3))
    omega
  exact_mod_cast b

open private large_symmetric from MatrixCompletion.FourDuplicate in
/-- The contribution of masks of size at most four is bounded by a
twelfth of the balanced mass, even when larger masks are also allowed. -/
theorem four_tail_bound {w : Weight 4 2} {δ : ℝ} (hw : IsLaw w)
    (ok : Solves 2 δ (flat 4 2 2) w) :
    1-δ ≤ fourBalancedMass w / 12 + chance w (fun Ω => 5 ≤ Ω.card) := by
  let tail := chance w (fun Ω => 5 ≤ Ω.card)
  let q := 1-δ-tail
  have bn : 0 ≤ fourBalancedMass w := sum_nonneg fun Ω _ => ite_nonneg (hw.1 Ω) le_rfl
  by_contra! fail
  have gap : fourBalancedMass w < 12*q := by
    change _ + tail < _ at fail
    unfold q
    linarith only [fail]
  have qp : 0 < 12 * q := bn.trans_lt gap
  have ep := sub_pos.mpr gap
  obtain ⟨N,hn⟩ := exists_nat_gt ((12 + 12*q) / (12*q-fourBalancedMass w))
  obtain ⟨A,ha,nz,neg⟩ := large_symmetric N
  have pos : 1 ≤ A.card := by omega
  let s := (A.card : ℝ)
  have sp : 0 < s := Nat.cast_pos.mpr pos
  have gt : 12 + 12*q < s * (12*q-fourBalancedMass w) :=
    (div_lt_iff₀ ep).mp (hn.trans (Nat.cast_lt.mpr ha))
  have lower : s^4 ≤ (pool A).card + s^3 := by
    unfold s
    exact_mod_cast count_pool nz
  have upper : q * (tests A).card ≤ fourBalancedMass w * s^4 + 12 * s^3 := by
    have cut := (ok.cut (tests A) (tests_flat A)).trans
      (sum_le_sum (s:=univ) fun Ω _ => mask_bound hw pos neg Ω)
    rw [sum_add_distrib,sum_add_distrib,←sum_mul,←sum_mul,←sum_mul,hw.2,one_mul] at cut
    unfold q
    rw [sub_mul,sub_le_iff_le_add]
    unfold tail chance
    dsimp only
    refine cut.trans (le_of_eq (congrArg (fun u : ℝ =>
      fourBalancedMass w * s^4 + 12*s^3 + u * (tests A).card) ?_))
    refine sum_congr rfl fun Ω _ => ?_
    by_cases h : 5 ≤ Ω.card
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h]
  rw [count_tests nz,Nat.cast_mul,Nat.cast_ofNat] at upper
  linarith only [upper,mul_le_mul_of_nonneg_left lower qp.le,
    mul_lt_mul_of_pos_right gt (pow_pos sp 3)]

end
end MatrixCompletion.Nonadaptive
