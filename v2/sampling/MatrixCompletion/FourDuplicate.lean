import MatrixCompletion.FourDuplicateCount

/-! # A universal upper bound from twelve signed duplicate planes

The balanced mass of any four-entry mask law must be at least twelve
times the requested success probability on the flat profile.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Finset Leverage Projective Four Four.Duplicate

private theorem large_symmetric (N : ℕ) :
    ∃ A : Finset ℝ, N < A.card ∧ (∀ a ∈ A, a ≠ 0) ∧ (∀ a ∈ A, -a ∈ A) := by
  let f (n : ℕ) := (n:ℝ)+1
  let P := (range (N+1)).image f
  have big : P.card = N+1 := by
    unfold P
    rw [card_image_of_injective _ (show Function.Injective f from
      fun a b h => Nat.cast_injective (add_right_cancel h : (a:ℝ) = b)),card_range]
  have nz (a) (ha : a ∈ P) : a ≠ 0 := by
    obtain ⟨n,_,rfl⟩ := mem_image.mp ha
    unfold f
    positivity
  refine ⟨P ∪ P.image Neg.neg,lt_of_lt_of_le (by omega : N < P.card)
    (card_le_card subset_union_left),?_,?_⟩
  · intro a ha
    rcases mem_union.mp ha with h|h
    · exact nz a h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact neg_ne_zero.mpr (nz _ hb)
  intro a ha
  rcases mem_union.mp ha with h|h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h
  rw [neg_neg]
  exact mem_union_left _ hb

/-- The mass carried by masks observing two entries per column. -/
def fourBalancedMass (w : Weight 4 2) : ℝ := ∑ Ω, if Balanced Ω then w Ω else 0

theorem four_duplicate_bound {w : Weight 4 2} {δ : ℝ} (hw : IsLaw w)
    (fixed : Fixed w 4) (ok : Solves 2 δ (flat 4 2 2) w) :
    12 * (1-δ) ≤ fourBalancedMass w := by
  have bn : 0 ≤ fourBalancedMass w := sum_nonneg fun Ω _ => ite_nonneg (hw.1 Ω) le_rfl
  by_contra! gap
  have qp : 0 < 12 * (1-δ) := bn.trans_lt gap
  have ep := sub_pos.mpr gap
  obtain ⟨N,hn⟩ := exists_nat_gt ((12 + 12 * (1-δ)) / (12*(1-δ)-fourBalancedMass w))
  obtain ⟨A,ha,nz,neg⟩ := large_symmetric N
  have pos : 1 ≤ A.card := by omega
  let s := (A.card : ℝ)
  have sp : 0 < s := Nat.cast_pos.mpr pos
  have gt : 12 + 12 * (1-δ) < s * (12*(1-δ)-fourBalancedMass w) :=
    (div_lt_iff₀ ep).mp (hn.trans (Nat.cast_lt.mpr ha))
  have lower : s^4 ≤ (pool A).card + s^3 := by
    unfold s
    exact_mod_cast count_pool nz
  have cut := ok.cut (tests A) (tests_flat A)
  have upper : (1-δ) * (tests A).card ≤
      fourBalancedMass w * s^4 + 12 * s^3 := by
    refine cut.trans ?_
    have add : (∑ Ω, w Ω) * (12 * s^3) = 12 * s^3 := by rw [hw.2,one_mul]
    unfold fourBalancedMass
    conv_rhs => rhs; rw [← add]
    rw [sum_mul,sum_mul,←sum_add_distrib]
    refine sum_le_sum fun Ω _ => ?_
    by_cases zero : w Ω = 0
    · simp only [zero,ite_self,zero_mul,add_zero,le_refl]
    have sz := fixed Ω zero
    split
    · have b : (((tests A).image (sampleProj Ω)).card : ℝ) ≤ s^4 := by
        unfold s
        exact_mod_cast project_count neg sz
      exact (mul_le_mul_of_nonneg_left b (hw.1 _)).trans (le_add_of_nonneg_right
        (mul_nonneg (hw.1 Ω) (by positivity)))
    · next no =>
      rw [zero_mul,zero_add]
      have b : (((tests A).image (sampleProj Ω)).card : ℝ) ≤ 12*s^3 := by
        unfold s
        exact_mod_cast short_count pos sz no
      exact mul_le_mul_of_nonneg_left b (hw.1 _)
  rw [count_tests nz,Nat.cast_mul,Nat.cast_ofNat] at upper
  linarith only [upper,mul_le_mul_of_nonneg_left lower qp.le,
    mul_lt_mul_of_pos_right gt (pow_pos sp 3)]

/-- All four-entry masks together can guarantee at most one twelfth
success, including mixtures over the entire balanced family. -/
theorem four_success_bound {w : Weight 4 2} {δ : ℝ} (hw : IsLaw w)
    (fixed : Fixed w 4) (ok : Solves 2 δ (flat 4 2 2) w) :
    1-δ ≤ 1/12 := by
  have b : fourBalancedMass w ≤ 1 := by
    rw [←hw.2]
    apply sum_le_sum
    intro Ω _
    split
    · exact le_rfl
    · exact hw.1 Ω
  linarith only [b,four_duplicate_bound hw fixed ok]

end
end MatrixCompletion.Nonadaptive
