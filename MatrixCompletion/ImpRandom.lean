import MatrixCompletion.NAEnvelope

/-! # Rank-one recovery from random crosses under leverage upper bounds

The deficiency of a rank-one frame is exactly the indicator of failure to
span. Keeping its geometric decay gives a bound that vanishes at α = 1
as soon as at least one row and one column are sampled.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Module

variable {n m k : ℕ} {α δ : ℝ}

private theorem imp_frame (U : Mat n 1) (gram : U.transpose * U = 1)
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (ha : 1 ≤ α) (dom : ∀ i, lev U i ≤ α * p i) (k : ℕ) :
    1 - (1 - 1/α)^k ≤ ∑ x : Fin k → Fin n, if rowSpan U x = ⊤ then ∏ j, p (x j) else 0 := by
  have h := expected_deficiency U gram hp sp ha dom k
  simp only [Nat.cast_one, one_mul] at h
  refine (sub_le_sub_left h 1).trans ?_
  conv_lhs => lhs; rw [← one_pow k, ← sp, Fintype.sum_pow]
  rw [← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases full : rowSpan U x = ⊤
  · have dim : finrank ℝ (rowSpan U x) = 1 := by
      rw [full,finrank_top,finrank_pi,Fintype.card_fin]
    simp [deficiency,full,dim]
  · have gap := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr full)
    rw [finrank_top,finrank_pi,Fintype.card_fin] at gap
    have zero : finrank ℝ (rowSpan U x) = 0 := by omega
    simp [deficiency,full,zero]

private theorem imp_cross {X : Mat n m} (S : CompactSVD X 1)
    {p : Fin n → ℝ} {q : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (sq : ∑ i, q i = 1)
    (ha : 1 ≤ α) (domU : ∀ i, lev S.U i ≤ α * p i) (domV : ∀ i, lev S.V i ≤ α * q i)
    (tail : 2*(1 - 1/α)^k ≤ δ) :
    1 - δ ≤ chance (crossLaw p q k) (fun Ω => SameRankUnique 1 Ω X) := by
  have pu := imp_frame S.U S.orthU hp sp ha domU k
  have pv := imp_frame S.V S.orthV hq sq ha domV k
  have ap : 0 < α := zero_lt_one.trans_le ha
  have lo : 0 ≤ 1 - (1 - 1/α)^k :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr ((div_le_one ap).mpr ha))
      (sub_le_self _ (by positivity)))
  have both : 1 - δ ≤ (1 - (1 - 1/α)^k) * (1 - (1 - 1/α)^k) := by
    linarith only [tail,sq_nonneg ((1 - 1/α)^k)]
  rw [cross_chance]
  refine both.trans ((mul_le_mul pu pv lo (lo.trans pu)).trans ?_)
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  have nn : 0 ≤ (∏ j, p (x j)) * (∏ j, q (y j)) :=
    mul_nonneg (prod_nonneg fun _ _ => hp _) (prod_nonneg fun _ _ => hq _)
  by_cases hx : rowSpan S.U x = ⊤
  · by_cases hy : rowSpan S.V y = ⊤
    · have ok : SameRankUnique 1 (crossMask x y) X :=
        cross_recovery S x y hx hy
          (fun i j => mem_union_left _ (mem_product.mpr ⟨mem_image_of_mem _ (mem_univ i),mem_univ j⟩))
          (fun i j => mem_union_right _ (mem_product.mpr ⟨mem_univ i,mem_image_of_mem _ (mem_univ j)⟩))
      simp only [if_pos hx,if_pos hy,if_pos ok,le_refl]
    rw [if_neg hy,mul_zero]
    exact ite_nonneg nn le_rfl
  rw [if_neg hx,zero_mul]
  exact ite_nonneg nn le_rfl

open private normalized_scores from MatrixCompletion.NAApproxCross in
/-- Normalize each supplied vector, sample k full rows and k full columns,
then pad the mask to the common size min(nm,k(n+m)). -/
theorem imp_random_fixed (_hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α) (_hk : 0 < k)
    (tail : 2*(1 - 1/α)^k ≤ δ) : EnvelopeFeasible .fixed n m 1 α δ (2*(n:ℝ)*k) := by
  let t := min (n*m) (k*(n+m))
  have bound : (t:ℝ) ≤ 2*(n:ℝ)*k := by
    refine (Nat.cast_le.mpr (min_le_right _ _)).trans ?_
    push_cast
    rw [mul_comm (k:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith only [show (m:ℝ) ≤ n by exact_mod_cast hmn])
      (Nat.cast_nonneg _)
  refine ⟨t,?_⟩
  intro u v su sv realized
  obtain ⟨X₀,S₀,h₁,h₂⟩ := realized
  obtain ⟨hp,sp,_⟩ := normalized_scores S₀.U S₀.orthU one_pos u h₁ su
  obtain ⟨hq,sq,_⟩ := normalized_scores S₀.V S₀.orthV one_pos v h₂ sv
  have law := cross_law hp sp hq sq k
  obtain ⟨w,hw,fixed,dom⟩ := pad law (show t ≤ n*m from min_le_left _ _) (fun _ h => cross_size h)
  refine ⟨w,hw,fixed,(fixed_cost hw fixed).trans_le bound,
    Sample n m,inferInstance,id,w,hw.1,hw.2,fun _ => rfl,rankDecoder n m 1,?_⟩
  intro X S hU hV
  have du := (normalized_scores S.U S.orthU one_pos u hU su).2.2
  have dv := (normalized_scores S.V S.orthV one_pos v hV sv).2.2
  simp only [Nat.cast_one,mul_one] at du dv
  have good := imp_cross S hp sp hq sq ha du dv tail
  exact (rankDecoder_risk hw S).trans (sub_le_comm.mp (good.trans (dom _ (sameRank_mono 1 X))))

/-- The geometric rank-one bound is valid for arbitrary joint masks. -/
theorem imp_random (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α) (hk : 0 < k)
    (tail : 2*(1 - 1/α)^k ≤ δ) : EnvelopeFeasible .joint n m 1 α δ (2*(n:ℝ)*k) := by
  obtain ⟨t,plan⟩ := imp_random_fixed hm hmn ha hk tail
  refine ⟨t,fun u v su sv hz => ?_⟩
  obtain ⟨w,hw,_,bnd,ok⟩ := plan u v su sv hz
  exact ⟨w,hw,trivial,bnd,ok⟩

end
end MatrixCompletion.Nonadaptive
