import MatrixCompletion.HigherFixedFrame
import MatrixCompletion.NAConstruct

/-! # Fixed-size cross sampling at all success levels -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage
variable {n m r t : ℕ} {δ : ℝ}

/-- Fixed-size rate for arbitrary randomized masks at rank at least two. -/
def higherFixedRate (n m r : ℕ) (δ : ℝ) : ℝ :=
  min (↑(n*m) : ℝ) (↑(n*r) * (1 + max 0 (Real.log ((r:ℝ) / (-Real.log (1-δ))))))

theorem higher_cross {X : Mat n m} (S : CompactSVD X r)
    {p : Fin n → ℝ} {q : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (sq : ∑ i, q i = 1)
    {R : ℝ} (hr : 0 < r) (hR : (r:ℝ) ≤ R)
    (domU : ∀ i, lev S.U i ≤ R * p i) (domV : ∀ i, lev S.V i ≤ R * q i)
    (hd : 0 < δ) (hu : δ < 1)
    (ht : R * (3 + max 0 (Real.log ((r:ℝ) / (-Real.log (1-δ))))) ≤ (t:ℝ)) :
    1 - δ ≤ chance (crossLaw p q t) (fun Ω => SameRankUnique r Ω X) := by
  have ha := neg_pos.mpr (Real.log_neg (sub_pos.mpr hu) (sub_lt_self 1 hd))
  have pu := higher_span S.U S.orthU hp sp hr hR domU ha ht
  have pv := higher_span S.V S.orthV hq sq hr hR domV ha ht
  have lo := (Real.exp_pos (- -Real.log (1-δ) / 2)).le
  have eq : 1-δ = Real.exp (- -Real.log (1-δ)/2) * Real.exp (- -Real.log (1-δ)/2) := by
    rw [← Real.exp_add,neg_neg,add_halves,Real.exp_log (sub_pos.mpr hu)]
  rw [cross_chance]
  refine (le_of_eq eq).trans ?_
  refine (mul_le_mul pu pv lo (lo.trans pu)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  have nn : 0 ≤ (∏ j, p (x j)) * (∏ j, q (y j)) :=
    mul_nonneg (prod_nonneg fun _ _ => hp _) (prod_nonneg fun _ _ => hq _)
  by_cases hx : rowSpan S.U x = ⊤
  · by_cases hy : rowSpan S.V y = ⊤
    · have recov : SameRankUnique r (crossMask x y) X :=
        cross_recovery S x y hx hy
          (fun i j => mem_union_left _ (mem_product.mpr ⟨mem_image_of_mem _ (mem_univ i),mem_univ j⟩))
          (fun i j => mem_union_right _ (mem_product.mpr ⟨mem_univ i,mem_image_of_mem _ (mem_univ j)⟩))
      simp only [if_pos hx,if_pos hy,if_pos recov,le_refl]
    rw [if_neg hy,mul_zero]
    split <;> first | assumption | exact le_rfl
  rw [if_neg hx,zero_mul]
  split <;> first | assumption | exact le_rfl

private theorem fixed_cross_size (hr : 0 < r) (hmn : m ≤ n) (u : ℝ) (hu : 0 ≤ u) :
    ((min (n*m) (⌈(r:ℝ) * (3+u)⌉₊ * (n+m)) : ℕ) : ℝ) ≤
      8 * min (↑(n*m) : ℝ) (↑(n*r) * (1+u)) := by
  have rp : (1:ℝ) ≤ r := by exact_mod_cast hr
  have cap : (⌈(r:ℝ) * (3+u)⌉₊ : ℝ) ≤ 4 * (r * (1+u)) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (r:ℝ)*(3+u) by positivity)
    linarith only [h,rp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hu]
  rw [Nat.cast_min,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
  refine min_le_min (le_mul_of_one_le_left (by positivity) (by norm_num)) ?_
  have h : (n:ℝ)+m ≤ 2*n := by linarith only [show (m:ℝ) ≤ n by exact_mod_cast hmn]
  exact (mul_le_mul cap h (by positivity) (by positivity)).trans_eq (by ring)

/-- A single fixed number of observations suffices on every score profile.
The chosen mask is a random cross padded to the common cardinality. -/
theorem higher_fixed_upper (hr : 0 < r) (hmn : m ≤ n) (hd : 0 < δ) (hu : δ < 1) :
    Feasible .fixed n m r δ (8 * higherFixedRate n m r δ) := by
  let u := max 0 (Real.log ((r:ℝ) / (-Real.log (1-δ))))
  let t := ⌈(r:ℝ) * (3+u)⌉₊
  let k := min (n*m) (t*(n+m))
  refine ⟨k,fun z hz => ?_⟩
  let p := fun i => z.1 i / r
  let q := fun i => z.2 i / r
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  obtain ⟨X₀,S₀,eq⟩ := hz
  have hp (i) : 0 ≤ p i := by
    unfold p
    rw [← eq]
    exact div_nonneg (lev_nonneg S₀.U i) rp.le
  have hq (i) : 0 ≤ q i := by
    unfold q
    rw [← eq]
    exact div_nonneg (lev_nonneg S₀.V i) rp.le
  have sp : ∑ i, p i = 1 := by
    unfold p
    rw [← eq, ← sum_div]
    exact (congrArg (· / (r:ℝ)) (sum_lev S₀.U S₀.orthU)).trans (div_self rp.ne')
  have sq : ∑ i, q i = 1 := by
    unfold q
    rw [← eq, ← sum_div]
    exact (congrArg (· / (r:ℝ)) (sum_lev S₀.V S₀.orthV)).trans (div_self rp.ne')
  have hw := cross_law hp sp hq sq t
  have size (Ω : Sample n m) (h : crossLaw p q t Ω ≠ 0) : Ω.card ≤ k := cross_size h
  obtain ⟨v,hv,fixed,dom⟩ := pad hw (min_le_left _ _) size
  refine ⟨v,hv,fixed,?_,rank_solves hv ?_⟩
  · rw [fixed_cost hv fixed]
    exact fixed_cross_size hr hmn u (le_max_left _ _)
  · intro X S heq
    refine le_trans ?_ (dom _ (sameRank_mono r X))
    apply higher_cross S hp sp hq sq hr le_rfl _ _ hd hu (Nat.le_ceil _)
    · intro i
      unfold p
      rw [← heq,mul_div_cancel₀ _ rp.ne']
      exact le_rfl
    · intro i
      unfold q
      rw [← heq,mul_div_cancel₀ _ rp.ne']
      exact le_rfl

end
end MatrixCompletion.Nonadaptive
