import MatrixCompletion.FrRates
import MatrixCompletion.FixCross
import MatrixCompletion.BorUnique
import MatrixCompletion.FrEntryUpBase

/-! # Nonadaptive unequal crosses for arbitrary rank and success -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Module
variable {n m r k s t : ℕ} {α δ R : ℝ}

theorem fr_lev_cap (U : Mat n r) (gram : U.transpose * U = 1) (i : Fin n) :
    lev U i ≤ 1 := by
  let W := Submodule.span ℝ ({U i} : Set (Fin r → ℝ))
  have mem : U i ∈ W := Submodule.subset_span (Set.mem_singleton _)
  have le := single_le_sum (f := fun j => if U j ∈ W then lev U j else 0)
    (fun j _ => ite_nonneg (lev_nonneg U j) le_rfl) (mem_univ i)
  simp only [if_pos mem] at le
  refine (le.trans (leverage_in_span U gram W)).trans ?_
  have d : finrank ℝ W ≤ 1 := by
    simpa using finrank_span_le_card (R:=ℝ) ({U i} : Set (Fin r → ℝ))
  exact_mod_cast d

open private normalized_scores from MatrixCompletion.NAApproxCross
open private axisLaw rectCross rectCross_bound rectCrossLaw rectCross_law rectCross_chance
  from MatrixCompletion.FixCross

private theorem fr_axis (hn : 0 < n) (hr : 0 < r) (U : Mat n r)
    (gram : U.transpose * U = 1) (u : Fin n → ℝ)
    (hu : ∀ i, lev U i ≤ u i) (su : ∑ i, u i ≤ α*r) :
    (∀ i, 0 ≤ axisLaw (α*r) u i) ∧ (∑ i, axisLaw (α*r) u i = 1) ∧
      ∀ i, lev U i ≤ min (α*r) (n:ℝ) * axisLaw (α*r) u i := by
  by_cases small : α*r ≤ (n:ℝ)
  · simpa only [axisLaw,if_pos small,min_eq_left small] using
      normalized_scores U gram hr u hu su
  simp only [axisLaw,if_neg small,min_eq_right (le_of_not_ge small)]
  refine ⟨fun _ => by positivity,by simp [hn.ne'],?_⟩
  intro i
  rw [mul_div_cancel₀ _ (by positivity)]
  exact fr_lev_cap U gram i

def frHit (r t : ℕ) (R : ℝ) := (max 0 (1 - Real.exp (-((t:ℝ)-r)/R)))^r

open private missingDim missing_drop span_step from MatrixCompletion.HigherFixedFrame
theorem fr_span (U : Mat n r) (gram : U.transpose * U = 1)
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (hr : 0 < r) (hR : (r:ℝ) ≤ R) (dom : ∀ i, lev U i ≤ R * p i)
    : frHit r t R ≤ ∑ x : Fin t → Fin n, if rowSpan U x = ⊤ then ∏ j, p (x j) else 0 := by
  have Rp : 0 < R := lt_of_lt_of_le (by positivity) hR
  have eq (x : Fin t → Fin n) : missingDim U t x = 0 ↔ rowSpan U x = ⊤ := by
    constructor
    · intro h
      by_contra bad
      have gap := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr bad)
      rw [finrank_top,finrank_pi,Fintype.card_fin] at gap
      unfold missingDim at h
      omega
    · intro h
      rw [missingDim,h,finrank_top,finrank_pi,Fintype.card_fin,Nat.sub_self]
  have mono (k x i) : missingDim U (k+1) (Fin.cons i x) ≤ missingDim U k x :=
    Nat.sub_le_sub_left (Submodule.finrank_mono (span_step U k x i)) r
  have g := draw_cover Rp hp sp (missingDim U) r (fun _ => Nat.sub_le _ _) mono
    (missing_drop U gram hp Rp dom) t
  simpa only [eq] using g

private theorem fr_rect_good {X : Mat n m} (S : CompactSVD X r)
    {p : Fin n → ℝ} {q : Fin m → ℝ} {a b : ℝ}
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (sq : ∑ i, q i = 1)
    (hr : 0 < r) (ha : (r:ℝ) ≤ a) (hb : (r:ℝ) ≤ b)
    (domU : ∀ i, lev S.U i ≤ a * p i) (domV : ∀ i, lev S.V i ≤ b * q i)
    (ok : 1-δ ≤ frHit r s a * frHit r t b) :
    1 - δ ≤ chance (rectCrossLaw p q s t) (fun Ω => SameRankUnique r Ω X) := by
  have pu := fr_span S.U S.orthU hp sp hr ha domU (t:=s)
  have pv := fr_span S.V S.orthV hq sq hr hb domV (t:=t)
  have lo : 0 ≤ frHit r t b := pow_nonneg (le_max_left _ _) _
  rw [rectCross_chance]
  refine ok.trans ((mul_le_mul pu pv lo
    (sum_nonneg fun _ _ => ite_nonneg (prod_nonneg fun _ _ => hp _) le_rfl)).trans ?_)
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  have nn : 0 ≤ (∏ j, p (x j)) * (∏ j, q (y j)) :=
    mul_nonneg (prod_nonneg fun _ _ => hp _) (prod_nonneg fun _ _ => hq _)
  by_cases hx : rowSpan S.U x = ⊤
  · by_cases hy : rowSpan S.V y = ⊤
    · have recov : SameRankUnique r (rectCross x y) X :=
        cross_recovery S x y hx hy
          (fun i j => mem_union_left _ (mem_product.mpr ⟨mem_image_of_mem _ (mem_univ i),mem_univ j⟩))
          (fun i j => mem_union_right _ (mem_product.mpr ⟨mem_univ i,mem_image_of_mem _ (mem_univ j)⟩))
      simp only [if_pos hx,if_pos hy,if_pos recov,le_refl]
    rw [if_neg hy,mul_zero]
    exact ite_nonneg nn le_rfl
  rw [if_neg hx,zero_mul]
  exact ite_nonneg nn le_rfl

theorem fr_cross (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hs : 0 < s) (ht : 0 < t)
    (ok : 1-δ ≤ frHit r s (min (α*r) (n:ℝ)) * frHit r t (min (α*r) (m:ℝ))) :
    FrBor .fixed n m r α (1-δ) (min ((n:ℝ)*m) ((s:ℝ)*m+t*n)) := by
  let k := min (n*m) (s*m+t*n)
  have hm := hr.trans_le hrm
  have ar : (r:ℝ) ≤ α*r := le_mul_of_one_le_left (by positivity) ha
  have hn := hm.trans_le hmn
  refine ⟨k,?_⟩
  intro u v su sv realized
  obtain ⟨X₀,S₀,h₁,h₂⟩ := realized
  obtain ⟨hp,sp,_⟩ := fr_axis hn hr S₀.U S₀.orthU u h₁ su
  obtain ⟨hq,sq,_⟩ := fr_axis hm hr S₀.V S₀.orthV v h₂ sv
  have law := rectCross_law hp sp hq sq s t
  have bound (Ω) (nw : rectCrossLaw (axisLaw (α*r) u) (axisLaw (α*r) v) s t Ω ≠ 0) : Ω.card ≤ k := by
    by_contra! lt
    refine nw (sum_eq_zero fun x _ => sum_eq_zero fun y _ => if_neg ?_)
    rintro rfl
    exact lt.not_ge ((rectCross_bound hs ht x y).trans
      (min_le_min le_rfl (Nat.sub_le _ _)))
  obtain ⟨w,hw,fixed,dom⟩ := pad law (min_le_left _ _) bound
  obtain ⟨A,g⟩ := bor_unique n m r
  refine ⟨w,hw,fixed,?_,Sample n m,inferInstance,id,w,
    hw.1,hw.2,fun _ => rfl,A,?_⟩
  · rw [fixed_cost hw fixed]
    simp
  intro X S hU hV
  have du := (fr_axis hn hr S.U S.orthU u hU su).2.2
  have dv := (fr_axis hm hr S.V S.orthV v hV sv).2.2
  have good := fr_rect_good S hp sp hq sq hr
    (le_min ar (by exact_mod_cast hrm.trans hmn)) (le_min ar (by exact_mod_cast hrm)) du dv ok
  refine (good.trans (dom _ (sameRank_mono r X))).trans (sum_le_sum fun Ω _ => ?_)
  simp only [id_eq]
  split
  · next h => rw [g _ _ S h,mul_one]
  exact mul_nonneg (hw.1 Ω) ((A Ω).nonneg _ _)

end
end MatrixCompletion.Nonadaptive
