import MatrixCompletion.NAFrame
import MatrixCompletion.NACUR

/-! # Random full rows and columns chosen before observing values

The row and column records are independent tuples. Their union is a single
random mask whose size is bounded for every outcome. -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage

variable {n m r t : ℕ}

def crossMask (x : Fin t → Fin n) (y : Fin t → Fin m) : Sample n m :=
  ((univ.image x) ×ˢ univ) ∪ (univ ×ˢ (univ.image y))

theorem cross_card (x : Fin t → Fin n) (y : Fin t → Fin m) :
    (crossMask x y).card ≤ t * (n+m) := by
  unfold crossMask
  refine (card_union_le _ _).trans ?_
  rw [card_product,card_product,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  have a : (univ.image x).card ≤ t := by simpa using (card_image_le (f:=x) (s:=univ))
  have b : (univ.image y).card ≤ t := by simpa using (card_image_le (f:=y) (s:=univ))
  nlinarith

/-- The probability of a mask, summing over all ordered records yielding it. -/
def crossLaw (p : Fin n → ℝ) (q : Fin m → ℝ) (t : ℕ) : Weight n m := fun Ω =>
  ∑ x : Fin t → Fin n, ∑ y : Fin t → Fin m,
    if crossMask x y = Ω then (∏ j, p (x j)) * (∏ j, q (y j)) else 0

theorem cross_chance (p : Fin n → ℝ) (q : Fin m → ℝ) (t : ℕ) (E : Sample n m → Prop) :
    chance (crossLaw p q t) E =
      ∑ x : Fin t → Fin n, ∑ y : Fin t → Fin m,
        if E (crossMask x y) then (∏ j, p (x j)) * (∏ j, q (y j)) else 0 := by
  unfold chance crossLaw
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp [sum_ite_eq]

theorem cross_law {p : Fin n → ℝ} {q : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (sq : ∑ i, q i = 1)
    (t : ℕ) : IsLaw (crossLaw p q t) := by
  constructor
  · intro Ω
    refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
    split_ifs
    · exact mul_nonneg (prod_nonneg fun j _ => hp _) (prod_nonneg fun j _ => hq _)
    · exact le_rfl
  · have h := cross_chance p q t (fun _ => True)
    simp only [chance,if_true] at h
    rw [h]
    simp_rw [← mul_sum, ← Fintype.sum_pow, sq, one_pow, mul_one]
    rw [← Fintype.sum_pow, sp, one_pow]

theorem cross_size {p : Fin n → ℝ} {q : Fin m → ℝ} {Ω : Sample n m}
    (h : crossLaw p q t Ω ≠ 0) : Ω.card ≤ min (n*m) (t*(n+m)) := by
  refine le_min (by simpa [Entry] using card_le_univ Ω) ?_
  by_contra! lt
  refine h (sum_eq_zero fun x _ => sum_eq_zero fun y _ => if_neg ?_)
  rintro rfl
  exact (cross_card x y).not_gt lt

private theorem frame_success (U : Mat n r) (gram : U.transpose * U = 1)
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    {R : ℝ} (hR : 1 ≤ R) (dom : ∀ i, lev U i ≤ R * p i)
    (hr : 0 < r) {δ : ℝ} (hd : 0 < δ) (ht : R * Real.log (2*r/δ) ≤ (t:ℝ)) :
    1 - δ/2 ≤ ∑ x : Fin t → Fin n, if rowSpan U x = ⊤ then ∏ j, p (x j) else 0 := by
  have eq : (∑ x : Fin t → Fin n, if rowSpan U x = ⊤ then ∏ j, p (x j) else 0) +
      (∑ x : Fin t → Fin n, if rowSpan U x = ⊤ then 0 else ∏ j, p (x j)) = 1 := by
    rw [← sum_add_distrib, ← one_pow t, ← sp, Fintype.sum_pow]
    exact sum_congr rfl fun x _ => by split <;> simp
  linarith only [eq,frame_failure U gram hp sp hR dom hr hd ht]

/-- A cross identifies each fixed input with high probability whenever both
sampling laws dominate the respective leverage scores divided by R. -/
theorem cross_success {X : Mat n m} (S : CompactSVD X r)
    {p : Fin n → ℝ} {q : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) (hq : ∀ i, 0 ≤ q i) (sq : ∑ i, q i = 1)
    {R : ℝ} (hR : 1 ≤ R)
    (domU : ∀ i, lev S.U i ≤ R * p i) (domV : ∀ i, lev S.V i ≤ R * q i)
    (hr : 0 < r) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
    (ht : R * Real.log (2*r/δ) ≤ (t:ℝ)) :
    1 - δ ≤ chance (crossLaw p q t) (fun Ω => SameRankUnique r Ω X) := by
  have pu := frame_success S.U S.orthU hp sp hR domU hr hd ht
  have pv := frame_success S.V S.orthV hq sq hR domV hr hd ht
  have lo : 0 ≤ 1 - δ/2 := by linarith
  rw [cross_chance]
  refine le_trans (show 1-δ ≤ (1-δ/2)*(1-δ/2) by nlinarith [sq_nonneg δ]) ?_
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

private theorem cross_budget {δ : ℝ} (hr : 0 < r) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ ≤ 1/10) :
    (min (n*m) (⌈(r:ℝ) * Real.log (2*r/δ)⌉₊ * (n+m)) : ℕ) ≤
      32 * jointRate n m r δ := by
  have rr : (1:ℝ) ≤ r := by exact_mod_cast hr
  have big : 2 ≤ (r:ℝ)/δ := (le_div_iff₀ hd).mpr (by linarith)
  let l := Real.log ((r:ℝ)/δ)
  have log2 : Real.log 2 ≤ l := Real.log_le_log (by norm_num) big
  have lp : 1/2 ≤ l := by linarith only [log2,Real.log_two_gt_d9]
  have eq : Real.log (2*r/δ) = Real.log 2 + l := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
  have count : (⌈(r:ℝ) * Real.log (2*r/δ)⌉₊ : ℝ) ≤ 4 * (r*l) := by
    have lg : 0 ≤ Real.log (2*r/δ) := by rw [eq]; linarith [Real.log_two_gt_d9]
    have h := Nat.ceil_lt_add_one (show 0 ≤ (r:ℝ)*Real.log (2*r/δ) by positivity)
    rw [eq] at h ⊢
    nlinarith only [h,mul_le_mul_of_nonneg_left log2 (by positivity : 0 ≤ (r:ℝ)),
      mul_le_mul rr lp (by norm_num) (by positivity)]
  unfold jointRate
  rw [Nat.cast_min, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 32)]
  refine min_le_min ?_ ?_
  · linarith [show (0:ℝ) ≤ n*m by positivity]
  · have a : (m:ℝ) ≤ n := by exact_mod_cast hmn
    have b : (0:ℝ) ≤ r*l := mul_nonneg (by positivity) (by linarith)
    have c := mul_le_mul count (show (n:ℝ)+m ≤ 2*n by linarith)
      (by positivity) (by positivity)
    change _ ≤ 32 * (↑r * ↑n * l)
    linarith only [c,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) b]

/-- A score-only nonadaptive mask with the rank logarithm. Its size bound
holds on every outcome and it works for all inputs sharing the given scores. -/
theorem joint_upper {δ : ℝ} (hr : 0 < r) (_hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ ≤ 1/10) (z : Scores n m) (hz : Realized r z) :
    ∃ w : Weight n m, IsLaw w ∧ (∀ Ω, w Ω ≠ 0 → (Ω.card : ℝ) ≤ 32 * jointRate n m r δ) ∧
      ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
        1 - δ ≤ chance w (fun Ω => SameRankUnique r Ω X) := by
  let p := fun i => z.1 i / r
  let q := fun i => z.2 i / r
  let t := ⌈(r:ℝ) * Real.log (2*r/δ)⌉₊
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have rr : (1:ℝ) ≤ r := by exact_mod_cast hr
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
  refine ⟨crossLaw p q t,cross_law hp sp hq sq t,?_,?_⟩
  · intro Ω hΩ
    exact (Nat.cast_le.mpr (cross_size hΩ)).trans (cross_budget hr hmn hd hu)
  · intro X S heq
    apply cross_success S hp sp hq sq rr _ _ hr hd (by linarith) (Nat.le_ceil _)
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
