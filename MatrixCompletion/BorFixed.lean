import MatrixCompletion.BorAtlas
import MatrixCompletion.BorPower

/-! # Positive fixed-size Borel success and the Bernoulli power -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r d : ℕ} {δ b : ℝ}

theorem scoreDimension_size (hrm : r ≤ m) (hmn : m ≤ n) :
    scoreDimension n m r ≤ n*m :=
  (scoreDimension_le hrm hmn).trans ((bor_cross_size hrm hmn).trans (min_le_left _ _))

/-- A usable finite record is the sequence of draws. Padding keeps the
entire record and uses a measurable restriction on the resulting data. -/
theorem bor_fixed_dim (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ BorFixed n m r (scoreDimension n m r) q := by
  let D := scoreDimension n m r
  let R := r*(n:ℝ)
  have hn := hr.trans_le (hrm.trans hmn)
  have rp : 0 < R := by unfold R; positivity
  let s := (D.factorial:ℝ)/(2*R)^D
  have sp : 0 < s := by unfold s; positivity
  refine ⟨min 1 (s * (1 / Real.exp (14*R))),lt_min one_pos (by positivity),min_le_left _ _,
    BorShort.fixed ?_ (scoreDimension_size hrm hmn)⟩
  intro z hz
  obtain ⟨π,N,hN,cap,L,meas,hit⟩ := bor_lists hr hrm hmn z hz
  choose A cover using fun Ω => bor_list_rule hN (L Ω) (meas Ω)
  let f (x : Fin D → Entry n m) := univ.image x
  let p (x : Fin D → Entry n m) := ∏ i, π.prob (x i)
  have pp (x) : 0 ≤ p x := prod_nonneg fun _ _ => π.nonneg _
  refine ⟨Fin D → Entry n m,inferInstance,f,p,pp,iid_total D _ π.mass,fun x => A (f x),?_⟩
  intro X S hs
  refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_right (hit X S hs)
    (by positivity : 0 ≤ 1/Real.exp (14*R))).trans ?_)
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  have size : (f x).card ≤ D := card_image_le.trans (by simp)
  dsimp only
  rw [if_pos size]
  split
  · next h =>
    exact mul_le_mul_of_nonneg_left
      ((one_div_le_one_div_of_le (by exact_mod_cast hN : 0 < (N:ℝ)) cap).trans
        (cover _ _ _ h)) (pp x)
  · rw [zero_mul]
    exact mul_nonneg (pp x) ((A _).nonneg _ _)

/-- The first Borel count is explicit for every rank, including rank one. -/
theorem bor_first (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) :
    BorFirst n m r (scoreDimension n m r) :=
  ⟨bor_fixed_dim hr hrm hmn, fun _ ⟨_,pos,_,ok⟩ => bor_fixed_lower hr hrm hmn pos ok⟩

theorem bor_power (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) :
    let D := scoreDimension n m r
    BorFirst n m r D ∧ ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      (1-δ)*D.factorial ≤ borBudget n m r δ ^ D ∧
      borBudget n m r δ ^ D ≤ C*(1-δ) := by
  obtain ⟨q,hq,_,plan⟩ := bor_fixed_dim hr hrm hmn
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  exact ⟨bor_first hr hrm hmn,_,by positivity,fun _ hd hu =>
    ⟨bor_factorial_lower hr hrm hmn hd hu,
      bor_power_upper hr hrm hmn hd hu hq plan (scoreDimension_pos n m hr)⟩⟩

/-- Pointwise degree bounds, in the model without Borel restrictions. -/
theorem pointwise_degree (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (h : FirstPositive n m r d) :
    r*r ≤ d ∧ d ≤ scoreDimension n m r ∧ (2 ≤ r → n*r ≤ 8*d) := by
  have dm := (bor_cross_bound hrm hmn h).trans (min_le_left _ _)
  obtain ⟨δ,_,hu,ok⟩ := h.1
  have proj := projection_of_fixed dm ok
  have hn := hr.trans_le (hrm.trans hmn)
  exact ⟨projection_floor_square hrm hmn (sub_pos.mpr hu) proj,
    bor_list_degree (by positivity) (scoreDimension_size hrm hmn)
      (bor_lists hr hrm hmn) h,
    fun h₂ => projection_floor_eight h₂ hrm hmn (sub_pos.mpr hu) proj⟩

theorem pointwise_two (hm : 2 ≤ m) (hmn : m ≤ n)
    (h : FirstPositive n m 2 d) :
    max 4 (n/2 + max 2 (m/2) - 1) ≤ d ∧ d ≤ 4 + (n-3) + (m-3) := by
  obtain ⟨lo,up,_⟩ := pointwise_degree (by decide) hm hmn h
  obtain ⟨δ,_,hu,ok⟩ := h.1
  have room := (bor_cross_bound hm hmn h).trans (min_le_left _ _)
  have l := projection_floor_two hm hmn (sub_pos.mpr hu) (projection_of_fixed room ok)
  unfold scoreDimension at up
  omega

end
end MatrixCompletion.Nonadaptive
