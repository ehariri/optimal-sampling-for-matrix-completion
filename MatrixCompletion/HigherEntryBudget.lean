import MatrixCompletion.HigherEntryScalar

/-! # Combining the dimension floor and the flat sign obstruction -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
variable {n m r k : ℕ} {δ b : ℝ}

/-- A common dimension lower bound on the positive projection degrees. -/
def EntryFloor (n m r : ℕ) : Prop :=
  ∀ d : ℕ, ∀ c : ℝ, 0 < c → ProjectionBound n m r d c → n*r ≤ 8*d

theorem entry_fixed_floor (floor : EntryFloor n m r) (hrm : r ≤ m) (hu : δ < 1)
    (ok : Feasible .fixed n m r δ (k:ℝ)) : (r:ℝ)*n ≤ 8*k := by
  have le : n*r ≤ 8*k := by
    by_cases hk : k ≤ n*m
    · exact floor k _ (sub_pos.mpr hu) (projection_of_fixed hk ok)
    · have := Nat.mul_le_mul_left n hrm
      omega
  rw [mul_comm (r:ℝ)]
  exact_mod_cast le

theorem entry_iid_floor (floor : EntryFloor n m r) (hrm : r ≤ m) (hu : δ < 1)
    (ok : (k:ℝ) ∈ iidBudgets n m r δ) : (r:ℝ)*n ≤ 8*k := by
  have le : n*r ≤ 8*k := by
    by_cases hk : k ≤ n*m
    · exact floor k _ (sub_pos.mpr hu) (higher_iid_projection hk hu.le ok)
    · have := Nat.mul_le_mul_left n hrm
      omega
  rw [mul_comm (r:ℝ)]
  exact_mod_cast le

theorem entry_bern_floor (floor : EntryFloor n m r)
    (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (hu : δ < 1)
    (cap : -Real.log (1-δ) ≤ (r:ℝ)*n) (ok : Feasible .bernoulli n m r δ b) :
    (r:ℝ)*n ≤ 2^21*b := by
  obtain ⟨d,dp,dim,⟨c,hc,bd⟩,small⟩ := projection_degree hr hrm hmn
  have fl : (r:ℝ)*n ≤ 8*d := by rw [mul_comm (r:ℝ)]; exact_mod_cast floor d c hc bd
  obtain ⟨G⟩ := geometry hr hrm hmn
  have hz := flat_realized (hr.trans_le (hrm.trans hmn)) (hr.trans_le hrm) (G.family 1)
  obtain ⟨p,hp,_,cost,_⟩ := (bern_iff_cuts hu.le).mp ok _ hz ∅ (by simp [InProfile])
  exact higher_factorial dp ((sum_nonneg (fun e _ => hp e)).trans cost) hu cap fl
    (bern_power_lower dp dim (small _ (by omega)) ok)

private theorem entry_loss_le (hd : 0 < δ) (hu : δ < 1) :
    Real.exp (-(11*(-Real.log (1-δ)))) ≤ 1-δ := by
  rw [← Real.log_le_log_iff (Real.exp_pos _) (sub_pos.mpr hu),Real.log_exp]
  linarith only [higher_loss_pos hd hu]

theorem entry_iid_of_floor (floor : EntryFloor n m r)
    (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (hd : 0 < δ) (hu : δ < 1)
    (ok : (k:ℝ) ∈ iidBudgets n m r δ) : higherSignRate n r δ ≤ 2^30*k := by
  have rp : 0 < r := by omega
  have np := rp.trans_le (hrm.trans hmn)
  have fl := entry_iid_floor floor hrm hu ok
  refine higher_sign_estimate np rp hd hu (Nat.cast_nonneg k)
    (by linarith only [fl,Nat.cast_nonneg (α:=ℝ) k]) (by positivity) ?_
    ((entry_loss_le hd hu).trans (higher_iid_signs hr hrm hmn ok))
  exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) k]) (by positivity)

theorem entry_bern_of_floor (floor : EntryFloor n m r)
    (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (hd : 0 < δ) (hu : δ < 1)
    (cap : -Real.log (1-δ) ≤ (r:ℝ)*n) (ok : Feasible .bernoulli n m r δ b) :
    min ((n:ℝ)*m) (higherSignRate n r δ) ≤ 2^30*b := by
  have rp : 0 < r := by omega
  have np := rp.trans_le (hrm.trans hmn)
  have fl := entry_bern_floor floor rp hrm hmn hu cap ok
  have nn : 0 ≤ b := by linarith only [fl,show 0 ≤ (r:ℝ)*n by positivity]
  by_cases small : 2^20*b ≤ (n:ℝ)*m
  case neg => exact (min_le_left _ _).trans (by linarith only [small,nn])
  refine (min_le_right _ _).trans (higher_sign_estimate np rp hd hu nn fl (by positivity)
    ?_ ((entry_loss_le hd hu).trans (higher_bern_signs hr hrm hmn ok small)))
  exact div_le_div_of_nonneg_right (by linarith only [nn]) (by positivity)

theorem entry_successive_of_floor (floor : EntryFloor n m r)
    (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (hd : 0 < δ) (hu : δ < 1)
    (ok : Feasible .successive n m r δ b) :
    min ((n:ℝ)*m) (higherSignRate n r δ) ≤ 2^30*b := by
  have rp : 0 < r := by omega
  have np := rp.trans_le (hrm.trans hmn)
  obtain ⟨k,kb,hk,bern⟩ := higher_successive_transfer rp hrm hmn ok
  have nn := (Nat.cast_nonneg k).trans kb
  have fl := entry_fixed_floor floor hrm hu hk
  by_cases high : δ ≤ 1/10
  · have first := mask_lower .successive rp hrm hmn hd high ok
    simp only [rate,if_neg (show r ≠ 1 by omega)] at first
    exact (higher_sign_dim rp hrm hmn hd high).trans (by linarith only [nn,first])
  by_cases highL : (r:ℝ)*n ≤ -Real.log (1-δ)
  · have le : (n:ℝ) ≤ -Real.log (1-δ) :=
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast rp : (1:ℝ) ≤ r)).trans highL
    have lg := Real.log_nonpos (div_nonneg (Nat.cast_nonneg _) (higher_loss_pos hd hu).le)
      ((div_le_one (higher_loss_pos hd hu)).mpr le)
    refine (min_le_right _ _).trans ?_
    rw [higherSignRate,max_eq_left lg,add_zero,mul_one]
    linarith only [fl,kb,nn]
  by_cases small : 2^20*(128*(k:ℝ)) ≤ (n:ℝ)*m
  case neg => exact (min_le_left _ _).trans (by linarith only [small,kb,nn])
  have kp : 0 < k := by
    by_contra! zero
    have : (k:ℝ) ≤ 0 := by exact_mod_cast zero
    linarith only [fl,this,show 0 < (r:ℝ)*n by positivity]
  have tail := higher_absorb (le_of_not_ge high) hu (b:=(k:ℝ)) (by exact_mod_cast kp)
    ((le_of_not_ge highL).trans fl)
  refine (min_le_right _ _).trans (higher_sign_estimate np rp hd hu nn
    (by linarith only [fl,kb,nn]) (by positivity) ?_
    (tail.trans (higher_bern_signs hr hrm hmn bern small)))
  exact div_le_div_of_nonneg_right (by linarith only [kb]) (by positivity)

/-- All three real infimum bounds, expressed in terms of the long dimension. -/
theorem entry_budgets_of_floor (floor : EntryFloor n m r)
    (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (hd : 0 < δ) (hu : δ < 1) :
    higherSignRate n r δ / 2^30 ≤ iidMinimax n m r δ ∧
    min ((n:ℝ)*m) (higherSignRate n r δ) / 2^30 ≤ budget .successive n m r δ ∧
    (-Real.log (1-δ) ≤ (r:ℝ)*n →
      min ((n:ℝ)*m) (higherSignRate n r δ) / 2^30 ≤ budget .bernoulli n m r δ) := by
  have rp : 0 < r := by omega
  have mp := rp.trans_le hrm
  have np := mp.trans_le hmn
  have target : (iidBudgets n m r δ).Nonempty := by
    let e := min δ (1/10)
    let k := ⌈2^44*dimRate n m r e⌉₊
    refine ⟨k,k,rfl,productPlan np mp r,nuclearDecoder n m k,fun X S => ?_⟩
    exact (iid_upper np mp rp hmn (lt_min hd (by norm_num)) (min_le_right _ _)
      (Nat.le_ceil _) S).trans (min_le_left _ _)
  refine ⟨le_csInf target ?_,le_csInf ⟨_,full_feasible .successive np mp r hd.le⟩ ?_,?_⟩
  · rintro _ ⟨k,rfl,ok⟩
    exact (div_le_iff₀' (by norm_num : (0:ℝ)<2^30)).mpr
      (entry_iid_of_floor floor hr hrm hmn hd hu ⟨k,rfl,ok⟩)
  · intro b ok
    exact (div_le_iff₀' (by norm_num : (0:ℝ)<2^30)).mpr
      (entry_successive_of_floor floor hr hrm hmn hd hu ok)
  · intro cap
    exact (div_le_iff₀' (by norm_num : (0:ℝ)<2^30)).mpr
      (entry_bern_of_floor floor hr hrm hmn hd hu cap (bern_minimum rp hrm hmn hd.le hu.le).1)

end
end MatrixCompletion.Nonadaptive
