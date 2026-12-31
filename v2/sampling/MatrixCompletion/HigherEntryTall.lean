import MatrixCompletion.HigherEntryMean
import MatrixCompletion.HigherEntryTallScalar

/-! # The full entrywise lower rate in the tall regime

The grid is selected before the experiment. Its code leaves a common
score vector across all choices of the column permutation, so the same
sampling law is used throughout the averaging argument.
-/
namespace MatrixCompletion.Nonadaptive.Tall
noncomputable section
open Finset Classical Leverage

variable {n m r d k : ℕ} {b δ : ℝ}

theorem iid_grid (hr : 2 ≤ r) (hrm : r ≤ m) (tall : 2*r ≤ n)
    (dp : 0 < d) (dr : d ≤ r) (ok : (k:ℝ) ∈ iidBudgets n m r δ) :
    1-δ ≤ 2^(loss d (n-r))*Real.exp (-((↑(d*(n-r)):ℝ) *
      Real.exp (-(4*(k:ℝ)/((r:ℝ)*n))))/2) := by
  have wp : 0 < m/r := Nat.div_pos hrm (by omega)
  let L := layout (n:=n) (h:=n-r) (by omega) dr (Nat.mul_div_le m r)
  obtain ⟨z,_,cmp⟩ := test L wp
  obtain ⟨j,eq,P,A,good⟩ := ok
  have jk : k = j := Nat.cast_injective eq
  subst j
  obtain ⟨v,hv,sol,avg⟩ := iid_record_solves P A good z
  obtain ⟨σ,miss⟩ := iid_misses L rfl hr wp (by omega) dp (by omega) (by omega) (P z) k
  refine (cmp v δ hv sol σ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [avg]
  exact (iid_survival (P z) k _ (disj L σ)).trans
    (Real.exp_le_exp.mpr (by linarith only [miss]))

theorem bern_grid (hr : 2 ≤ r) (hrm : r ≤ m) (tall : 2*r ≤ n)
    (dp : 0 < d) (dr : d ≤ r) (small : 16*b ≤ (n:ℝ)*m)
    (ok : Feasible .bernoulli n m r δ b) :
    1-δ ≤ 2^(loss d (n-r))*Real.exp (-((↑(d*(n-r)):ℝ) *
      Real.exp (-(8*b/((r:ℝ)*n))))/2) := by
  have wp : 0 < m/r := Nat.div_pos hrm (by omega)
  let L := layout (n:=n) (h:=n-r) (by omega) dr (Nat.mul_div_le m r)
  obtain ⟨z,hz,cmp⟩ := test L wp
  obtain ⟨_,plan⟩ := ok
  obtain ⟨v,hv,hi,hb,sol⟩ := plan z hz
  have m2 : m ≤ 2*(r*(m/r)) := by
    have := Nat.div_add_mod m r
    have := Nat.mod_lt m (by omega : 0 < r)
    have := Nat.le_mul_of_pos_right r wp
    omega
  have cap : 4*b ≤ (↑(n-r):ℝ)*↑(r*(m/r)) := by
    have cmp : (n:ℝ)*m ≤ 2*↑(n-r)*(2*↑(r*(m/r))) := by
      exact_mod_cast Nat.mul_le_mul (show n ≤ 2*(n-r) by omega) m2
    linarith only [cmp,small]
  obtain ⟨σ,miss⟩ := perm_misses L hv hb dp (by omega) wp hr (by omega) rfl (by omega) cap
  refine (cmp v δ hv sol σ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (independent_survival hv hi _ (disj L σ)).trans
    (Real.exp_le_exp.mpr (by linarith only [miss]))

private theorem first_mono {x y : ℝ} (le : x ≤ y) :
    Real.exp (-(n:ℝ)/8*Real.exp (-(x/((r:ℝ)*n)))) ≤
      Real.exp (-(n:ℝ)/8*Real.exp (-(y/((r:ℝ)*n)))) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right le (by positivity))))
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)))

private theorem second_mono {x y : ℝ} (le : x ≤ y) :
    2^(loss d (n-r))*Real.exp (-((↑(d*(n-r)):ℝ)*Real.exp (-(x/((r:ℝ)*n))))/2) ≤
      2^(loss d (n-r))*Real.exp (-((↑(d*(n-r)):ℝ)*Real.exp (-(y/((r:ℝ)*n))))/2) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right le (by positivity))))
      (Nat.cast_nonneg _))) (by norm_num))

open private entry_loss_le from MatrixCompletion.HigherEntryBudget in
theorem iid_budget (floor : EntryFloor n m r)
    (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (tall : 2*r ≤ n)
    (hd : 0 < δ) (hu : δ < 1) (cap : -Real.log (1-δ) ≤ (r:ℝ)*n)
    (ok : (k:ℝ) ∈ iidBudgets n m r δ) :
    higherEntryRate n r δ ≤ 2^40*k := by
  have nn : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have fl := entry_iid_floor floor hrm hu ok
  refine tall_scalar hr tall hd hu cap nn (by linarith only [fl,nn]) ?_ ?_
  · exact (entry_loss_le hd hu).trans ((higher_iid_signs hr hrm hmn ok).trans
      (first_mono (by linarith only [nn])))
  · intro d dp dr
    exact (entry_loss_le hd hu).trans ((iid_grid hr hrm tall dp dr ok).trans
      (second_mono (by linarith only [nn])))

private theorem bern_aux {b' δ' : ℝ}
    (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (tall : 2*r ≤ n)
    (hd : 0 < δ) (hu : δ < 1) (cap : -Real.log (1-δ) ≤ (r:ℝ)*n)
    (nn : 0 ≤ b) (fl : (r:ℝ)*n ≤ 2^21*b) (bb : b' ≤ 128*b)
    (tail : Real.exp (-(11*(-Real.log (1-δ)))) ≤ 1-δ')
    (ok : Feasible .bernoulli n m r δ' b') :
    min ((n:ℝ)*m) (higherEntryRate n r δ) ≤ 2^40*b := by
  by_cases small : 2^20*b' ≤ (n:ℝ)*m
  case neg => exact (min_le_left _ _).trans (by linarith only [small,bb,nn])
  refine (min_le_right _ _).trans (tall_scalar hr tall hd hu cap nn fl ?_ ?_)
  · exact tail.trans ((higher_bern_signs hr hrm hmn ok small).trans
      (first_mono (by linarith only [bb])))
  · intro d dp dr
    have low : 16*b' ≤ (n:ℝ)*m := by
      linarith only [small,show 0 ≤ (n:ℝ)*m by positivity]
    exact tail.trans ((bern_grid hr hrm tall dp dr low ok).trans
      (second_mono (by linarith only [nn,bb])))

open private entry_loss_le from MatrixCompletion.HigherEntryBudget in
theorem bern_budget (floor : EntryFloor n m r)
    (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (tall : 2*r ≤ n)
    (hd : 0 < δ) (hu : δ < 1) (cap : -Real.log (1-δ) ≤ (r:ℝ)*n)
    (ok : Feasible .bernoulli n m r δ b) :
    min ((n:ℝ)*m) (higherEntryRate n r δ) ≤ 2^40*b := by
  have fl := entry_bern_floor floor (by omega) hrm hmn hu cap ok
  have nn : 0 ≤ b := by linarith only [fl,show 0 ≤ (r:ℝ)*n by positivity]
  exact bern_aux hr hrm hmn tall hd hu cap nn fl (by linarith only [nn])
    (entry_loss_le hd hu) ok

theorem successive_budget (floor : EntryFloor n m r)
    (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (tall : 2*r ≤ n)
    (hd : 1/10 ≤ δ) (hu : δ < 1) (cap : -Real.log (1-δ) ≤ (r:ℝ)*n)
    (ok : Feasible .successive n m r δ b) :
    min ((n:ℝ)*m) (higherEntryRate n r δ) ≤ 2^40*b := by
  have rp : 0 < r := by omega
  have np : 0 < n := by omega
  obtain ⟨k,kb,hk,bern⟩ := higher_successive_transfer rp hrm hmn ok
  have nn := (Nat.cast_nonneg k).trans kb
  have fl := entry_fixed_floor floor hrm hu hk
  have kp : 0 < k := by
    by_contra! zero
    have : (k:ℝ) ≤ 0 := by exact_mod_cast zero
    linarith only [fl,this,show 0 < (r:ℝ)*n by positivity]
  have tail := higher_absorb hd hu (b:=(k:ℝ)) (by exact_mod_cast kp) (cap.trans fl)
  exact bern_aux hr hrm hmn tall (by linarith only [hd]) hu cap nn
    (by linarith only [fl,kb,nn]) (by linarith only [kb]) tail bern

theorem budgets (floor : EntryFloor n m r)
    (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (tall : 2*r ≤ n)
    (hd : 1/10 ≤ δ) (hu : δ < 1) (cap : -Real.log (1-δ) ≤ (r:ℝ)*n) :
    higherEntryRate n r δ / 2^40 ≤ iidMinimax n m r δ ∧
    min ((n:ℝ)*m) (higherEntryRate n r δ) / 2^40 ≤ budget .successive n m r δ ∧
    min ((n:ℝ)*m) (higherEntryRate n r δ) / 2^40 ≤ budget .bernoulli n m r δ := by
  have rp : 0 < r := by omega
  have mp := rp.trans_le hrm
  have np := mp.trans_le hmn
  have dp : 0 < δ := by linarith only [hd]
  have target : (iidBudgets n m r δ).Nonempty := by
    let k := ⌈2^44*dimRate n m r (1/10)⌉₊
    refine ⟨k,k,rfl,productPlan np mp r,nuclearDecoder n m k,fun X S => ?_⟩
    exact (iid_upper np mp rp hmn (by norm_num : (0:ℝ) < 1/10) le_rfl
      (Nat.le_ceil _) S).trans hd
  refine ⟨le_csInf target ?_,le_csInf ⟨_,full_feasible .successive np mp r dp.le⟩ ?_,?_⟩
  · rintro _ ⟨k,rfl,ok⟩
    exact (div_le_iff₀' (by norm_num : (0:ℝ)<2^40)).mpr
      (iid_budget floor hr hrm hmn tall dp hu cap ⟨k,rfl,ok⟩)
  · intro b ok
    exact (div_le_iff₀' (by norm_num : (0:ℝ)<2^40)).mpr
      (successive_budget floor hr hrm hmn tall hd hu cap ok)
  · exact (div_le_iff₀' (by norm_num : (0:ℝ)<2^40)).mpr
      (bern_budget floor hr hrm hmn tall dp hu cap (bern_minimum rp hrm hmn dp.le hu.le).1)

end
end MatrixCompletion.Nonadaptive.Tall
