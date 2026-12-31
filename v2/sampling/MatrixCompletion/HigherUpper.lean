import MatrixCompletion.HigherUpperScalar
import MatrixCompletion.HigherSuccessiveUpper
import MatrixCompletion.BorIIDTransfer
import MatrixCompletion.HigherEntropyIID

/-!
# Upper bounds for all three entry experiments

Only the iid experiment pays for repeated positions. Independent inclusion
can simulate an ordered record at a small loss in success. The successive
experiment contains the positions of the ordered record as a subset.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax

variable {n m r D k : ℕ} {δ b b' : ℝ}

private theorem bor_increase (h : BorFeasible n m r δ b) (le : b ≤ b') :
    BorFeasible n m r δ b' := by
  intro z hz
  obtain ⟨w,law,ind,cost,ok⟩ := h z hz
  exact ⟨w,law,ind,cost.trans le,ok⟩

private theorem rank_mul (hn : 16 ≤ n) : 16*(r:ℝ) ≤ (r:ℝ)*n := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)

/-- At the boundary a mean proportional to nr suffices with Borel rules. -/
theorem bor_boundary (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (lists : BorTangentLists n m r D 14) (dim : (D:ℝ) ≤ 2*(r*(n:ℝ))) :
    BorFeasible n m r (1 - Real.exp (-(r*(n:ℝ)))) (4096 * (r*(n:ℝ))) := by
  let R := r*(n:ℝ)
  have rh : 0 < r := by omega
  have hn := rh.trans_le (hrm.trans hmn)
  have rp : 0 < R := by unfold R; positivity
  by_cases n16 : 16 ≤ n
  · let k := 100*(r*n)
    have ek : (k:ℝ) = 100*R := by simp [k,R]
    have ea : ((k+k:ℕ):ℝ) = 200*R := by rw [Nat.cast_add,ek]; ring
    have two : 2 ≤ R := by
      have rn : (1:ℝ) ≤ r := by exact_mod_cast rh
      have ge : 16*(r:ℝ) ≤ R := rank_mul n16
      linarith only [rn,ge]
    have need : 2*R*(8 + Real.log (R/R)) ≤ k := by
      rw [div_self rp.ne',Real.log_one,ek]
      linarith only [rp]
    have ok := borel_iid_large lists rh hrm hmn dim (rank_mul n16) le_rfl need
    have cap : R ≤ ((k+k:ℕ):ℝ) := by rw [ea]; linarith only [rp]
    have pk : 0 < k+k := by unfold k; positivity
    apply bor_increase (bor_iid_transfer pk (HigherUpper.tail two cap) ok)
    rw [ea]
    change 16*(200*R) ≤ 4096*R
    linarith only [rp]
  · have prob : 0 ≤ 1 - Real.exp (-R) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr rp.le))
    apply bor_increase (bor_full n m r prob)
    have mr : (m:ℝ) ≤ 4096*r := by
      have rn : (1:ℝ) ≤ r := by exact_mod_cast rh
      have mn : (m:ℝ) ≤ 16 := by exact_mod_cast (show m ≤ 16 by omega)
      linarith only [rn,mn]
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left mr (Nat.cast_nonneg n)]

/-- The uncapped plans, prior to using the full mask as a fallback. -/
theorem higher_entry_plans (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (lists : BorTangentLists n m r D 14) (dim : (D:ℝ) ≤ 2*(r*(n:ℝ)))
    (hd : 0 < δ) (hu : δ < 1) :
    (∃ k : ℕ, (k:ℝ) ∈ iidBudgets n m r δ ∧ (k:ℝ) ≤ 2^60 * higherEntryRate n r δ) ∧
    Feasible .bernoulli n m r δ (2^60 * higherEntryRate n r δ) := by
  have rh : 0 < r := by omega
  have hm := rh.trans_le hrm
  have hn := hm.trans_le hmn
  by_cases low : -Real.log (1-δ) ≤ 16*(r:ℝ) ∨ n < 16
  · exact HigherUpper.small rh hrm hmn hd hu low
  push_neg at low
  let a := min (-Real.log (1-δ)) ((r:ℝ)*n)
  have ha : 16*(r:ℝ) ≤ a := le_min low.1.le (rank_mul low.2)
  have two : 2 ≤ a := by linarith only [ha,show (2:ℝ) ≤ r by exact_mod_cast hr]
  obtain ⟨k,need,cap,size⟩ := HigherUpper.batches rh hn hd hu (a := a) rfl
  have ok := borel_iid_large lists rh hrm hmn dim ha (min_le_right _ _) need
  have success : 1-δ ≤ Real.exp (-a/2) - Real.exp (-9*((k+k:ℕ):ℝ)) := by
    refine le_trans ?_ (HigherUpper.tail two cap)
    rw [← Real.log_le_log_iff (sub_pos.mpr hu) (Real.exp_pos _),Real.log_exp]
    exact le_neg.mpr (min_le_left _ _)
  have pos : 0 < k+k := by
    have h : (0:ℝ) < (↑(k+k) : ℝ) := by linarith only [two,cap]
    exact_mod_cast h
  constructor
  · have iid := bor_iid_budget hn hm ok
    obtain ⟨j,eq,π,A,good⟩ := iid
    refine ⟨k+k,⟨j,eq,π,A,fun X S => (good X S).trans ?_⟩,?_⟩
    · linarith only [success,Real.exp_pos (-9*((k+k:ℕ):ℝ))]
    · linarith only [size,Nat.cast_nonneg (α := ℝ) (k+k)]
  · have incl := bor_increase (bor_iid_transfer pos success ok) size
    rw [sub_sub_cancel] at incl
    exact incl.feasible

private theorem succ_le (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ok : (k:ℝ) ∈ iidBudgets n m r δ) :
    budget .successive n m r δ ≤ ↑(min k (n*m)) := by
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  refine csInf_le (s := {b | Feasible .successive n m r δ b}) ?_
    (higher_iid_successive hn hm ok)
  obtain ⟨G⟩ := geometry hr hrm hmn
  have hz := flat_realized hn hm (G.family 1)
  refine ⟨0,fun x hx => ?_⟩
  obtain ⟨_,h⟩ := hx
  obtain ⟨w,hw,_,cost,_⟩ := h _ hz
  exact (sum_nonneg (fun i _ => mul_nonneg (hw.1 i) (Nat.cast_nonneg _))).trans cost

/-- Uniform upper bounds for every positive success probability, with a
full-mask cap in the two models that charge only distinct entries. -/
theorem higher_entry_upper (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (lists : BorTangentLists n m r D 14) (dim : (D:ℝ) ≤ 2*(r*(n:ℝ)))
    (hd : 0 < δ) (hu : δ < 1) :
    iidMinimax n m r δ ≤ 2^60 * higherEntryRate n r δ ∧
    budget .successive n m r δ ≤ 2^60 * min ((n:ℝ)*m) (higherEntryRate n r δ) ∧
    budget .bernoulli n m r δ ≤ 2^60 * min ((n:ℝ)*m) (higherEntryRate n r δ) := by
  obtain ⟨⟨k,ok,size⟩,incl⟩ := higher_entry_plans hr hrm hmn lists dim hd hu
  have rp : 0 < r := by omega
  have mp := rp.trans_le hrm
  have np := mp.trans_le hmn
  have card : (↑(n*m):ℝ) ≤ 2^60 * ((n:ℝ)*m) := by
    rw [Nat.cast_mul]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2^60)]
  refine ⟨(csInf_le ?_ ok).trans size,?_,?_⟩
  · refine ⟨0,?_⟩
    rintro _ ⟨i,rfl,_⟩
    exact Nat.cast_nonneg _
  · refine (succ_le rp hrm hmn ok).trans ?_
    rw [Nat.cast_min, min_comm]
    exact min_le_min card size
  · have best := (bern_minimum rp hrm hmn hd.le hu.le).2
    exact le_min ((best (full_feasible .bernoulli np mp r hd.le)).trans card) (best incl)

end
end MatrixCompletion.Nonadaptive
