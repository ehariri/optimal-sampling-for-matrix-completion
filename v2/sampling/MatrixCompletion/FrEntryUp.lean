import MatrixCompletion.FrEntryUpSingle
import MatrixCompletion.NAEnvelope

/-! # Upper bounds for entry sampling under imperfect information

Both the ordered and the distinct-entry plans use Borel rules. The
high-confidence case uses no list hypotheses. In the full-range theorem
the hypotheses isolate the two guarantees on the ordered list.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Real Finset FrUpper
variable {n m r : ℕ} {α δ b : ℝ} {d : Model}

/-- At very small success the inclusion budget can be below the
dimension of a rank chart. -/
def frBernUp (n m r : ℕ) (α δ : ℝ) : ℝ :=
  if -log (1-δ) ≤ (r:ℝ)*n then frSucc n m r α δ
  else W n m r α (1-δ)

/-- The common constants also cover rounding and the characteristic
loss from simulating an iid record with a Bernoulli mask. -/
def FrEntryPlans (n m r : ℕ) (α δ : ℝ) : Prop :=
  (∃ k : ℕ, FrIID n m r k α (1-δ) ∧ (k:ℝ) ≤ 2^110 * frIID n m r α δ) ∧
    FrBor .successive n m r α (1-δ) (2^110 * frSucc n m r α δ) ∧
    FrBor .bernoulli n m r α (1-δ) (2^110 * frBernUp n m r α δ)

private theorem fr_assemble (hn : 0 < n) (hm : 0 < m)
    (iid : ∃ k : ℕ, FrIID n m r k α (1-δ) ∧ (k:ℝ) ≤ 2^110 * frIID n m r α δ)
    (bern : FrBor .bernoulli n m r α (1-δ) (2^110 * frBernUp n m r α δ)) :
    FrEntryPlans n m r α δ := by
  refine ⟨iid,?_,bern⟩
  obtain ⟨k,ok,size⟩ := iid
  apply (ok.successive hn hm).increase
  rw [frSucc,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2^110),min_comm (k:ℝ)]
  exact min_le_min (le_mul_of_one_le_left (by positivity) (by norm_num)) size

private theorem fr_assemble_mid (hn : 0 < n) (hm : 0 < m) (hu : δ < 1)
    (low : -log (1-δ) ≤ (r:ℝ)*n) (h : MidPlan n m r α (-log (1-δ))) :
    FrEntryPlans n m r α δ := by
  obtain ⟨⟨k,ok,sz⟩,bern⟩ := h.plans
  rw [neg_neg,exp_log (sub_pos.mpr hu)] at ok bern
  have bound : 2^60 * P n m r α (-log (1-δ)) ≤ 2^110 * frIID n m r α δ := by
    rw [frIID,if_pos low]
    change _ ≤ 2^110 * P n m r α (-log (1-δ))
    linarith only [sz,Nat.cast_nonneg (α:=ℝ) k]
  refine fr_assemble hn hm ⟨k,ok,sz.trans bound⟩ (bern.cap.increase ?_)
  rw [frBernUp,if_pos low,frSucc,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2^110)]
  exact min_le_min (le_mul_of_one_le_left (by positivity) (by norm_num)) bound

/-- An unconditional upper bound through the entropy-overhead threshold. -/
theorem fr_entry_upper_small (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hd : 0 < δ) (hu : δ < 1) (low : -log (1-δ) ≤ (r:ℝ)*n)
    (small : -log (1-δ) ≤ 16*r*(1+log n)) : FrEntryPlans n m r α δ := by
  exact fr_assemble_mid (by omega) (by omega) hu low
    (FrUpper.small hr hrm hmn ha (neg_pos.mpr (log_neg (sub_pos.mpr hu)
      (sub_lt_self _ hd))) low small)

/-- Independent draws, successive draws, and Bernoulli inclusion at
every positive success level from the two ordered-list guarantees. -/
theorem fr_entry_upper (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hd : 0 < δ) (hu : δ < 1)
    (mid : Middle n m r α) (rare : Rare n m r α) : FrEntryPlans n m r α δ := by
  have hn : 0 < n := by omega
  have hm : 0 < m := by omega
  have hq := sub_pos.mpr hu
  by_cases low : -log (1-δ) ≤ (r:ℝ)*n
  · exact fr_assemble_mid hn hm hu low
      (middle hr hrm hmn ha mid (neg_pos.mpr (log_neg hq (sub_lt_self _ hd))) low)
  have tiny : 1-δ ≤ exp (-((r:ℝ)*n)) :=
    (log_le_iff_le_exp hq).mp (by linarith only [low])
  obtain ⟨k,ok,ko,size⟩ := rare_iid hr hrm hmn ha mid rare hq tiny
  apply fr_assemble hn hm
  · refine ⟨k,ok.mono (by linarith only [hq]),?_⟩
    rw [frIID,if_neg low]
    change _ ≤ 2^110 * K n m r α (1-δ)
    linarith only [size,Nat.cast_nonneg (α:=ℝ) k]
  · rw [frBernUp,if_neg low]
    exact rare_bern hr hrm hmn ha rare hq ok ko size

theorem FrEntryPlans.feasible (h : FrEntryPlans n m r α δ) (hn : 0 < n) (hm : 0 < m) :
    (∃ k : ℕ, EnvelopeIIDFeasible n m r α δ k ∧ (k:ℝ) ≤ 2^110 * frIID n m r α δ) ∧
    EnvelopeFeasible .successive n m r α δ (2^110 * frSucc n m r α δ) ∧
    EnvelopeFeasible .bernoulli n m r α δ (2^110 * frBernUp n m r α δ) := by
  obtain ⟨⟨k,draw,sz⟩,succ,bern⟩ := h
  simpa only [sub_sub_cancel] using And.intro
    (show ∃ j : ℕ, EnvelopeIIDFeasible n m r α (1-(1-δ)) j ∧
      (j:ℝ) ≤ 2^110 * frIID n m r α δ from ⟨k,draw.feasible hn hm,sz⟩)
    (And.intro succ.feasible bern.feasible)

private theorem fr_mask_budget (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (h : EnvelopeFeasible d n m r α δ b) :
    blindBudget d n m r α δ ≤ b ∧ envelopeBudget d n m r α δ ≤ b := by
  have lower : ∀ c, BlindFeasible d n m r α δ c → 0 ≤ c := by
    rintro c ⟨_,w,law,_,hs,_⟩
    exact (sum_nonneg (fun Ω _ => mul_nonneg (law.1 Ω) (Nat.cast_nonneg _))).trans hs
  exact ⟨csInf_le ⟨0,lower⟩ (h.hidden hr hrm hmn ha),
    csInf_le ⟨0,fun c hc => lower c (EnvelopeFeasible.hidden hc hr hrm hmn ha)⟩ h⟩

/-- The plans simultaneously upper-bound the two pointwise minimax costs. -/
theorem FrEntryPlans.budgets (h : FrEntryPlans n m r α δ)
    (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α) :
    (hiddenIIDBudget n m r α δ ≤ 2^110 * frIID n m r α δ ∧
      envelopeIIDBudget n m r α δ ≤ 2^110 * frIID n m r α δ) ∧
    (blindBudget .successive n m r α δ ≤ 2^110 * frSucc n m r α δ ∧
      envelopeBudget .successive n m r α δ ≤ 2^110 * frSucc n m r α δ) ∧
    (blindBudget .bernoulli n m r α δ ≤ 2^110 * frBernUp n m r α δ ∧
      envelopeBudget .bernoulli n m r α δ ≤ 2^110 * frBernUp n m r α δ) := by
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  obtain ⟨⟨k,ok,sz⟩,succ,bern⟩ := h.feasible hn hm
  refine ⟨⟨le_trans ?_ sz,le_trans ?_ sz⟩,fr_mask_budget hr hrm hmn ha succ,
    fr_mask_budget hr hrm hmn ha bern⟩
  · refine csInf_le (s:={c | HiddenIIDFeasible n m r α δ c}) ⟨0,?_⟩ (ok.hidden hn hm)
    rintro _ ⟨j,rfl,_⟩
    exact Nat.cast_nonneg _
  · refine csInf_le (s:={c | EnvelopeIIDFeasible n m r α δ c}) ⟨0,?_⟩ ok
    rintro _ ⟨j,rfl,_⟩
    exact Nat.cast_nonneg _

end
end MatrixCompletion.Nonadaptive
