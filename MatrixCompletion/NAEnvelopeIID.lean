import MatrixCompletion.NAApproxConfidence
import MatrixCompletion.NAHiddenUpper
import MatrixCompletion.NAHiddenIID
import MatrixCompletion.NAClass

/-! # Independent draws with missing or approximate leverage information

A single law is used for all draws in an experiment. The decoder receives
the entire ordered record, including repetitions. The law and decoder may
both use the supplied upper bounds in the envelope experiment.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax

variable {n m r k : ℕ} {α δ b : ℝ}

/-- The scale saturates at the coupon-collection rate. -/
def hiddenIIDRate (n m r : ℕ) (α δ : ℝ) : ℝ :=
  min (α*r) (m:ℝ) * n * Real.log (((n:ℝ)+m)/δ)

/-- Expected loss with a common entry law and a randomized decoder. -/
def iidRecordRisk (p : Law n m) (A : RectDecoder (Fin k → Entry n m) n m)
    (X : Mat n m) : ℝ :=
  rectRecordRisk univ (fun x => univ.image x) (fun x => ∏ t, p.prob (x t)) A X

/-- One pair of sampling and estimation rules for the entire incoherence class. -/
def HiddenIIDFeasible (n m r : ℕ) (α δ b : ℝ) : Prop :=
  ∃ k : ℕ, b = k ∧ ∃ (p : Law n m) (A : RectDecoder (Fin k → Entry n m) n m),
    ∀ X : Mat n m, ∀ S : CompactSVD X r, Incoherent S α → iidRecordRisk p A X ≤ δ

/-- The same draw count must work for all supplied vectors. For each pair of
vectors the sampler and decoder must work on every compatible target. -/
def EnvelopeIIDFeasible (n m r : ℕ) (α δ b : ℝ) : Prop :=
  ∃ k : ℕ, b = k ∧ ∀ (u : Fin n → ℝ) (v : Fin m → ℝ),
    (∑ i, u i) ≤ α*r → (∑ j, v j) ≤ α*r →
    ∃ (p : Law n m) (A : RectDecoder (Fin k → Entry n m) n m),
      ∀ X : Mat n m, ∀ S : CompactSVD X r,
        (∀ i, (scores S).1 i ≤ u i) → (∀ j, (scores S).2 j ≤ v j) →
          iidRecordRisk p A X ≤ δ

def hiddenIIDBudget (n m r : ℕ) (α δ : ℝ) : ℝ :=
  sInf {b | HiddenIIDFeasible n m r α δ b}

def envelopeIIDBudget (n m r : ℕ) (α δ : ℝ) : ℝ :=
  sInf {b | EnvelopeIIDFeasible n m r α δ b}

/-- Constant envelopes disclose no information beyond the incoherence bound. -/
theorem EnvelopeIIDFeasible.hidden (h : EnvelopeIIDFeasible n m r α δ b)
    (hn : 0 < n) (hm : 0 < m) : HiddenIIDFeasible n m r α δ b := by
  obtain ⟨t,rfl,ok⟩ := h
  have flat_sum (d : ℕ) (hd : 0 < d) : (∑ _i : Fin d, α*r/d) ≤ α*r := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
  obtain ⟨p,A,hA⟩ := ok (fun _ => α*r/n) (fun _ => α*r/m) (flat_sum n hn) (flat_sum m hm)
  exact ⟨t,rfl,p,A,fun X S inc => hA X S inc.1 inc.2⟩

private theorem risk_of_recovery (p : Law n m) (X : Mat n m)
    (ok : 1 - δ ≤ ∑ x : Fin k → Entry n m, if UniqueRecovery (univ.image x) X then
      ∏ t, p.prob (x t) else 0) :
    iidRecordRisk p (decisionRule (fun x : Fin k → Entry n m => univ.image x)) X ≤ δ :=
  (decision_records univ (fun x => univ.image x) (fun x => ∏ t, p.prob (x t))
    (fun x _ => prod_nonneg fun t _ => p.nonneg (x t))
    (iid_total k p.prob p.mass) X).trans (sub_le_comm.mp ok)

/-- With no score information, uniform draws and the unweighted nuclear program suffice. -/
theorem hidden_iid_feasible_upper (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ ≤ 1/10)
    (rate : 2^44 * hiddenIIDRate n m r α δ ≤ (k:ℝ)) :
    HiddenIIDFeasible n m r α δ k := by
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  refine ⟨k,rfl,uniformLaw hn hm,decisionRule (fun x => univ.image x),fun X S inc => ?_⟩
  exact risk_of_recovery _ X (uniform_iid_confidence S hn hm hr hrm hmn ha inc hd hu rate)

/-- Use the rounded upper-score product law below saturation. At saturation
uniform draws cover every entry with the required confidence. -/
theorem envelope_iid_feasible_upper (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ ≤ 1/10)
    (rate : 2^44 * hiddenIIDRate n m r α δ ≤ (k:ℝ)) :
    EnvelopeIIDFeasible n m r α δ k := by
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  refine ⟨k,rfl,fun u v su sv => ?_⟩
  rcases le_total (α*r) (m:ℝ) with low | high
  · have cnt : 2^44 * (α * dimRate n m r δ) ≤ (k:ℝ) := by
      simpa only [hiddenIIDRate, min_eq_left low, dimRate, Nat.cast_mul, mul_assoc] using rate
    refine ⟨productPlan hn hm r (fun i => u i/α,fun j => v j/α),
      decisionRule (fun x => univ.image x),fun X S hU hV => ?_⟩
    exact risk_of_recovery _ X (approximate_iid_confidence S hn hm hr hmn ha u v hU hV
      su sv hd hu cnt)
  · rw [hiddenIIDRate, min_eq_right high, mul_comm (m:ℝ) (n:ℝ), ← Nat.cast_mul] at rate
    refine ⟨uniformLaw hn hm,decisionRule (fun x => univ.image x),fun X _ _ _ => ?_⟩
    exact risk_of_recovery _ X (uniform_coupon_confidence X hn hm hd hu rate)

private theorem rate_one (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    1 ≤ hiddenIIDRate n m r α δ := by
  have lower : (r:ℝ) ≤ min (α*r) (m:ℝ) :=
    le_min (le_mul_of_one_le_left (Nat.cast_nonneg _) ha) (by exact_mod_cast hrm)
  have log_nn : 0 ≤ Real.log (((n:ℝ)+m)/δ) :=
    Real.log_nonneg ((le_div_iff₀ hd).mpr (by
      have : (2:ℝ) ≤ (n:ℝ)+m := by exact_mod_cast (by omega : 2 ≤ n+m)
      linarith))
  refine (dimRate_one hr hrm hmn hd hu).trans ?_
  rw [dimRate, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg _)) log_nn

/-- The obstruction applies to every common draw law and randomized decoder. -/
theorem hidden_iid_feasible_lower (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (hn : 1 < n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ ≤ 1/10)
    (ok : HiddenIIDFeasible n m r α δ b) : hiddenIIDRate n m r α δ / 2^11 < b := by
  obtain ⟨t,rfl,p,A,hA⟩ := ok
  by_contra! small
  obtain ⟨X,S,inc,_,bad⟩ := hidden_iid_lower hr hrm hmn hn ha hd hu small p A
  exact (not_lt.mpr (hA X S inc)) bad

private theorem bounds_of_iid (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (hn : 1 < n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ ≤ 1/10)
    (F : ℝ → Prop) (cmp : ∀ b, F b → HiddenIIDFeasible n m r α δ b)
    (upper : ∀ t : ℕ, 2^44 * hiddenIIDRate n m r α δ ≤ (t:ℝ) → F t) :
    hiddenIIDRate n m r α δ / 2^11 ≤ sInf {b | F b} ∧
    sInf {b | F b} ≤ (2^44+2) * hiddenIIDRate n m r α δ := by
  let R := hiddenIIDRate n m r α δ
  have low : ∀ b ∈ {b | F b}, R / 2^11 ≤ b :=
    fun b h => (hidden_iid_feasible_lower hr hrm hmn hn ha hd hu (cmp b h)).le
  let t := ⌈2^44 * R⌉₊
  have good : (t:ℝ) ∈ {b | F b} := upper t (Nat.le_ceil _)
  have one : 1 ≤ R := rate_one hr hrm hmn ha hd hu
  have nonneg : 0 ≤ 2^44 * R := by linarith only [one]
  have ub : (t:ℝ) ≤ (2^44 + 2) * R :=
    (Nat.ceil_lt_add_one nonneg).le.trans (by linarith only [one])
  exact ⟨le_csInf ⟨_,good⟩ low,(csInf_le ⟨_,fun b hb => low b hb⟩ good).trans ub⟩

/-- Minimax draw count with no score information beyond the incoherence parameter. -/
theorem hidden_iid_budget_bounds (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (hn : 1 < n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    hiddenIIDRate n m r α δ / 2^11 ≤ hiddenIIDBudget n m r α δ ∧
    hiddenIIDBudget n m r α δ ≤ (2^44+2) * hiddenIIDRate n m r α δ :=
  bounds_of_iid hr hrm hmn hn ha hd hu (HiddenIIDFeasible n m r α δ)
    (fun _ h => h) (fun _ rate => hidden_iid_feasible_upper hr hrm hmn ha hd hu rate)

/-- Minimax draw count with arbitrary upper bounds on row and column scores. -/
theorem envelope_iid_budget_bounds (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (hn : 1 < n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    hiddenIIDRate n m r α δ / 2^11 ≤ envelopeIIDBudget n m r α δ ∧
    envelopeIIDBudget n m r α δ ≤ (2^44+2) * hiddenIIDRate n m r α δ :=
  bounds_of_iid hr hrm hmn hn ha hd hu (EnvelopeIIDFeasible n m r α δ)
    (fun _ h => h.hidden (hr.trans_le (hrm.trans hmn)) (hr.trans_le hrm))
    (fun _ rate => envelope_iid_feasible_upper hr hrm hmn ha hd hu rate)

end
end MatrixCompletion.Nonadaptive
