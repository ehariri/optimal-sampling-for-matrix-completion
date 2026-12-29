import MatrixCompletion.NAApproxMask

import MatrixCompletion.FrEntryUpNuclear
import MatrixCompletion.BorIIDTransfer
import MatrixCompletion.NAEnvelopeIID

/-! # Entry plans for supplied bounds with measurable decisions

Here s is the success probability. All counts are fixed before receiving the
bounds, while the law and the kernels can depend on the bounds.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax MeasureTheory
attribute [local instance] rectMatSpace rectMatSingleton

def FrIID (n m r k : ℕ) (α s : ℝ) : Prop :=
  ∀ (u : Fin n → ℝ) (v : Fin m → ℝ), (∑ i, u i) ≤ α*r → (∑ j, v j) ≤ α*r →
    EnvelopeRealized r u v →
    ∃ p : Law n m, ∃ A : (Fin k → Entry n m) → BorRule n m,
      ∀ X : Mat n m, ∀ S : CompactSVD X r,
        (∀ i, (scores S).1 i ≤ u i) → (∀ j, (scores S).2 j ≤ v j) →
          s ≤ ∑ x, (∏ j, p.prob (x j)) * (A x).success (univ.image x) X

def FrBorSolves {n m : ℕ} (r : ℕ) (s : ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ)
    (w : Weight n m) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (f : β → Sample n m) (p : β → ℝ),
    (∀ t, 0 ≤ p t) ∧ (∑ t, p t) = 1 ∧
    (∀ E : Sample n m → Prop, chance w E = ∑ t, if E (f t) then p t else 0) ∧
    ∃ A : β → BorRule n m, ∀ X : Mat n m, ∀ S : CompactSVD X r,
      (∀ i, (scores S).1 i ≤ u i) → (∀ j, (scores S).2 j ≤ v j) →
        s ≤ ∑ t, p t * (A t).success (f t) X

def FrBor (d : Model) (n m r : ℕ) (α s b : ℝ) : Prop :=
  ∃ k : ℕ, ∀ (u : Fin n → ℝ) (v : Fin m → ℝ),
    (∑ i, u i) ≤ α*r → (∑ j, v j) ≤ α*r → EnvelopeRealized r u v →
    ∃ w : Weight n m, IsLaw w ∧ Allowed d k w ∧ cost w ≤ b ∧ FrBorSolves r s u v w

variable {n m r k : ℕ} {d : Model} {α s t b b' δ : ℝ}

theorem FrIID.mono (h : FrIID n m r k α s) (le : t ≤ s) : FrIID n m r k α t := by
  intro u v su sv real
  obtain ⟨p,A,ok⟩ := h u v su sv real
  exact ⟨p,A,fun X S hu hv => le.trans (ok X S hu hv)⟩

theorem FrIID.feasible (h : FrIID n m r k α s) (hn : 0 < n) (hm : 0 < m) :
    EnvelopeIIDFeasible n m r α (1-s) k := by
  refine ⟨k,rfl,fun u v su sv => ?_⟩
  by_cases real : EnvelopeRealized r u v
  · obtain ⟨p,A,ok⟩ := h u v su sv real
    refine ⟨p,fun x Y => ⟨(A x).kernel Y,inferInstance⟩,?_⟩
    intro X S hu hv
    unfold iidRecordRisk rectRecordRisk
    simp only [mul_sub,mul_one,sum_sub_distrib,iid_total _ _ p.mass]
    exact sub_le_sub_left (ok X S hu hv) 1
  · exact ⟨uniformLaw hn hm,decisionRule (fun x => univ.image x),
      fun X S hu hv => (real ⟨X,S,hu,hv⟩).elim⟩

theorem FrBor.feasible (h : FrBor d n m r α s b) :
    EnvelopeFeasible d n m r α (1-s) b := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,fun u v su sv real => ?_⟩
  obtain ⟨w,law,adm,cost,β,fin,f,p,nn,mass,hw,A,ok⟩ := h u v su sv real
  refine ⟨w,law,adm,cost,β,fin,f,p,nn,mass,hw,fun x Y => ⟨(A x).kernel Y,inferInstance⟩,?_⟩
  intro X S hu hv
  unfold rectRecordRisk
  simp only [mul_sub,mul_one,sum_sub_distrib,mass]
  exact sub_le_sub_left (ok X S hu hv) 1

theorem FrBor.increase (h : FrBor d n m r α s b) (le : b ≤ b') : FrBor d n m r α s b' := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,fun u v su sv real => ?_⟩
  obtain ⟨w,law,adm,cost,ok⟩ := h u v su sv real
  exact ⟨w,law,adm,cost.trans le,ok⟩

theorem FrBor.cap (h : FrBor d n m r α s b) : FrBor d n m r α s (min ((n:ℝ)*m) b) := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,fun u v su sv real => ?_⟩
  obtain ⟨w,law,adm,c,ok⟩ := h u v su sv real
  refine ⟨w,law,adm,le_min ?_ c,ok⟩
  calc
    cost w ≤ ∑ Ω, w Ω * ((n:ℝ)*m) := by
      refine sum_le_sum fun Ω _ => mul_le_mul_of_nonneg_left ?_ (law.1 Ω)
      exact_mod_cast (show Ω.card ≤ n*m by simpa [Entry] using card_le_univ Ω)
    _ = _ := by rw [← sum_mul,law.2,one_mul]

/-- A nuclear-norm plan in the high-confidence regime, including the
coupon-collector cap on the scale of the independent draw count. -/
theorem fr_iid_high (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hd : 0 < δ) (hu : δ ≤ 1/10) (rate : 2^44 * hiddenIIDRate n m r α δ ≤ (k:ℝ)) :
    FrIID n m r k α (1-δ) := by
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  intro u v su sv _
  choose A hA using (fr_bor_nuclear (n:=n) (m:=m))
  have convert (p : Law n m) (X : Mat n m) :
      (∑ x : Fin k → Entry n m, if UniqueRecovery (univ.image x) X then
        ∏ i, p.prob (x i) else 0) ≤
      ∑ x : Fin k → Entry n m, (∏ i, p.prob (x i)) * (A (univ.image x)).success (univ.image x) X := by
    refine sum_le_sum fun x _ => ?_
    split_ifs with yes
    · rw [hA _ _ yes,mul_one]
    · exact mul_nonneg (prod_nonneg fun _ _ => p.nonneg _) (BorRule.nonneg _ _ _)
  rcases le_total (α*r) (m:ℝ) with low | high
  · have cnt : 2^44 * (α * dimRate n m r δ) ≤ (k:ℝ) := by
      simpa only [hiddenIIDRate, min_eq_left low, dimRate, Nat.cast_mul, mul_assoc] using rate
    refine ⟨productPlan hn hm r (fun i => u i/α,fun j => v j/α),
      fun x => A (univ.image x), fun X S hu' hv' => ?_⟩
    exact (approximate_iid_confidence S hn hm hr hmn ha u v hu' hv'
      su sv hd hu cnt).trans (convert _ X)
  · rw [hiddenIIDRate, min_eq_right high, mul_comm (m:ℝ) (n:ℝ), ← Nat.cast_mul] at rate
    exact ⟨uniformLaw hn hm,fun x => A (univ.image x),fun X _ _ _ =>
      (uniform_coupon_confidence X hn hm hd hu rate).trans (convert _ X)⟩

end
end MatrixCompletion.Nonadaptive
