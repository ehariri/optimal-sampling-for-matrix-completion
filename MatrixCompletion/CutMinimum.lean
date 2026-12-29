import MatrixCompletion.CutCompact

/-! # Attainment of the Bernoulli budget

For each finite test, minimize the expected number of observations over
the compact set of inclusion vectors that pass all its subtests. Every
feasible budget bounds that minimum, so the infimum also passes the test.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage
open private VectorBox tests tests_closed from MatrixCompletion.CutCompact

/-- A common optimal Bernoulli budget exists, including at error zero and one. -/
theorem bern_minimum {n m r : ℕ} {δ : ℝ} (hr : 0 < r) (hrm : r ≤ m)
    (hmn : m ≤ n) (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    IsLeast {b | Feasible .bernoulli n m r δ b} (budget .bernoulli n m r δ) := by
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  have full := full_feasible .bernoulli hn hm r hd
  have bounded : BddBelow {b | Feasible .bernoulli n m r δ b} := by
    obtain ⟨G⟩ := geometry hr hrm hmn
    have hz := flat_realized hn hm (G.family (Equiv.refl _))
    refine ⟨0,fun b hb => ?_⟩
    obtain ⟨p,hp,_,cost,_⟩ := (bern_iff_cuts hu).mp hb _ hz ∅ (by simp [InProfile])
    exact (sum_nonneg fun e _ => hp e).trans cost
  refine ⟨(bern_iff_cuts hu).mpr ?_,fun _ h => csInf_le bounded h⟩
  intro z hz F good
  let C := tests (↑(n*m) : ℝ) (1-δ) F
  let total (p : VectorBox n m) := ∑ e, (p e : ℝ)
  have cont : Continuous total := continuous_finset_sum _ fun e => by fun_prop
  have witness (b : ℝ) (h : Feasible .bernoulli n m r δ b) :
      ∃ p ∈ C, total p ≤ b := by
    obtain ⟨p,hp,up,cost,pass⟩ := (bern_iff_cuts hu).mp h z hz F good
    refine ⟨fun e => ⟨p e,hp e,up e⟩,⟨?_,pass⟩,cost⟩
    have le : ∑ e, p e ≤ ∑ _ : Entry n m, (1:ℝ) := sum_le_sum fun e _ => up e
    simpa [Entry] using le
  obtain ⟨p,hp,_⟩ := witness _ full
  obtain ⟨u,huC,small⟩ := (tests_closed _ _ F).isCompact.exists_isMinOn
    (show C.Nonempty from ⟨p,hp⟩) cont.continuousOn
  refine ⟨fun e => (u e : ℝ),fun e => (u e).property.1,fun e => (u e).property.2,
    le_csInf ⟨_,full⟩ ?_,huC.2⟩
  intro b hb
  obtain ⟨v,hv,hbnd⟩ := witness b hb
  exact (isMinOn_iff.mp small v hv).trans hbnd

end
end MatrixCompletion.Nonadaptive
