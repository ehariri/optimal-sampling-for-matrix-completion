import MatrixCompletion.FrSparseGeom
import MatrixCompletion.FrEntropy
import MatrixCompletion.FrTreeRare
import MatrixCompletion.FrEntryUp
import MatrixCompletion.FrEntryLow
import MatrixCompletion.FrDrawLow
import MatrixCompletion.FrCoverFirst

/-! # Entry sampling for arbitrary success with imperfect information -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
variable {n m r : ℕ} {α δ : ℝ}

/-- The polynomial lists discharge both success regimes without an oracle. -/
theorem fr_entry_plans (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ < 1) : FrEntryPlans n m r α δ := by
  have lists := (fr_sparse_geom hrm hmn).ordered hr hrm hmn ha
  exact fr_entry_upper hr hrm hmn ha hd hu
    (lists.middle hr hrm hmn ha) (FrUpper.rare_of_lists hr hrm hmn ha lists)

private theorem budget_pair {d : Model} {lo hi : ℝ}
    (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (low : ∀ b : ℝ, BlindFeasible d n m r α δ b → lo ≤ b)
    (h : EnvelopeFeasible d n m r α δ hi) :
    lo ≤ blindBudget d n m r α δ ∧
    blindBudget d n m r α δ ≤ envelopeBudget d n m r α δ ∧
    envelopeBudget d n m r α δ ≤ hi := by
  have map (b) (ok : EnvelopeFeasible d n m r α δ b) :
      BlindFeasible d n m r α δ b := ok.hidden hr hrm hmn ha
  have hb : BddBelow {b | BlindFeasible d n m r α δ b} := ⟨_,low⟩
  exact ⟨le_csInf ⟨_,map _ h⟩ low,
    le_csInf ⟨_,h⟩ (fun b c => csInf_le hb (map b c)),
    csInf_le ⟨_,fun b c => low b (map b c)⟩ h⟩

/-- The three pointwise minimax estimates together with their Borel upper plans. -/
theorem fr_entry_all (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (hd : 0 < δ) (hu : δ < 1) :
    (frIID n m r α δ / 128 ≤ hiddenIIDBudget n m r α δ ∧
      hiddenIIDBudget n m r α δ ≤ envelopeIIDBudget n m r α δ ∧
      envelopeIIDBudget n m r α δ ≤ 2^110 * frIID n m r α δ) ∧
    (frSucc n m r α δ / 2^30 ≤ blindBudget .successive n m r α δ ∧
      blindBudget .successive n m r α δ ≤ envelopeBudget .successive n m r α δ ∧
      envelopeBudget .successive n m r α δ ≤ 2^110 * frSucc n m r α δ) ∧
    (frBern n m r α δ / 2^30 ≤ blindBudget .bernoulli n m r α δ ∧
      blindBudget .bernoulli n m r α δ ≤ envelopeBudget .bernoulli n m r α δ ∧
      envelopeBudget .bernoulli n m r α δ ≤ 2^110 * frBernUp n m r α δ) ∧
    FrEntryPlans n m r α δ := by
  have rp : 0 < r := by omega
  have hm := rp.trans_le hrm
  have hn := hm.trans_le hmn
  have plan := fr_entry_plans hr hrm hmn ha.le hd hu
  obtain ⟨⟨k,iid,_⟩,succ,bern⟩ := plan.feasible hn hm
  refine ⟨⟨(fr_iid_budget_lower hr hrm hmn ha hd hu).1,?_,
      (plan.budgets rp hrm hmn ha.le).1.2⟩,
    budget_pair rp hrm hmn ha.le (fun _ => fr_succ_low hr hrm hmn ha hd hu) succ,
    budget_pair rp hrm hmn ha.le (fun _ => fr_bern_low hr hrm hmn ha hd hu) bern,plan⟩
  have bd : BddBelow {b | HiddenIIDFeasible n m r α δ b} := by
    refine ⟨0,?_⟩
    rintro _ ⟨j,rfl,_⟩
    exact Nat.cast_nonneg _
  exact le_csInf ⟨_,iid⟩ fun _ ok => csInf_le bd (EnvelopeIIDFeasible.hidden ok hn hm)

end
end MatrixCompletion.Nonadaptive
