import MatrixCompletion.BorRare
import MatrixCompletion.HigherUpper
import MatrixCompletion.HigherEntry
import MatrixCompletion.HigherLog
import MatrixCompletion.HigherFixed
import MatrixCompletion.HigherDetUpper
import MatrixCompletion.HigherImp
import MatrixCompletion.HigherImpDetOne
import MatrixCompletion.DeltaClassification
import MatrixCompletion.LeadSquare
import MatrixCompletion.BorCodim
import MatrixCompletion.BorCodimOne
import MatrixCompletion.BorAtlas

/-!
# The all-error comparison for higher ranks

The chart and list constructions discharge the feasibility assumptions of
the entrywise comparison. The Borel model additionally admits a sharp
cost bound in the very small success regime.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section

variable {n m r : ℕ} {δ : ℝ}

/-- The sharp Borel Bernoulli scale when success is at most exp(-rn). -/
theorem bor_rare (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 ≤ δ) (hu : δ < 1) (rare : (r:ℝ)*n ≤ -Real.log (1-δ)) :
    budget .bernoulli n m r δ ≤ borBudget n m r δ ∧
    ((r:ℝ)*n / (2*Real.exp 1)) * (1-δ)^((scoreDimension n m r : ℝ)⁻¹) ≤
      borBudget n m r δ ∧
    borBudget n m r δ ≤
      4096 * Real.exp 34 * ((r:ℝ)*n) * (1-δ)^((scoreDimension n m r : ℝ)⁻¹) :=
  bor_rare_from_boundary hr hrm hmn hd hu rare
    (bor_boundary hr hrm hmn (bor_tangent_lists hrm hmn) (scoreDimension_room hrm hmn))

/-- Logarithmic bounds in the same regime for arbitrary pointwise decoders. -/
theorem bern_rare (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 ≤ δ) (hu : δ < 1) (rare : (r:ℝ)*n ≤ -Real.log (1-δ)) :
    ((-Real.log (1-δ))/((r:ℝ)*n))/(8192*Real.exp 34) ≤
      Real.log (1+((r:ℝ)*n)/budget .bernoulli n m r δ) ∧
    Real.log (1+((r:ℝ)*n)/budget .bernoulli n m r δ) ≤
      32*((-Real.log (1-δ))/((r:ℝ)*n)) := by
  obtain ⟨cmp,_,up⟩ := bor_rare hr hrm hmn hd hu rare
  exact higher_log hr hrm hmn hd hu rare (cmp.trans up)

/-- All six exact-score models at ranks at least two, including both
Bernoulli regimes and the transition in deterministic sampling at rank three. -/
theorem higher_classification (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ < 1) :
    let T := higherEntryRate n r δ
    let N := (n:ℝ)*m
    let P := higherFixedRate n m r δ
    let J := jointRate n m r δ
    let K := budget .bernoulli n m r δ
    let R := (r:ℝ)*n
    let L := -Real.log (1-δ)
    (T/2^40 ≤ iidMinimax n m r δ ∧ iidMinimax n m r δ ≤ 2^60*T) ∧
    (min N T/2^40 ≤ budget .successive n m r δ ∧ budget .successive n m r δ ≤ 2^60*min N T) ∧
    (L ≤ R → min N T / 2^40 ≤ K ∧ K ≤ 2^60*min N T) ∧
    (R ≤ L → (L/R)/(8192*Real.exp 34) ≤ Real.log (1+R/K) ∧ Real.log (1+R/K) ≤ 32*(L/R)) ∧
    (((1-δ) * J) / 2^50 ≤ budget .joint n m r δ ∧ budget .joint n m r δ ≤ 2^55*((1-δ)*J)) ∧
    (P/96 ≤ budget .fixed n m r δ ∧ budget .fixed n m r δ ≤ 8*P) ∧
    (r=2 → detTwoRate n m δ / 64 ≤ budget .deterministic n m r δ ∧
      budget .deterministic n m r δ ≤ 2^14 * detTwoRate n m δ) ∧
    (3 ≤ r → (↑(n*m):ℝ)/16 ≤ budget .deterministic n m r δ ∧ budget .deterministic n m r δ ≤ ↑(n*m)) := by
  obtain ⟨iid,succ,bern⟩ := higher_entry_all hr hrm hmn hd hu
  obtain ⟨ui,us,ub⟩ := higher_entry_upper hr hrm hmn (bor_tangent_lists hrm hmn)
    (scoreDimension_room hrm hmn) hd hu
  refine ⟨⟨iid,ui⟩,⟨succ,us⟩,fun small => ⟨bern small,ub⟩,bern_rare hr hrm hmn hd.le hu,
    joint_all_delta hr hrm hmn hd hu,higher_fixed_all hr hrm hmn hd hu,?_,
    fun hr3 => higher_det_all hr3 hrm hmn hd.le hu⟩
  rintro rfl
  exact det_two_all hrm hmn hd.le hu

end
end MatrixCompletion.Nonadaptive
