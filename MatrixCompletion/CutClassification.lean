import MatrixCompletion.CutPower
import MatrixCompletion.CutFixed

/-! # Projection counts link positive fixed-size success to rare Bernoulli success

At each fixed dimension and rank the least fixed size with any positive
uniform success equals the power of the optimal Bernoulli success at
small budgets. The comparison holds for every error level, with a
dimension-dependent upper constant.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage
variable {n m r : ℕ} {δ b : ℝ}

/-- The exact mask-model feasibility criterion. Only the permitted sampling
law and the budget depend on the model. All finite tests at a profile use
the same law. No decoder remains in the test. -/
theorem masks_iff_cuts (d : Model) (hu : δ ≤ 1) :
    Feasible d n m r δ b ↔
      ∃ k : ℕ, ∀ z : Scores n m, Realized r z →
        ∃ w : Weight n m, IsLaw w ∧ Allowed d k w ∧ cost w ≤ b ∧
          ∀ G, InProfile r z G → ObservationCut w (1-δ) G := by
  constructor
  · rintro ⟨k,plan⟩
    refine ⟨k,fun z hz => ?_⟩
    obtain ⟨w,hw,allow,hb,ok⟩ := plan z hz
    exact ⟨w,hw,allow,hb,(solves_iff_cuts hw hu).mp ok⟩
  · rintro ⟨k,plan⟩
    refine ⟨k,fun z hz => ?_⟩
    obtain ⟨w,hw,allow,hb,pass⟩ := plan z hz
    exact ⟨w,hw,allow,hb,(solves_iff_cuts hw hu).mpr pass⟩

/-- An intrinsic interpretation of the projection degree. -/
def FirstPositive (n m r d : ℕ) : Prop :=
  IsLeast {k : ℕ | ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ Feasible .fixed n m r δ (k:ℝ)} d

/-- The exponent is characterized without limits. The upper constant
can depend on n, m and r, but not on the success probability. -/
theorem bern_power (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n*m ∧ FirstPositive n m r d ∧
      ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        (1-δ) * d.factorial ≤ budget .bernoulli n m r δ ^ d ∧
        budget .bernoulli n m r δ ^ d ≤ C * (1-δ) := by
  obtain ⟨d,dp,dim,⟨c,hc,bound⟩,small⟩ := projection_degree hr hrm hmn
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  refine ⟨d,dp,dim,⟨(fixed_positive_iff dim).mpr ⟨c,hc,bound⟩,?_⟩,
    (2*n*m:ℝ)^d * 2^(n*m) / c,by positivity,?_⟩
  · intro k hk
    by_contra! lt
    obtain ⟨v,hv,ok⟩ := (fixed_positive_iff (r:=r) (lt.le.trans dim)).mp hk
    exact small k lt v hv ok
  · intro δ hd hu
    exact ⟨bern_power_lower dp dim (small _ (by omega)) (bern_minimum hr hrm hmn hd hu).1,
      bern_power_upper hr hrm hmn hd hu hc bound dp⟩

end
end MatrixCompletion.Nonadaptive
