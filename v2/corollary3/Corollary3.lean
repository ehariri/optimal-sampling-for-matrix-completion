import Corollary3.Laws
import Corollary3.Attainment

/-!
# Corollary 3. Uniform sampling among nonadaptive designs

Here n is the larger dimension L and m is the smaller dimension s.
The five models are independent inclusion, successive draws, arbitrary
randomized masks with an expected or fixed budget, and deterministic masks.
Each risk bound is pointwise in the matrix. The same limit decoder works
for both uniform laws at a common observation budget.
-/

namespace Corollary3
noncomputable section
open MatrixCompletion MatrixCompletion.Nonadaptive Fast.LowerBound

/-- Both uniform laws use the same recovery algorithm and have the same cost.
The independent model charges expected entries. The successive model charges
the exact subset size. Both use the same information as the minimax problem. -/
def UniformRecovery (n m r : ℕ) (μ C : ℝ) (hn : 0 < n) (hm : 0 < m)
    [NeZero (max n m)] : Prop :=
  ∃ (k : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1),
    k ≤ n*m ∧ p * ((n : ℝ)*m) = k ∧
    (k : ℝ) ≤ C * min ((n : ℝ)*m) (μ*r*n*Real.log n) ∧
    (∀ X : Mat n m, ∀ S : CompactSVD X r, Incoherent S μ →
        Fast.Rect.Physical (toRecovery S) μ p) ∧
    Witness .bernoulli r μ k (Law.bern (Entry n m) hp hp').w
      (Fast.RectMinimax.decoder r p) ∧
    Witness .successive r μ k (successiveWeight (uniformLaw hn hm) k)
      (Fast.RectMinimax.decoder r p) ∧
    BlindFeasible .bernoulli n m r μ (1/10) k ∧
    BlindFeasible .successive n m r μ (1/10) k

/-- Corollary 3, including both capped rates, both randomized mask budgets,
the deterministic rate, and attainment of the first rate by the physical
nonconvex algorithm. The absolute constant precedes all instance parameters. -/
theorem uniform_design :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (n m r : ℕ) (μ : ℝ) (_ : m ≤ n) (_ : 2 ≤ r) (_ : r ≤ m), 1 ≤ μ →
      letI : NeZero (max n m) := ⟨by omega⟩
      (∀ d : Model,
        corollary3Rate d n m r μ / 2^20 ≤ blindBudget d n m r μ (1/10) ∧
        blindBudget d n m r μ (1/10) ≤ 2^53 * corollary3Rate d n m r μ) ∧
      UniformRecovery n m r μ C (by omega) (by omega) := by
  obtain ⟨C, hC, recover⟩ := Fast.RectMinimax.attainment
  refine ⟨C, hC, ?_⟩
  intro n m r μ hmn hr hrm hμ
  letI : NeZero (max n m) := ⟨by omega⟩
  refine ⟨fun d => corollary3_sampling d hr hrm hmn hμ, ?_⟩
  have hn : 0 < n := by omega
  have hm : 0 < m := by omega
  obtain ⟨k, p, hk, hp, hp', spend, upper, solve⟩ := recover n m r μ hmn hr hrm hμ
  have result (M : Mat n m) (S : CompactSVD M r) (inc : Incoherent S μ) :=
    solve M (toRecovery S) ((same_incoherence S).mpr inc)
  let A : Decoder n m := Fast.RectMinimax.decoder r p
  have bern := bernoulli_witness (r := r) (μ := μ) A hp hp' spend
    (fun M S inc => (result M S inc).2.1)
  have succ := successive_witness (r := r) (μ := μ) A hn hm hk
    (fun M S inc => (result M S inc).2.2)
  exact ⟨k, p, hp, hp', hk, spend, upper, fun M S inc => (result M S inc).1,
    bern, succ, bern.feasible, succ.feasible⟩

end
end Corollary3
