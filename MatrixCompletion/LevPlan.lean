import MatrixCompletion.LevModel
import MatrixCompletion.LevIID
import MatrixCompletion.LevSplit

/-! # The product sampler and the unweighted decoder -/

namespace MatrixCompletion.Leverage
noncomputable section
open Finset Minimax Classical
variable {n m r k : ℕ} {X : Mat n m}

/-- Multiplicity as a function of the disclosed vector alone. -/
def counts (r : ℕ) (u : Fin n → ℝ) (i : Fin n) : ℕ :=
  max 1 ⌈(n:ℝ)*u i/r⌉₊

def marginal (r : ℕ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  (counts r u i : ℝ) / total (counts r u)

private theorem sum_marginal (hn : 0 < n) (r : ℕ) (u : Fin n → ℝ) :
    ∑ i, marginal r u i = 1 := by
  have h : n ≤ total (counts r u) := by
    simpa [total] using sum_le_sum (s := univ) fun i _ =>
      (show 1 ≤ counts r u i from le_max_left _ _)
  have pos : (total (counts r u) : ℝ) ≠ 0 := by exact_mod_cast (hn.trans_le h).ne'
  unfold marginal
  rw [← sum_div, ← Nat.cast_sum]
  exact div_self pos

/-- Independent row and column draws, normalized after rounding. -/
def productPlan (hn : 0 < n) (hm : 0 < m) (r : ℕ) : Plan n m := fun u =>
  ⟨fun e => marginal r u.1 e.1 * marginal r u.2 e.2,
    fun _ => by unfold marginal; positivity, by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum, sum_marginal hm, mul_one, sum_marginal hn]⟩

theorem productPlan_prob (hn : 0 < n) (hm : 0 < m) (S : CompactSVD X r)
    (e : Entry n m) :
    (productPlan hn hm r (scores S)).prob e =
      ((copies S.U e.1:ℝ) / total (copies S.U)) *
      ((copies S.V e.2:ℝ) / total (copies S.V)) := rfl

/-- This single rule ignores the scores and the order of the observations. -/
def nuclearDecoder (n m k : ℕ) : Decoder n m k :=
  fun _ => decisionRule (fun x => univ.image x)

/-- The risk of the same decoder under any plan is bounded by the probability
that unique nuclear-norm recovery fails. -/
theorem error_le (P : Plan n m) (S : CompactSVD X r) :
    error P (nuclearDecoder n m k) S ≤
      1 - ∑ x : Fin k → Entry n m, if UniqueRecovery (univ.image x) X then
        ∏ t, (P (scores S)).prob (x t) else 0 :=
  decision_records univ (fun x => univ.image x) _
    (fun x _ => prod_nonneg fun t _ => (P (scores S)).nonneg (x t))
    (iid_total k _ (P (scores S)).mass) X

end
end MatrixCompletion.Leverage
