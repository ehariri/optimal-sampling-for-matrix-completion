import MatrixCompletion.NAHiddenBase
import MatrixCompletion.NAConverseBase
import MatrixCompletion.NAIncoherentJoint

/-! # Minimax budget of arbitrary masks without scores

In contrast to a profile-dependent law, an oracle-free law must work against
every permutation, even when the permutation changes the leverage vectors.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax

variable {n m r : ℕ} {μ δ b : ℝ}

/-- A lower bound on the expected size, even for a decoder with access to
an arbitrary finite refinement of the sampled mask. -/
theorem hidden_feasible_lower (d : HiddenModel) (hr : 2 ≤ r) (hrm : r ≤ m)
    (hmn : m ≤ n) (hμ : 1 ≤ μ) (hd : 0 < δ) (hu : δ ≤ 1/10)
    (ok : HiddenFeasible d n m r μ δ b) : hiddenRate n m r μ δ / 2^12 < b := by
  obtain ⟨w,hw,_,costBound,good⟩ := ok
  have rp : 0 < r := by omega
  obtain ⟨F⟩ := incoherent_geometry rp hrm hmn hμ
  let T := hiddenRate n m r μ δ / 2^10
  have pos := hiddenRate_pos rp hrm hmn hμ hd hu
  have tp : 0 < T := by unfold T; positivity
  by_contra! small
  have bound : cost w ≤ T/4 := by
    unfold T
    linarith only [costBound,small]
  exact averaged_obstruction (fun σ => hitsAll (F.family σ).cells) hd tp hw bound
    (fun σ => good.hits (F.family σ))
    (fun Ω h => incoherent_joint_hit_bound hr hrm hmn hμ F Ω hd hu h)

/-- A joint mask chosen with no oracle, for every rank at least two.
The inequalities hold for an expected budget and for exact mask size. -/
theorem hidden_budget_bounds (d : HiddenModel) (hr : 2 ≤ r) (hrm : r ≤ m)
    (hmn : m ≤ n) (hμ : 1 ≤ μ) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    hiddenRate n m r μ δ / 2^12 ≤ hiddenBudget d n m r μ δ ∧
    hiddenBudget d n m r μ δ ≤ 32 * hiddenRate n m r μ δ := by
  have low : ∀ b ∈ {b | HiddenFeasible d n m r μ δ b}, hiddenRate n m r μ δ / 2^12 ≤ b :=
    fun _ h => (hidden_feasible_lower d hr hrm hmn hμ hd hu h).le
  have good := hidden_feasible_upper d (by omega : 0 < r) hrm hmn hμ hd hu
  exact ⟨le_csInf ⟨_,good⟩ low, csInf_le ⟨_,fun _ hb => low _ hb⟩ good⟩

end
end MatrixCompletion.Nonadaptive
