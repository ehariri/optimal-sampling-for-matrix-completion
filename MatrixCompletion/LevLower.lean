import MatrixCompletion.LevModel
import MatrixCompletion.LevPermute
import MatrixCompletion.LevMean
import MatrixCompletion.LevMiss
import MatrixCompletion.RectLower

/-! # A converse for every score-dependent iid design

The flat score vector fixes the entry distribution before we choose the
shift of the family. In particular the decoder sees exactly the same scores
on both sides of each indistinguishable pair.
-/
namespace MatrixCompletion.Leverage
noncomputable section
open Finset Minimax Classical

variable {n m r k : ℕ}

/-- A fixed hard instance for any sampling law based on the scores alone.
All nonzero singular values are one. The decoder may use the scores,
the whole ordered sample and private randomness. -/
theorem leverage_lower (hr : 0 < r) (hrn : r ≤ n) (hrm : r ≤ m)
    (small : (k:ℝ) ≤ scale n m r / 1024)
    (P : Plan n m) (A : Decoder n m k) :
    ∃ X : Mat n m, ∃ S : CompactSVD X r, scores S = flat n m r ∧
      (∀ j, S.σ j = 1) ∧ (1:ℝ)/6 ≤ error P A S := by
  let p := P (flat n m r)
  obtain ⟨F⟩ := rectangular_family hr hrn hrm (le_refl (1:ℝ))
  obtain ⟨G, avg⟩ := permute_family hr hrn hrm F p.prob p.mass
  have mean := expected_misses hr hrn hrm G.many (fun i => ∑ e ∈ G.cells i, p.prob e)
    (fun _ => sum_nonneg fun e _ => p.nonneg e)
    (fun _ => (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ =>
      p.nonneg e).trans p.mass.le) avg small
  have hit := hit_bound p.prob p.nonneg p.mass G.cells G.disj mean
  obtain ⟨b,bad⟩ := rect_records G.toPairedInputs (univ : Finset (Fin k → Entry n m))
    (fun x => univ.image x) (fun x => ∏ t, p.prob (x t))
    (fun x _ => prod_nonneg fun t _ => p.nonneg (x t)) (iid_total k p.prob p.mass)
    _ rfl (A (flat n m r))
  obtain ⟨S,hi,unit⟩ := G.admissible b
  have eq := scores_flat S (hr.trans_le hrn) (hr.trans_le hrm) hi
  refine ⟨_,S,eq,unit,?_⟩
  rw [error, eq]
  exact le_trans (by linarith only [hit]) bad

end
end MatrixCompletion.Leverage
