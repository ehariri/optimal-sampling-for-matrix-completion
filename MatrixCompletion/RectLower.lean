import MatrixCompletion.RectFrame
import MatrixCompletion.RectStack
import MatrixCompletion.RectFamily

/-! # Rectangular hard families for every positive rank

The hard family depends on the dimensions, rank and incoherence parameter,
but is independent of the sampling record and of the estimator.
-/

namespace MatrixCompletion.Minimax
noncomputable section

variable {n m r : ℕ} {μ : ℝ}

private theorem tall_family (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (hμ : 1 ≤ μ) :
    Nonempty (HiddenFamily n m r μ) := by
  have frames (d : ℕ) (lo : r ≤ d) (hi : d < 2*r) :
      Nonempty (LocalizedFrame d r ((r:ℝ)/d) 2) := by
    obtain ⟨F⟩ := localized_frame hr lo
    have two : ⌈(d:ℝ)/r⌉₊ ≤ 2 := by
      apply Nat.ceil_le.mpr
      apply (div_le_iff₀ (by positivity : (0:ℝ) < r)).mpr
      exact_mod_cast hi.le
    exact ⟨⟨F.U,F.gram,F.leverage,F.blocks,F.disj,
      fun i => (F.size i).trans (by exact_mod_cast two),F.supp⟩⟩
  obtain ⟨U⟩ := stacked_frame hr (hrm.trans hmn) frames
  obtain ⟨V⟩ := short_frame hr hrm hμ
  exact combine_frames hr hrm hmn hμ U V

/-- At least max(n,m)/4 disjoint hiding sets for either orientation, with all
nonzero singular values equal to one on every input in the family. -/
theorem rectangular_family (hr : 0 < r) (hrn : r ≤ n) (hrm : r ≤ m) (hμ : 1 ≤ μ) :
    Nonempty (HiddenFamily n m r μ) := by
  rcases le_total m n with h|h
  · exact tall_family hr hrm h hμ
  obtain ⟨F⟩ := tall_family hr hrn h hμ
  exact ⟨F.transpose⟩

end
end MatrixCompletion.Minimax
