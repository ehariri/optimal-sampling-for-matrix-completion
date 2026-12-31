import Fast.Lower.RectFrame
import Fast.Lower.RectStack
import Fast.Lower.RectFamily

/-!
Adapted from the local proof project `optimal-sampling-for-matrix-completion-four`,
module `MatrixCompletion.RectLower`. This copy uses the present project's
definitions of masks, compact singular decompositions and incoherence.
-/

/-! # Rectangular hard families for every positive rank

The hard family depends on the dimensions, rank and incoherence parameter,
but is independent of the sampling record and of the estimator.
-/

namespace MatrixCompletion.Minimax
noncomputable section

variable {n m r : ℕ} {μ : ℝ}


/-- An explicit Boolean family of independent signs inside the finite
input space. The effect of each sign is localized to one hidden set. -/
structure SignedFamily (n m r : ℕ) (μ : ℝ) extends HiddenFamily n m r μ where
  signs : (Fin k → Bool) → states
  toggle : ∀ i ω, signs (fun j => if j = i then !(ω j) else ω j) = flip i (signs ω)
  exact_count : k = max n m / r * ((r+1)/2)

def SignedFamily.transpose (F : SignedFamily n m r μ) : SignedFamily m n r μ where
  toHiddenFamily := F.toHiddenFamily.transpose
  signs := F.signs
  toggle := F.toggle
  exact_count := by rw [max_comm]; exact F.exact_count

private def signed_product (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (hμ : 1 ≤ μ)
    (U : SignedStack n r) (V : LocalizedFrame m r (μ*r/m) (2*m/min (μ*r) (m:ℝ)))
    (e : Fin (n/r * ((r+1)/2)) ≃ (Fin (n/r) × Fin ((r+1)/2))) :
    SignedFamily n m r μ where
  toHiddenFamily := combinedFamily hr hrm hmn hμ U.toStackedFrame V e
  signs := fun ω => U.signs (fun a l => ω (e.symm (a,l)))
  toggle := by
    intro i ω
    have eq (a : Fin (n/r)) (l : Fin ((r+1)/2)) :
        e.symm (a,l) = i ↔ a = (e i).1 ∧ l = (e i).2 :=
      e.symm_apply_eq.trans Prod.mk_inj
    simp only [eq]
    exact U.toggle _ _ _
  exact_count := by rw [max_eq_left hmn]; rfl

private theorem tall_family (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (hμ : 1 ≤ μ) :
    Nonempty (SignedFamily n m r μ) := by
  have frames (d : ℕ) (lo : r ≤ d) (hi : d < 2*r) :
      Nonempty (LocalizedFrame d r ((r:ℝ)/d) 2) := by
    obtain ⟨F⟩ := localized_frame hr lo
    have two : ⌈(d:ℝ)/r⌉₊ ≤ 2 := by
      apply Nat.ceil_le.mpr
      apply (div_le_iff₀ (by positivity : (0:ℝ) < r)).mpr
      exact_mod_cast hi.le
    exact ⟨⟨F.U,F.gram,F.leverage,F.blocks,F.disj,
      fun i => (F.size i).trans (by exact_mod_cast two),F.supp⟩⟩
  obtain ⟨U⟩ := signed_stacked_frame hr (hrm.trans hmn) frames
  obtain ⟨V⟩ := short_frame hr hrm hμ
  exact ⟨signed_product hr hrm hmn hμ U V (Fintype.equivFinOfCardEq (by simp)).symm⟩

/-- At least max(n,m)/4 disjoint hiding sets for either orientation, with all
nonzero singular values equal to one on every input in the family. -/
theorem signed_rectangular_family (hr : 0 < r) (hrn : r ≤ n) (hrm : r ≤ m) (hμ : 1 ≤ μ) :
    Nonempty (SignedFamily n m r μ) := by
  rcases le_total m n with h|h
  · exact tall_family hr hrm h hμ
  obtain ⟨F⟩ := tall_family hr hrn h hμ
  exact ⟨F.transpose⟩

/-- Uniform interface for both sampling models. No relation between μr
and the shorter dimension is required. -/
theorem rectangular_family (hr : 0 < r) (hrn : r ≤ n) (hrm : r ≤ m) (hμ : 1 ≤ μ) :
    Nonempty (HiddenFamily n m r μ) := by
  obtain ⟨F⟩ := signed_rectangular_family hr hrn hrm hμ
  exact ⟨F.toHiddenFamily⟩

end
end MatrixCompletion.Minimax
