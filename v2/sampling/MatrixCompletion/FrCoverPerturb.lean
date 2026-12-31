import MatrixCompletion.FrCoverBase
import MatrixCompletion.BorPatchBase

/-! # Perturbing an entire left factor under strict incoherence slack -/

namespace MatrixCompletion.Nonadaptive.FrCover
noncomputable section
open Classical Finset Minimax Leverage Topology Filter

variable {n m r : ℕ} {α : ℝ}

/-- A flat frame, expressed in terms of its row energies. -/
theorem flatFrame (hr : 0 < r) (hrn : r ≤ n) :
    ∃ U : Mat n r, U.transpose * U = 1 ∧ ∀ i, energy U i ≤ (r:ℝ)/n := by
  obtain ⟨F⟩ := localized_frame hr hrn
  exact ⟨F.U,F.gram,F.leverage⟩

private theorem diag_energy (U : Mat n r) (hu : U.transpose * U = 1) (i : Fin n) :
    (U * (U.transpose * U)⁻¹ * U.transpose) i i = energy U i := by
  simp [hu,Matrix.mul_apply,energy,pow_two]

/-- Along an arbitrary affine line through a flat frame, the perturbed
Gram matrix remains invertible and the new left scores remain admissible. -/
theorem perturb (hr : 0 < r) (hrn : r ≤ n) (ha : 1 < α)
    (U : Mat n r) (hu : U.transpose * U = 1) (le : ∀ i, energy U i ≤ (r:ℝ)/n)
    (W : Mat m r) (hw : W.transpose * W = 1) (lev : ∀ i, energy W i ≤ α*r/m)
    (D : Mat n r) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ S : CompactSVD ((U+t • D)*W.transpose) r, Incoherent S α := by
  let A (t : ℝ) := U + t • D
  let V := {t | IsUnit ((A t).transpose * A t)}
  have hA (s : Set ℝ) : BorPatch.Smooth s A := by
    intro i j
    change ContDiffOn ℝ 1 (fun t => U i j + t * D i j) s
    exact contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const)
  have op : IsOpen V := (hA Set.univ).gram.open_units
  have mem : (0:ℝ) ∈ V := by simp [V,A,hu]
  have v := op.mem_nhds mem
  have sm := ((hA V).mul ((hA V).gram.inv fun _ h => h)).mul (hA V).transpose
  let p (t : ℝ) (i : Fin n) :=
    (A t * ((A t).transpose * A t)⁻¹ * (A t).transpose) i i
  have bound : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, p t i < α*r/n := by
    refine eventually_all.mpr fun i => ?_
    have c : ContinuousAt (fun t => p t i) 0 := ((sm i i).contDiffAt v).continuousAt
    refine c.eventually_lt continuousAt_const ?_
    have hn := hr.trans_le hrn
    have a : (r:ℝ)/n < α*r/n :=
      div_lt_div_of_pos_right (lt_mul_of_one_lt_left (by positivity) ha) (by positivity)
    simpa only [p,A,zero_smul,add_zero,diag_energy U hu] using (le i).trans_lt a
  filter_upwards [v,bound] with t ht h
  have ss := chart_svd (A t) W 1 ht (by rw [hw]; exact isUnit_one) isUnit_one
  rw [← Matrix.mul_one (U+t • D)]
  obtain ⟨S,eq⟩ := ss
  refine ⟨S,?_,?_⟩
  · intro i
    change (scores S).1 i ≤ _
    rw [eq]
    exact (h i).le
  · intro i
    change (scores S).2 i ≤ _
    rw [eq]
    exact (diag_energy W hw i).le.trans (lev i)

end
end MatrixCompletion.Nonadaptive.FrCover

