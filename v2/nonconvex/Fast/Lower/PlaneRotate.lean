import Fast.Isometry.Basis

/-!
Adapted from the local proof project `optimal-sampling-for-matrix-completion-four`,
module `MatrixCompletion.PlaneRotate`. This copy uses the present project's
definitions of masks, compact singular decompositions and incoherence.
-/

/-! # Prescribing one row energy by a real plane rotation -/

namespace MatrixCompletion.Minimax
noncomputable section
open Finset

/-- Squared Euclidean norm of a row. -/
def energy {n r : ℕ} (U : Mat n r) (i : Fin n) : ℝ := ∑ j, (U i j)^2

/-- Rotate rows i and j to give i the prescribed energy. All other rows,
the column Gram matrix and common zero coordinates are preserved. -/
theorem rotate_energy {n r : ℕ} (U : Mat n r) (i j : Fin n) (hne : i ≠ j)
    (a : ℝ) (lo : energy U i ≤ a) (hi : a ≤ energy U j) :
    ∃ V : Mat n r, V.transpose * V = U.transpose * U ∧
      energy V i = a ∧ energy V j = energy U i + energy U j - a ∧
      (∀ k, k ≠ i → k ≠ j → ∀ l, V k l = U k l) ∧
      (∀ l, U i l = 0 → U j l = 0 → V i l = 0 ∧ V j l = 0) := by
  let f (t : ℝ) := ∑ l, (Real.sqrt (1 - t^2) * U i l + t * U j l)^2
  have cont : Continuous f := by unfold f; fun_prop
  have ends : a ∈ Set.Icc (f 0) (f 1) := by
    simpa [f,energy] using And.intro lo hi
  obtain ⟨t,ht,hf⟩ := intermediate_value_Icc (zero_le_one' ℝ) cont.continuousOn ends
  let c := Real.sqrt (1 - t^2)
  have hc : c^2 = 1 - t^2 := Real.sq_sqrt (by nlinarith [ht.1,ht.2])
  let V : Mat n r := fun k l =>
    if k = i then c * U i l + t * U j l
    else if k = j then c * U j l - t * U i l
    else U k l
  have same (k) (hki : k ≠ i) (hkj : k ≠ j) (l) : V k l = U k l := by
    simp [V,hki,hkj]
  have pair (l m) : V i l * V i m + V j l * V j m =
      U i l * U i m + U j l * U j m := by
    simp only [V, if_true, hne.symm, if_false]
    linear_combination (U i l * U i m + U j l * U j m) * hc
  have first : energy V i = a := by simpa [energy,V,c,f] using hf
  refine ⟨V, ?_, first, ?_, same, ?_⟩
  · ext l m
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    rw [← sub_eq_zero, ← sum_sub_distrib]
    let d (k) := V k l * V k m - U k l * U k m
    have hs : ∑ k ∈ ({i,j} : Finset (Fin n)), d k = ∑ k, d k := by
      apply sum_subset (subset_univ _)
      intro k _ hk
      simp only [mem_insert,mem_singleton,not_or] at hk
      simp [d, same k hk.1 hk.2]
    rw [← hs, sum_pair hne]
    unfold d
    linarith only [pair l m]
  · have h : energy V i + energy V j = energy U i + energy U j := by
      unfold energy
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun l _ => by simpa only [sq] using pair l l
    linarith only [first,h]
  · intro l h₁ h₂
    simp [V,hne.symm,h₁,h₂]

end
end MatrixCompletion.Minimax

