import MatrixCompletion.GridSmallRadius

/-! # Adding an isolated nonzero entry raises the rank by one -/

namespace MatrixCompletion.Nonadaptive.PlanarGrid
noncomputable section
open Finset Classical Leverage

variable {n m r t : ℕ}

private def prepend (x : ℝ) (u : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) x u

private def bump (X : Mat n m) : Mat (n+1) (m+1) :=
  Fin.cons (α := fun _ => Fin (m+1) → ℝ) (prepend 1 0) (fun i => prepend 0 (X i))

private theorem gram (U : Mat n r) (h : U.transpose * U = 1) :
    (bump U).transpose * bump U = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [bump,prepend,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
  next j => simp [Ne.symm j.succ_ne_zero]
  next i j =>
    simpa [Matrix.mul_apply,Matrix.one_apply] using congrFun (congrFun h i) j

private theorem lift_profile {X : Mat n m} (S : CompactSVD X r) :
    ∃ T : CompactSVD (bump X) (r+1),
      scores T = (prepend 1 (scores S).1,prepend 1 (scores S).2) := by
  have pos (i : Fin (r+1)) : 0 < prepend 1 S.σ i := by
    cases i using Fin.cases <;> simp [prepend,S.positive]
  have recn : bump X = bump S.U * Matrix.diagonal (prepend 1 S.σ) * (bump S.V).transpose := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [bump,prepend,Fin.sum_univ_succ]
    next i j =>
      have h := congrFun (congrFun S.reconstruct i) j
      rw [Matrix.mul_apply] at h
      simpa only [Matrix.mul_diagonal,Matrix.transpose_apply] using h
  let T : CompactSVD (bump X) (r+1) :=
    ⟨bump S.U,bump S.V,_,gram _ S.orthU,gram _ S.orthV,pos,recn⟩
  refine ⟨T,?_⟩
  apply Prod.ext <;> funext i <;> cases i using Fin.cases <;>
    simp [scores,T,bump,prepend,Fin.sum_univ_succ]

theorem lift_grid (grid : Grid n m r t) : Grid (n+1) (m+1) (r+1) t := by
  intro B bp
  obtain ⟨z,F,hF,many,reads⟩ := grid B bp
  refine ⟨(prepend 1 z.1,prepend 1 z.2),F.image bump,?_,?_,?_⟩
  · intro Y hY
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hY
    obtain ⟨S,rfl⟩ := hF X hX
    exact lift_profile S
  · have inj : Function.Injective (bump (n := n) (m := m)) := by
      intro X Y eq
      ext i j
      simpa [bump,prepend] using congrFun (congrFun eq i.succ) j.succ
    rwa [card_image_of_injective _ inj]
  · rintro ⟨i,j⟩
    have const (z : ℝ) : (F.image (fun _ => z)).card ≤ 2*B := by
      have sub : F.image (fun _ => z) ⊆ {z} := by simp [Finset.subset_iff]
      exact (card_le_card sub).trans (by simp; omega)
    rw [image_image]
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact const _
    · exact const _
    · exact const _
    · exact reads (_, _)

end
end MatrixCompletion.Nonadaptive.PlanarGrid
