import MatrixCompletion.GridBase

/-! # Spectral shifts and coordinate inclusions for matrix grids -/
namespace MatrixCompletion.Nonadaptive.Grid
noncomputable section
open Finset Classical Leverage Matrix

variable {n m r : ℕ}

private theorem diagonalize (H : Mat r r) (sym : H.IsHermitian) :
    ∃ (Q : Mat r r) (v : Fin r → ℝ), Q.transpose * Q = 1 ∧ Q * Q.transpose = 1 ∧
      H = Q * Matrix.diagonal v * Q.transpose := by
  refine ⟨sym.eigenvectorUnitary.val, sym.eigenvalues, ?_, ?_, ?_⟩
  · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using sym.eigenvectorUnitary.property.1
  · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using sym.eigenvectorUnitary.property.2
  · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using sym.spectral_theorem

/-- One diagonal shift makes every member of a finite symmetric family
positive definite, and does not increase the alphabet of any entry. -/
theorem shift {ι : Type} [Fintype ι] (H : ι → Mat r r)
    (sym : ∀ i, (H i).IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, ∃ (Q : Mat r r) (v : Fin r → ℝ),
      Q.transpose * Q = 1 ∧ Q * Q.transpose = 1 ∧ (∀ j, 0 < v j) ∧
      H i + t • (1 : Mat r r) = Q * Matrix.diagonal v * Q.transpose := by
  choose Q v gram act eq using fun i => diagonalize (H i) (sym i)
  obtain ⟨a,ha⟩ := (Set.finite_range (fun p : ι × Fin r => -v p.1 p.2)).bddAbove
  let t := max a 0 + 1
  refine ⟨t,by unfold t; positivity, fun i =>
    ⟨Q i, fun j => v i j + t, gram i, act i, ?_, ?_⟩⟩
  · intro j
    have h : -v i j ≤ a := ha (Set.mem_range_self (i,j))
    unfold t
    linarith only [h, le_max_left a (0:ℝ)]
  · have diag : Matrix.diagonal (fun _ : Fin r => t) = t • (1 : Mat r r) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [← Matrix.diagonal_add, diag, Matrix.mul_add, Matrix.add_mul, ← eq,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, act]

/-- A common Gram matrix can be completed to a positive multiple of the
identity by appending the same r rows. -/
theorem complete (H : Mat r r) (sym : H.IsHermitian) :
    ∃ (t : ℝ) (C : Mat r r), 0 < t ∧ H + C.transpose * C = t • (1 : Mat r r) := by
  obtain ⟨t,ht,f⟩ := shift (fun _ : Unit => -H) (fun _ => sym.neg)
  obtain ⟨Q,v,_,_,vp,he⟩ := f ()
  let D := Matrix.diagonal (fun j => √(v j))
  have dd : D * D = Matrix.diagonal v := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun j => Real.mul_self_sqrt (vp j).le)
  refine ⟨t,D * Q.transpose,ht,?_⟩
  have dtr : D.transpose = D := Matrix.diagonal_transpose _
  rw [Matrix.transpose_mul,dtr,Matrix.transpose_transpose, ← Matrix.mul_assoc,
    Matrix.mul_assoc Q D D, dd, ← he]
  abel

end
end MatrixCompletion.Nonadaptive.Grid
