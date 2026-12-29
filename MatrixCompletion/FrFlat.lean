import MatrixCompletion.PlaneRotate

/-! # Flat four-row rank-two matrices are graphs of rotations -/

namespace MatrixCompletion.Nonadaptive
open Minimax
noncomputable section

private theorem orient_orthogonal (a b c d : ℝ) (h₁ : a*a+b*b=1) (h₂ : c*c+d*d=1)
    (h₃ : a*c+b*d=0) : (c = -b ∧ d = a) ∨ (a = -d ∧ b = c) := by
  have sq : (a*d-b*c)^2 = 1 := by
    linear_combination (c*c+d*d)*h₁ + h₂ - (a*c+b*d)*h₃
  rcases sq_eq_one_iff.mp sq with h|h
  · left
    constructor
    · linear_combination -c*h₁ + a*h₃ - b*h
    · linear_combination -d*h₁ + b*h₃ + a*h
  · right
    constructor
    · linear_combination -a*h₂ + c*h₃ + d*h
    · linear_combination -b*h₂ + d*h₃ - c*h

private theorem flat_zero (P : Mat 4 4) (sym : ∀ i j, P i j = P j i)
    (diag : ∀ i, P i i = 0) (gram : P * P.transpose = 1) :
    ∃ R : Equiv.Perm (Fin 4), P (R 2) (R 3) = 0 := by
  have off (j : Fin 4) (ne : 0 ≠ j) : ∑ i, P 0 i * P j i = 0 := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,if_neg ne] using
      congrFun (congrFun gram 0) j
  have h₁ := off 1 (by decide)
  have h₂ := off 2 (by decide)
  have h₃ := off 3 (by decide)
  norm_num [Fin.sum_univ_succ,show (2 : Fin 3).succ = 3 by rfl,diag] at h₁ h₂ h₃
  rw [sym 2 1] at h₂
  rw [sym 3 1, sym 3 2] at h₃
  have h : P 0 2 * P 0 3 * P 2 3 = 0 := by
    linear_combination (P 0 2/2)*h₂ + (P 0 3/2)*h₃ - (P 0 1/2)*h₁
  rcases mul_eq_zero.mp h with h|h
  · rcases mul_eq_zero.mp h with h|h
    · exact ⟨Equiv.swap 0 3, show P 2 0 = 0 from (sym 2 0).trans h⟩
    · exact ⟨Equiv.swap 0 2,h⟩
  exact ⟨Equiv.refl _,h⟩

private theorem flat_reorder {X : Mat 4 2} (P : Mat 4 4)
    (sym : ∀ i j, P i j = P j i) (diag : ∀ i, P i i = 0)
    (gram : P * P.transpose = 1) (fix : P * X = X) :
    ∃ R : Equiv.Perm (Fin 4), ∃ u v : ℝ, u^2 + v^2 = 1 ∧
      ∀ j : Fin 2, X (R 2) j = u * X (R 0) j - v * X (R 1) j ∧
        X (R 3) j = v * X (R 0) j + u * X (R 1) j := by
  obtain ⟨R,zero⟩ := flat_zero P sym diag gram
  have zero' := (sym (R 3) (R 2)).trans zero
  have four (f : Fin 4 → ℝ) :
      ∑ i, f i = f (R 0) + f (R 1) + f (R 2) + f (R 3) := by
    rw [← Equiv.sum_comp R f]
    norm_num [Fin.sum_univ_succ,show (2 : Fin 3).succ = 3 by rfl,add_assoc]
  have h₁ := congrFun (congrFun gram (R 2)) (R 2)
  have h₂ := congrFun (congrFun gram (R 3)) (R 3)
  have h₃ := congrFun (congrFun gram (R 2)) (R 3)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,four,diag,zero,zero',mul_zero,
    add_zero,Matrix.one_apply,EmbeddingLike.apply_eq_iff_eq,
    if_true,if_neg (show (2 : Fin 4) ≠ 3 by decide)] at h₁ h₂ h₃
  let a := P (R 2) (R 0)
  let b := P (R 2) (R 1)
  let c := P (R 3) (R 0)
  let d := P (R 3) (R 1)
  have A (j) : X (R 2) j = a * X (R 0) j + b * X (R 1) j := by
    simpa only [a,b,Matrix.mul_apply,four,diag,zero,zero_mul,add_zero] using
      congrFun (congrFun fix.symm (R 2)) j
  have B (j) : X (R 3) j = c * X (R 0) j + d * X (R 1) j := by
    simpa only [c,d,Matrix.mul_apply,four,diag,zero',zero_mul,add_zero] using
      congrFun (congrFun fix.symm (R 3)) j
  rcases orient_orthogonal a b c d h₁ h₂ h₃ with ⟨hc,hd⟩|⟨ha,hb⟩
  · refine ⟨R,a,-b,?_,fun j => ⟨?_,?_⟩⟩
    · simpa only [a,b,pow_two,neg_mul_neg] using h₁
    · rw [A]; ring
    · rw [B,hc,hd]
  · refine ⟨(Equiv.swap 2 3).trans R,c,-d,?_,fun j => ⟨?_,?_⟩⟩
    · simpa only [c,d,pow_two,neg_mul_neg] using h₂
    · change X (R 3) j = c * X (R 0) j - -d * X (R 1) j
      rw [B]; ring
    · change X (R 2) j = -d * X (R 0) j + c * X (R 1) j
      rw [A,ha,hb]

/-- The rows of a flat four-by-two matrix can be ordered into two
pairs related by a rotation, common to both columns. -/
theorem fr_flat {X : Mat 4 2} (S : CompactSVD X 2)
    (flat : ∀ i, energy S.U i = (1:ℝ)/2) :
    ∃ R : Equiv.Perm (Fin 4), ∃ u v : ℝ, u^2 + v^2 = 1 ∧
      ∀ j : Fin 2, X (R 2) j = u * X (R 0) j - v * X (R 1) j ∧
        X (R 3) j = v * X (R 0) j + u * X (R 1) j := by
  let Q := S.U * S.U.transpose
  let P := Q + Q - 1
  have idem : Q * Q = Q := by
    unfold Q
    rw [Matrix.mul_assoc,← Matrix.mul_assoc S.U.transpose,S.orthU,Matrix.one_mul]
  have right : Q * X = X := by
    have u : Q * S.U = S.U := by
      unfold Q
      rw [Matrix.mul_assoc,S.orthU,Matrix.mul_one]
    calc
      Q * X = Q * (S.U * Matrix.diagonal S.σ * S.V.transpose) := congrArg (Q * ·) S.reconstruct
      _ = X := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,u,← S.reconstruct]
  have tr : P.transpose = P := by
    simp only [P,Q,Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_one,
      Matrix.transpose_mul,Matrix.transpose_transpose]
  refine flat_reorder P (fun i j => congrFun (congrFun tr j) i) ?_ ?_ ?_
  · intro i
    have val : Q i i = 1/2 := by
      simpa only [energy,Q,Matrix.mul_apply,Matrix.transpose_apply,pow_two] using flat i
    simp only [P,Matrix.sub_apply,Matrix.add_apply,val,Matrix.one_apply_eq]
    norm_num
  · rw [tr]
    simp only [P,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_one,Matrix.one_mul,idem]
    abel
  · simp only [P,Matrix.sub_mul,Matrix.add_mul,right,Matrix.one_mul]
    abel

end
end MatrixCompletion.Nonadaptive
