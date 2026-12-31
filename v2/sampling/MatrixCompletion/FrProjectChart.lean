import MatrixCompletion.FrProjectRotation

/-! # Reading half-angle coordinates from a regular rotated frame -/

namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Finset Classical Matrix Projective

variable {R : Equiv.Perm (Fin 4)} {X : Mat 4 2} {u v : ℝ} {j : Fin 2}

private theorem chart_coords {a b c d : ℝ} (g : u^2 + v^2 = 1) (np : u ≠ -1)
    (hc : c = u*a-v*b) (hd : d = v*a+u*b) (ne : b+d ≠ 0) :
    let t := v/(1+u)
    let x := (a+c)/(b+d)
    a = (x+t)*((b+d)/2) ∧ b = (1-t*x)*((b+d)/2) ∧
    c = (x-t)*((b+d)/2) ∧ d = (1+t*x)*((b+d)/2) := by
  let t := v/(1+u)
  let x := (a+c)/(b+d)
  have den : 1+u ≠ 0 := by intro eq; apply np; linarith only [eq]
  have h : t*(b+d) = a-c := by
    unfold t
    rw [div_mul_eq_mul_div,div_eq_iff den,hc,hd]
    linear_combination a*g
  have k : t*(a+c) = d-b := by
    unfold t
    rw [div_mul_eq_mul_div,div_eq_iff den,hc,hd]
    linear_combination -b*g
  have q : x*(b+d) = a+c := div_mul_cancel₀ _ ne
  have r : t*x*(b+d) = d-b := by rw [mul_assoc,q,k]
  change a = (x+t)*((b+d)/2) ∧ b = (1-t*x)*((b+d)/2) ∧
    c = (x-t)*((b+d)/2) ∧ d = (1+t*x)*((b+d)/2)
  exact ⟨by linarith only [q,h],by linarith only [r],by linarith only [q,h],
    by linarith only [r]⟩

/-- The half-angle formula recovers every coordinate, with a single
nonzero scale for the entire column. -/
theorem chart_dir (g : Rot R X u v) (np : u ≠ -1) (h : regular R X j) :
    ∀ i, X (R i) j = col (v/(1+u)) (param R X j) i * ((X (R 1) j + X (R 3) j)/2) := by
  obtain ⟨a,b,c,d⟩ := chart_coords g.1 np (g.2 j).1 (g.2 j).2 h.2
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

private theorem independent (S : CompactSVD X 2) {a b : ℝ} (ha : a ≠ 0)
    (prop : ∀ i, X i 0 * a = X i 1 * b) : False := by
  let D := diagonal S.σ * S.V.transpose
  have unit : IsUnit D := (sigma_unit S).mul (Matrix.isUnit_of_right_inverse S.orthV)
  have key : S.U.transpose * X = D := by
    conv_lhs => rhs; rw [S.reconstruct]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,S.orthU,Matrix.one_mul]
  let L := D⁻¹ * S.U.transpose
  have eq : L * X = 1 := by
    unfold L
    rw [Matrix.mul_assoc,key,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp unit)]
  have z : (L * X) 0 0 * a = (L * X) 0 1 * b := by
    rw [Matrix.mul_apply,Matrix.mul_apply,sum_mul,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc,prop,mul_assoc]
  simp [eq,ha] at z

/-- Regular rotation charts yield distinct column parameters at rank two. -/
theorem chart_valid (g : Rot R X u v) (np : u ≠ -1) (h : ∀ j, regular R X j)
    (S : CompactSVD X 2) : valid (v/(1+u)) (param R X 0) (param R X 1) := by
  have nz (j : Fin 2) (i : Fin 4) : col (v/(1+u)) (param R X j) i ≠ 0 := by
    intro z
    exact (h j).1 i (by rw [chart_dir g np (h j) i,z,zero_mul])
  refine ⟨?_,nz 0,nz 1⟩
  intro eq
  apply independent S (b := (X (R 1) 0 + X (R 3) 0)/2)
    (div_ne_zero (h 1).2 (by norm_num : (2:ℝ) ≠ 0))
  intro i
  obtain ⟨k,rfl⟩ := R.surjective i
  have left := chart_dir g np (h 0) k
  have right := chart_dir g np (h 1) k
  rw [eq] at left
  exact (congrArg (· * _) left).trans
    ((mul_right_comm _ _ _).trans (congrArg (· * _) right.symm))

end
end MatrixCompletion.Nonadaptive.Four
