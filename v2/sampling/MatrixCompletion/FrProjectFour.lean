import MatrixCompletion.FrProject
import MatrixCompletion.BorFixed

/-! # Four-row flat rank-two projective charts -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Matrix Leverage Projective

/-- Half-angle coordinates on a projective column. -/
def col (t x : ℝ) : Fin 4 → ℝ := ![x+t,1-t*x,x-t,1+t*x]

@[simp] theorem col₀ (t x : ℝ) : col t x 0 = x+t := rfl
@[simp] theorem col₁ (t x : ℝ) : col t x 1 = 1-t*x := rfl
@[simp] theorem col₂ (t x : ℝ) : col t x 2 = x-t := rfl
@[simp] theorem col₃ (t x : ℝ) : col t x 3 = 1+t*x := rfl

def ratio (i j : Fin 4) (t x : ℝ) := col t x i / col t x j

def target (t x y : ℝ) : Mat 4 2 := Matrix.of (fun i j => ![col t x i,col t y i] j)

@[simp] theorem first (t x y : ℝ) (i : Fin 4) : target t x y i 0 = col t x i := rfl
@[simp] theorem second (t x y : ℝ) (i : Fin 4) : target t x y i 1 = col t y i := rfl

theorem flat_target {t x y : ℝ} (h : x ≠ y) :
    ∃ S : CompactSVD (target t x y) 2, scores S = flat 4 2 2 := by
  let U : Mat 4 2 := !![1,t; -t,1; 1,-t; t,1]
  let C : Mat 2 2 := !![x,y; 1,1]
  let d := 2*(1+t^2)
  have dp : 0 < d := by unfold d; positivity
  have unit : IsUnit C := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_two,isUnit_iff_ne_zero]
    simpa [C] using sub_ne_zero.mpr h
  have gram : U.transpose * U = diagonal (fun _ => d) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U,d,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.diagonal] <;> ring
  have inv : (U.transpose * U) * diagonal (fun _ => d⁻¹) = 1 := by
    rw [gram,diagonal_mul_diagonal]
    simp [dp.ne']
  have eq : U * C = target t x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U,C,col,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
  have plan := chart_svd U (1 : Mat 2 2) C (Matrix.isUnit_of_right_inverse inv) (by simp) unit
  have e : (U.transpose * U)⁻¹ = diagonal (fun _ => d⁻¹) := by
    exact Matrix.inv_eq_right_inv inv
  have p : (fun i => (U * (U.transpose * U)⁻¹ * U.transpose) i i) =
      (fun _ => (2:ℝ)/4) := by
    rw [e]
    funext i
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,
      diagonal_apply_eq,diagonal_apply_ne _ (show (0:Fin 2) ≠ 1 by decide),
      diagonal_apply_ne _ (show (1:Fin 2) ≠ 0 by decide)]
    fin_cases i <;> norm_num [U] <;> field_simp <;> unfold d <;> ring
  rw [transpose_one,Matrix.mul_one,eq,p] at plan
  simpa [flat] using plan

theorem col_unique {t x s y u v : ℝ} (nz : u ≠ 0)
    (e : ∀ i, col t x i * u = col s y i * v) : t = s ∧ x = y := by
  have h₀ := e 0
  have h₁ := e 1
  have h₂ := e 2
  have h₃ := e 3
  simp only [col₀,col₁,col₂,col₃] at h₀ h₁ h₂ h₃
  have eq : u = v := by linarith
  subst v
  exact ⟨mul_right_cancel₀ nz (show t*u = s*u by linarith),
    mul_right_cancel₀ nz (show x*u = y*u by linarith)⟩

theorem dirs_inj {t x y s a b : ℝ}
    (e : normal (target t x y) = normal (target s a b)) : t = s ∧ x = a ∧ y = b := by
  have one := col_unique (t:=t) (s:=s) (x:=x) (y:=a)
    (v:=(anchor (target s a b) 0)⁻¹) (inv_ne_zero (anchor_ne (target t x y) 0))
    (fun i => congrFun (congrFun e i) 0)
  have two := col_unique (t:=t) (s:=s) (x:=y) (y:=b)
    (v:=(anchor (target s a b) 1)⁻¹) (inv_ne_zero (anchor_ne (target t x y) 1))
    (fun i => congrFun (congrFun e i) 1)
  exact ⟨one.1,one.2,two.2⟩

/-- The chart is regular when all entries are observed as nonzeros
and the two columns are independent. -/
def valid (t x y : ℝ) : Prop :=
  x ≠ y ∧ (∀ i, col t x i ≠ 0) ∧ (∀ i, col t y i ≠ 0)

theorem full_support {t x y : ℝ} (h : valid t x y) : supp (target t x y) = univ := by
  ext ⟨i,j⟩
  fin_cases j
  · simp [h.2.1]
  · simp [h.2.2]

end
end MatrixCompletion.Nonadaptive.Four
