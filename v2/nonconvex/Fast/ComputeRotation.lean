import Fast.NumericsPivot

/-!
# Deterministic Jacobi rotations

The diagonalizing pair uses real arithmetic and two square roots.
The pivot rule takes the least maximizing row and then the least
maximizing column. The update leaves the other columns unchanged.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Finset
noncomputable section
namespace Fast.Numerics.Pivot

variable {n : ℕ} {B : Sq n} {U : ONB n} {i j : Fin n}

/-- The pivot entries are the upper diagonal, off-diagonal and lower
diagonal of the selected real symmetric block. -/
structure Pair (a b d : ℝ) where
  c : ℝ
  s : ℝ
  norm : c^2 + s^2 = 1
  zero : (c^2-s^2)*b + c*s*(d-a) = 0

/-- Use the sign of the diagonal difference when forming the root. -/
def makePair (a b d : ℝ) (hb : b ≠ 0) : Pair a b d := by
  let t := Real.sqrt ((d-a)^2 + 4*b^2)
  let v := if 0 ≤ d-a then t else -t
  let x := 2*b
  let y := d-a+v
  let r := Real.sqrt (x^2 + y^2)
  have hv : v^2 = (d-a)^2 + 4*b^2 := by
    have ht : t^2 = (d-a)^2 + 4*b^2 := Real.sq_sqrt (by positivity)
    unfold v
    split <;> simp [ht]
  have hx : x ≠ 0 := mul_ne_zero (by norm_num) hb
  have hp : 0 < x^2 + y^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  have hr : r^2 = x^2 + y^2 := Real.sq_sqrt hp.le
  have hr' : r ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have he : (x^2-y^2)*b + x*y*(d-a) = 0 := by
    unfold x y
    linear_combination -b*hv
  refine ⟨x/r,y/r,?_,?_⟩
  · rw [div_pow,div_pow,← add_div,← hr,div_self (pow_ne_zero _ hr')]
  · rw [div_pow,div_pow,← sub_div,div_mul_eq_mul_div,div_mul_div_comm,← sq,
        div_mul_eq_mul_div,← add_div,he,zero_div]

def column (U : ONB n) (i j : Fin n) (c s : ℝ) (k : Fin n) : Row n :=
  if k = i then c • U i + s • U j else
    if k = j then -s • U i + c • U j else U k

set_option maxHeartbeats 500000 in
theorem column_orthonormal (U : ONB n) (hij : i ≠ j) (c s : ℝ) (h : c^2+s^2 = 1) :
    Orthonormal ℝ (column U i j c s) := by
  rw [orthonormal_iff_ite]
  intro k l
  have ho := orthonormal_iff_ite.mp U.orthonormal
  by_cases hki : k = i
  · subst k
    by_cases hli : l = i
    · subst l
      simp [column,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        ho,hij,hij.symm]
      linear_combination h
    by_cases hlj : l = j
    · subst l
      simp [column,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        ho,hij,hij.symm,mul_comm]
    simp [column,hli,hlj,inner_add_left,real_inner_smul_left,ho,Ne.symm hli,Ne.symm hlj]
  by_cases hkj : k = j
  · subst k
    by_cases hli : l = i
    · subst l
      simp [column,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        ho,hij,hij.symm,mul_comm]
    by_cases hlj : l = j
    · subst l
      simp [column,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        ho,hij,hij.symm]
      linear_combination h
    simp [column,hij.symm,hli,hlj,inner_add_left,real_inner_smul_left,ho,Ne.symm hli,Ne.symm hlj]
  by_cases hli : l = i
  · subst l
    simp [column,hki,hkj,inner_add_right,real_inner_smul_right,ho]
  by_cases hlj : l = j
  · subst l
    simp [column,hki,hkj,hij.symm,inner_add_right,real_inner_smul_right,ho]
  simp [column,hki,hkj,hli,hlj,ho]

def rotate (U : ONB n) (hij : i ≠ j) (c s : ℝ) (h : c^2+s^2 = 1) : ONB n := by
  letI : Nonempty (Fin n) := ⟨i⟩
  have ho := column_orthonormal U hij c s h
  exact OrthonormalBasis.mk ho
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp [Row,Fast.Transport.Vec])).ge

theorem rotate_apply (U : ONB n) (hij : i ≠ j) (c s : ℝ) (h : c^2+s^2 = 1) (k : Fin n) :
    rotate U hij c s h k = column U i j c s k := by
  simp only [rotate,OrthonormalBasis.coe_mk]

theorem rotate_zero (hB : B† = B) (U : ONB n) (hij : i ≠ j)
    (z : Pair ⟪U i,B (U i)⟫ ⟪U i,B (U j)⟫ ⟪U j,B (U j)⟫) :
    let V := rotate U hij z.c z.s z.norm
    ⟪V i,B (V j)⟫ = 0 := by
  have hs : ⟪U j,B (U i)⟫ = ⟪U i,B (U j)⟫ := by
    rw [← adjoint_inner_left B,hB,real_inner_comm]
  simp only [rotate_apply,column,if_true,if_neg hij.symm,map_add,map_smul,inner_add_left,
    inner_add_right,real_inner_smul_left,real_inner_smul_right,hs]
  linear_combination z.zero


end Fast.Numerics.Pivot
