import MatrixCompletion.BorDimensionBase
import MatrixCompletion.LevSplit

/-! # Coding a fixed-diagonal projection of codimension at most one -/

namespace MatrixCompletion.Nonadaptive.BorCodim
noncomputable section
open Matrix Module Classical Leverage
variable {n r : ℕ} {Q R : Mat n n}

/-- Every two by two minor of a matrix of rank at most one vanishes. -/
private theorem minor (h : Q.rank ≤ 1) (i j k l : Fin n) :
    Q i j * Q k l = Q i l * Q k j := by
  have sub (a b : Fin 2 → Fin n) : (Q.submatrix a b).rank ≤ 1 := by
    have x : (Q.submatrix a id).rank ≤ 1 :=
      (rank_submatrix_le a (Equiv.refl _) Q).trans h
    have y := rank_submatrix_le b (Equiv.refl _) (Q.submatrix a id).transpose
    rw [rank_transpose] at y
    rw [← rank_transpose]
    exact y.trans x
  let M := Q.submatrix ![i,k] ![j,l]
  have van : M.det = 0 := by
    by_contra nz
    have rk := rank_of_isUnit M ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))
    rw [Fintype.card_fin] at rk
    have le : M.rank ≤ 1 := sub _ _
    omega
  rw [det_fin_two] at van
  exact sub_eq_zero.mp van

/-- The signs of one column, indexed by a nonzero diagonal position
chosen from the profile alone. -/
def signCode (s : Fin n → ℝ) (Q : Mat n n) : Fin n → Bool :=
  if h : ∃ i, s i ≠ 0 then fun i => decide (0 ≤ Q i h.choose) else fun _ => false

private theorem code_inj (s : Fin n → ℝ) (qs : Q.transpose = Q) (rs : R.transpose = R)
    (qh : Q.rank ≤ 1) (rh : R.rank ≤ 1)
    (qd : ∀ i, Q i i = s i) (rd : ∀ i, R i i = s i)
    (eq : signCode s Q = signCode s R) : Q = R := by
  have sq {M : Mat n n} (sym : M.transpose = M) (rk : M.rank ≤ 1)
      (diag : ∀ i, M i i = s i) (i j : Fin n) : M i j ^ 2 = s i * s j := by
    have e : M j i = M i j := congrFun (congrFun sym i) j
    rw [pow_two,← diag,← diag,minor rk i i j j,e]
  by_cases h : ∃ i, s i ≠ 0
  · let a := h.choose
    have nz : s a ≠ 0 := h.choose_spec
    simp only [signCode,dif_pos h] at eq
    have col (i) : Q i a = R i a := by
      have signs : (0 ≤ Q i a) ↔ (0 ≤ R i a) := by
        simpa using congrFun eq i
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        ((sq qs qh qd i a).trans (sq rs rh rd i a).symm) with same|op
      · exact same
      by_cases p : 0 ≤ Q i a
      · linarith only [op,p,signs.mp p]
      · linarith only [op,lt_of_not_ge p,lt_of_not_ge (mt signs.mpr p)]
    ext i j
    apply mul_right_cancel₀ nz
    have q := minor qh i j a a
    have r := minor rh i j a a
    rw [qd,show Q a j = Q j a from congrFun (congrFun qs j) a,col,col] at q
    rw [rd,show R a j = R j a from congrFun (congrFun rs j) a] at r
    exact q.trans r.symm
  · push Not at h
    ext i j
    have x := sq qs qh qd i j
    have y := sq rs rh rd i j
    rw [h,zero_mul] at x y
    exact (sq_eq_zero_iff.mp x).trans (sq_eq_zero_iff.mp y).symm

private theorem properties (hn : n ≤ r+1) {U : Mat n r} (orth : U.transpose * U = 1)
    {z : Fin n → ℝ} (diag : lev U = z) :
    let M := 1 - U * U.transpose
    M.transpose = M ∧ M.rank ≤ 1 ∧ ∀ i, M i i = 1 - z i := by
  let P := U * U.transpose
  have idemp : P * P = P := by
    unfold P
    rw [Matrix.mul_assoc,← Matrix.mul_assoc U.transpose,orth,Matrix.one_mul]
  have orth' : (1-P)*(1-P) = 1-P := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,idemp,sub_self,sub_zero]
  have tr : P.trace = (r:ℝ) := by
    unfold P
    rw [trace_mul_comm,orth,trace_one,Fintype.card_fin]
  refine ⟨by rw [transpose_sub,transpose_one,transpose_mul,transpose_transpose],?_,?_⟩
  · change (1-P).rank ≤ 1
    have eq := BorDimension.rank_trace _ orth'
    rw [trace_sub,tr,trace_one,Fintype.card_fin] at eq
    have le : (n:ℝ) ≤ r+1 := by exact_mod_cast hn
    exact_mod_cast (show ((1-P).rank:ℝ) ≤ 1 by linarith)
  · intro i
    rw [sub_apply,one_apply_eq,← diag]
    simp [Matrix.mul_apply,lev,pow_two]

def frameCode (z : Fin n → ℝ) (U : Mat n r) : Fin n → Bool :=
  signCode (fun i => 1-z i) (1 - U * U.transpose)

/-- At codimension zero or one there are at most 2^n projections
with a given diagonal. -/
theorem frameCode_eq (hn : n ≤ r+1) {z : Fin n → ℝ} {U V : Mat n r}
    (u : U.transpose * U = 1) (v : V.transpose * V = 1)
    (du : lev U = z) (dv : lev V = z)
    (eq : frameCode z U = frameCode z V) : U * U.transpose = V * V.transpose := by
  obtain ⟨us,ur,ud⟩ := properties hn u du
  obtain ⟨vs,vr,vd⟩ := properties hn v dv
  exact sub_right_injective (code_inj (fun i => 1-z i) us vs ur vr ud vd eq)

end
end MatrixCompletion.Nonadaptive.BorCodim
