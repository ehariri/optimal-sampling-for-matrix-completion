import Fast.ComparisonAnalytic
import Fast.GevreyCFC

/-!
# A concrete square-matrix filter via continuous functional calculus

Oddness forces the two diagonal blocks to vanish. A proof with a
reflected eigenbasis avoids any convention on repeated eigenvalues.
The resulting map and its divided-difference differential can be used
directly in the one-mask run.
-/

open Fast.Recovery Fast.Numerics Fast.Gevrey
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
namespace Fast.Comparison.Spectral

variable {n : ℕ} {X Z : Mat n} {a : ℝ} {A B : DiagData (Idx n)}

theorem hermitian (X : Mat n) : (dil X).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, dil_transpose]

def eigensystem (X : Mat n) := eig (hermitian X)

@[simp] theorem eigensystem_base (X : Mat n) : (eigensystem X).base = dil X :=
  base_eig (hermitian X)

def filter (a : ℝ) (X : Mat n) : Mat n := readBlock n (cfc (response a) (dil X))

theorem unique_response (ha : 0 < a) (h : A.base = B.base) :
    A.filtered a = B.filtered a := by
  have h₀ := zero_le_one.trans kernel_spec.1
  have he := A.lipschitz B ha h₀ (kernel_spec.2 a ha).1
  rw [h, sub_self, norm_zero, mul_zero] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

def sign : Idx n → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
def flip (n : ℕ) := Matrix.diagonal (sign (n := n))

@[simp] theorem flip_transpose (n : ℕ) : (flip n)ᵀ = flip n :=
  Matrix.diagonal_transpose _

@[simp] theorem flip_flip (n : ℕ) : flip n * flip n = 1 := by
  ext i j
  rw [flip, Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply]
  split
  · subst j
    cases i <;> norm_num [sign]
  · exact mul_zero _

theorem flip_apply (Y : Full n) (i j : Idx n) :
    (flip n * Y * flip n) i j = sign i * Y i j * sign j := by
  rw [flip, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem flip_dil (X : Mat n) : flip n * dil X * flip n = -dil X := by
  ext i j
  rw [flip_apply]
  cases i <;> cases j <;> simp [sign,dil]

def reflect (A : DiagData (Idx n)) : DiagData (Idx n) where
  U := flip n * A.U
  d := fun i => -A.d i
  gram := by
    rw [Matrix.transpose_mul, flip_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (flip n), flip_flip, Matrix.one_mul, A.gram]
  full := by
    rw [Matrix.transpose_mul, flip_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc (flip n) A.U, A.full, Matrix.mul_one, flip_flip]

theorem reflected (U : Full n) (v : Idx n → ℝ) :
    (flip n * U) * Matrix.diagonal (fun i => -v i) * (flip n * U)ᵀ =
      -(flip n * (U * Matrix.diagonal v * Uᵀ) * flip n) := by
  rw [Matrix.transpose_mul, flip_transpose, ← Matrix.diagonal_neg,
    Matrix.mul_neg, Matrix.neg_mul]
  simp only [Matrix.mul_assoc]

theorem reflected_base (h : A.base = dil X) : (reflect A).base = A.base := by
  rw [DiagData.base, reflect]
  dsimp only
  rw [reflected, ← DiagData.base, h, flip_dil, neg_neg]

theorem response_neg (a x : ℝ) : response a (-x) = -response a x := by
  rw [response, response, neg_div, f_odd, mul_neg]

theorem reflected_output (A : DiagData (Idx n)) (a : ℝ) :
    (reflect A).filtered a = -(flip n * A.filtered a * flip n) := by
  unfold DiagData.filtered reflect
  simp only [Function.comp_def, response_neg]
  exact reflected _ _

theorem off_diagonal (ha : 0 < a) (h : A.base = dil X) :
    dil (readBlock n (A.filtered a)) = A.filtered a := by
  have ht : (A.filtered a)ᵀ = A.filtered a := by
    rw [DiagData.filtered, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have ho := unique_response ha (reflected_base h)
  rw [reflected_output] at ho
  have he (i j : Idx n) : -(sign i * A.filtered a i j * sign j) = A.filtered a i j := by
    rw [← flip_apply]
    exact congrArg (fun Y : Full n => Y i j) ho
  ext i j
  cases i <;> cases j
  · next i j =>
    change (0:ℝ) = _
    have hh := he (Sum.inl i) (Sum.inl j)
    simp only [sign, Sum.elim_inl, one_mul, mul_one] at hh
    linarith only [hh]
  · rfl
  · next i j =>
    have hs := congrArg (fun Y : Full n => Y (Sum.inr i) (Sum.inl j)) ht
    exact hs
  · next i j =>
    change (0:ℝ) = _
    have hh := he (Sum.inr i) (Sum.inr j)
    simp only [sign, Sum.elim_inr, neg_one_mul, mul_neg_one, neg_neg] at hh
    linarith only [hh]

theorem dil_filter (ha : 0 < a) (X : Mat n) :
    dil (filter a X) = cfc (response a) (dil X) := by
  rw [filter, ← filtered_eig (hermitian X)]
  exact off_diagonal ha (base_eig _)

theorem eigensystem_output (ha : 0 < a) (X : Mat n) :
    (eigensystem X).filtered a = dil (filter a X) := by
  rw [dil_filter ha]
  exact filtered_eig _ _


end Fast.Comparison.Spectral
