import Fast.GevreySlope
import Mathlib.Analysis.Matrix
import Mathlib.LinearAlgebra.Matrix.Spectrum
open Matrix Filter Asymptotics
open scoped Matrix.Norms.Frobenius Topology

/-!
# A gap-free divided-difference expansion on symmetric matrices

All matrix norms in this file are Frobenius norms. Diagonalizations may
use arbitrary orthogonal bases on repeated eigenvalues. We compare the two
matrices in mixed coordinates, using the eigenbasis of the new matrix on
the left and that of the base on the right. The quadratic error is bounded
entrywise by a product of two matrices of absolute values. This gives a
dimension-free estimate.
-/

noncomputable section
namespace Fast.Gevrey

variable {ι : Type*} [Fintype ι]

theorem frob_sq (X : Matrix ι ι ℝ) :
    ‖X‖ ^ 2 = ∑ i, ∑ j, |X i j| ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.norm_eq_abs, Real.rpow_two]

theorem frob_trace (X : Matrix ι ι ℝ) : ‖X‖ ^ 2 = (X * Xᵀ).trace := by
  rw [frob_sq]
  simp only [sq_abs, Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, ← sq]

theorem frob_compare {X Y : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, |X i j| ≤ c * |Y i j|) : ‖X‖ ≤ c * ‖Y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, frob_sq, frob_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _

theorem frob_abs (X : Matrix ι ι ℝ) : ‖X.map abs‖ = ‖X‖ :=
  frobenius_norm_map_eq X _ (fun y => by simp)

variable [DecidableEq ι]

/-- One orthogonal eigenframe, including the zero eigenvalues. -/
structure DiagData (ι : Type*) [Fintype ι] [DecidableEq ι] where
  U : Matrix ι ι ℝ
  d : ι → ℝ
  gram : Uᵀ * U = 1
  full : U * Uᵀ = 1

namespace DiagData

variable (A B : DiagData ι)

def base := A.U * diagonal A.d * A.Uᵀ
def filtered (a : ℝ) := A.U * diagonal (response a ∘ A.d) * A.Uᵀ

def mixed (X : Matrix ι ι ℝ) := A.Uᵀ * X * B.U
def overlap := A.Uᵀ * B.U

theorem frob_left (X : Matrix ι ι ℝ) : ‖A.Uᵀ * X‖ = ‖X‖ := by
  have he : ‖A.Uᵀ * X‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [frob_trace, frob_trace, Matrix.transpose_mul, transpose_transpose,
      ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc A.U, A.full, one_mul]
  exact le_antisymm (le_of_sq_le_sq he.le (norm_nonneg _))
    (le_of_sq_le_sq he.ge (norm_nonneg _))

theorem frob_right (X : Matrix ι ι ℝ) : ‖X * A.U‖ = ‖X‖ := by
  rw [← frobenius_norm_transpose, Matrix.transpose_mul, A.frob_left, frobenius_norm_transpose]

theorem frob_mixed (X : Matrix ι ι ℝ) : ‖A.mixed B X‖ = ‖X‖ := by
  rw [mixed, B.frob_right, A.frob_left]

theorem mixed_sub (X Y : Matrix ι ι ℝ) :
    A.mixed B (X-Y) = A.mixed B X - A.mixed B Y := by
  rw [mixed, Matrix.mul_sub, Matrix.sub_mul]; rfl

theorem mixed_diff (l r : ι → ℝ) (i j : ι) :
    A.mixed B (A.U * diagonal l * A.Uᵀ - B.U * diagonal r * B.Uᵀ) i j =
      (l i - r j) * A.overlap B i j := by
  rw [mixed_sub, Matrix.sub_apply, mixed, mixed, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    A.gram, one_mul, Matrix.mul_assoc, Matrix.diagonal_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, B.gram, mul_one,
    ← Matrix.mul_assoc, Matrix.mul_diagonal]
  unfold overlap
  ring

theorem mixed_input (i j : ι) :
    A.mixed B (A.base - B.base) i j = (A.d i - B.d j) * A.overlap B i j :=
  A.mixed_diff B A.d B.d i j

theorem mixed_output {a : ℝ} (ha : 0 < a) (i j : ι) :
    A.mixed B (A.filtered a - B.filtered a) i j =
      kernel a (A.d i) (B.d j) * A.mixed B (A.base - B.base) i j := by
  unfold filtered
  rw [mixed_diff, mixed_input, ← mul_assoc, kernel_mul ha]
  rfl

theorem lipschitz {a C : ℝ} (ha : 0 < a) (hc : 0 ≤ C)
    (hb : ∀ x y, |kernel a x y| ≤ C) :
    ‖A.filtered a - B.filtered a‖ ≤ C * ‖A.base-B.base‖ := by
  rw [← A.frob_mixed B (A.filtered a - B.filtered a), ← A.frob_mixed B (A.base-B.base)]
  apply frob_compare hc
  intro i j
  rw [mixed_output A B ha, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb _ _) (abs_nonneg _)

/-- Schur multiplication in the eigenframe of B. -/
def schur (m : ι → ι → ℝ) : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ where
  toFun X := B.U * Matrix.of (fun i j => m i j * B.mixed B X i j) * B.Uᵀ
  map_add' X Y := by
    have he : Matrix.of (fun i j => m i j * B.mixed B (X+Y) i j) =
        Matrix.of (fun i j => m i j * B.mixed B X i j) +
        Matrix.of (fun i j => m i j * B.mixed B Y i j) := by
      ext i j
      simp only [mixed, Matrix.add_mul, Matrix.add_apply,
        Matrix.of_apply, mul_add]
    rw [he, Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by
    have he : Matrix.of (fun i j => m i j * B.mixed B (r • X) i j) =
        r • Matrix.of (fun i j => m i j * B.mixed B X i j) := by
      ext i j
      simp only [mixed, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul]
      ring
    rw [he, Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem mixed_schur (m : ι → ι → ℝ) (X : Matrix ι ι ℝ) (i j : ι) :
    B.mixed B (B.schur m X) i j = m i j * B.mixed B X i j := by
  let Z := Matrix.of (fun i j => m i j * B.mixed B X i j)
  change (B.Uᵀ * (B.U * Z * B.Uᵀ) * B.U) i j = Z i j
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, B.gram, one_mul, Matrix.mul_assoc,
    B.gram, mul_one]

def linear (a : ℝ) : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
  B.schur (fun i j => kernel a (B.d i) (B.d j))

def project (a : ℝ) : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
  B.schur (fun i j => if a / 4 ≤ |B.d i| ∨ a / 4 ≤ |B.d j| then 1 else 0)

theorem mixed_linear (a : ℝ) (X : Matrix ι ι ℝ) (i j : ι) :
    B.mixed B (B.linear a X) i j = kernel a (B.d i) (B.d j) * B.mixed B X i j :=
  B.mixed_schur _ X i j

theorem mixed_project (a : ℝ) (X : Matrix ι ι ℝ) (i j : ι) :
    B.mixed B (B.project a X) i j =
      if a / 4 ≤ |B.d i| ∨ a / 4 ≤ |B.d j| then B.mixed B X i j else 0 := by
  rw [project, mixed_schur]
  split <;> simp

theorem mixed_injective : Function.Injective (B.mixed B) := by
  intro X Y h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← B.frob_mixed B, mixed_sub, h, sub_self, norm_zero]

theorem project_idem (a : ℝ) (X : Matrix ι ι ℝ) :
    B.project a (B.project a X) = B.project a X := by
  apply B.mixed_injective
  ext i j
  rw [mixed_project, mixed_project]
  split <;> rfl

theorem project_norm (a : ℝ) (X : Matrix ι ι ℝ) : ‖B.project a X‖ ≤ ‖X‖ := by
  rw [← B.frob_mixed B (B.project a X), ← B.frob_mixed B X]
  refine (frob_compare (X := _) (Y := B.mixed B X) zero_le_one ?_).trans_eq (one_mul _)
  intro i j
  rw [mixed_project, one_mul]
  split
  · exact le_rfl
  · exact (abs_zero.le.trans (abs_nonneg _))

theorem linear_normal {a : ℝ} (ha : 0 < a) (X : Matrix ι ι ℝ) :
    B.linear a (X - B.project a X) = 0 := by
  apply B.mixed_injective
  ext i j
  rw [mixed_linear, mixed_sub, Matrix.sub_apply, mixed_project]
  have hzero : B.mixed B 0 = 0 := by simp [mixed]
  rw [hzero, Matrix.zero_apply]
  split
  · rw [sub_self, mul_zero]
  · next h =>
    have hh := not_or.mp h
    rw [kernel_low ha (lt_of_not_ge hh.1) (lt_of_not_ge hh.2), zero_mul]

theorem linear_norm {a C : ℝ} (hc : 0 ≤ C) (hb : ∀ x y, |kernel a x y| ≤ C)
    (X : Matrix ι ι ℝ) : ‖B.linear a X‖ ≤ C * ‖X‖ := by
  rw [← B.frob_mixed B (B.linear a X), ← B.frob_mixed B X]
  refine frob_compare hc ?_
  intro i j
  rw [mixed_linear, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb _ _) (abs_nonneg _)

theorem projected_linear {a C : ℝ} (ha : 0 < a) (hc : 0 ≤ C)
    (hb : ∀ x y, |kernel a x y| ≤ C) (X : Matrix ι ι ℝ) :
    ‖B.linear a X‖ ≤ C * ‖B.project a X‖ := by
  have he := B.linear_normal ha X
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  exact B.linear_norm hc hb _


theorem overlap_mixed (X : Matrix ι ι ℝ) :
    A.overlap B * B.mixed B X = A.mixed B X := by
  unfold mixed overlap
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ B.U, B.full, mul_one]

/-- Exact second-order difference before estimating the two factors. -/
theorem mixed_error {a : ℝ} (ha : 0 < a) (i j : ι) :
    A.mixed B (A.filtered a - B.filtered a - B.linear a (A.base - B.base)) i j =
      ∑ k, (kernel a (A.d i) (B.d j) - kernel a (B.d k) (B.d j)) *
        A.overlap B i k * B.mixed B (A.base-B.base) k j := by
  rw [mixed_sub, Matrix.sub_apply, mixed_output A B ha, ← A.overlap_mixed B,
    ← A.overlap_mixed B (B.linear a _), Matrix.mul_apply, Matrix.mul_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [B.mixed_linear]
  ring

theorem mixed_error_le {a D : ℝ} (ha : 0 < a) (hd : 0 ≤ D)
    (hl : ∀ x y z, |kernel a x y - kernel a z y| ≤ D * |x-z|) (i j : ι) :
    |A.mixed B (A.filtered a - B.filtered a - B.linear a (A.base-B.base)) i j| ≤
    D * |((A.mixed B (A.base-B.base)).map abs * (B.mixed B (A.base-B.base)).map abs) i j| := by
  rw [mixed_error A B ha, Matrix.mul_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hd)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro k _
  rw [Matrix.map_apply, Matrix.map_apply, A.mixed_input, abs_mul, abs_mul, abs_mul,
    ← mul_assoc D _ |B.mixed B (A.base-B.base) k j|, ← mul_assoc D]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hl _ _ _) (abs_nonneg _)) (abs_nonneg _)

theorem quadratic {a C : ℝ} (ha : 0 < a) (hc : 0 ≤ C)
    (hl : ∀ x y z, |kernel a x y - kernel a z y| ≤ (C / a) * |x-z|) :
    ‖A.filtered a - B.filtered a - B.linear a (A.base - B.base)‖ ≤
      C * ‖A.base - B.base‖^2 / a := by
  have hd := div_nonneg hc ha.le
  rw [← A.frob_mixed B (A.filtered a - B.filtered a - B.linear a (A.base - B.base))]
  apply (frob_compare hd (A.mixed_error_le B ha hd hl)).trans
  apply (mul_le_mul_of_nonneg_left (frobenius_norm_mul _ _) hd).trans
  rw [frob_abs, frob_abs, frob_mixed, frob_mixed, ← sq, div_mul_eq_mul_div]

end DiagData

/-- Bounds in arbitrary eigenframes, with a dimension-independent constant.
The same real scalar C works on every positive cutoff scale. -/
theorem matrix_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ A B : DiagData ι,
      ‖A.filtered a - B.filtered a‖ ≤ C * ‖A.base - B.base‖ ∧
      (∀ X, ‖B.linear a X‖ ≤ C * ‖B.project a X‖) ∧
      ‖A.filtered a - B.filtered a - B.linear a (A.base - B.base)‖ ≤
        C * ‖A.base - B.base‖^2 / a := by
  obtain ⟨C,hc,h⟩ := kernel_bounds
  have hc' := zero_le_one.trans hc
  refine ⟨C,hc,?_⟩
  intro a ha A B
  obtain ⟨hb,hl⟩ := h a ha
  exact ⟨A.lipschitz B ha hc' hb, B.projected_linear ha hc' hb, A.quadratic B ha hc' hl⟩

