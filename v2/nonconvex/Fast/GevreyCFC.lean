import Fast.GevreyMatrix
import Mathlib.LinearAlgebra.Matrix.HermitianFunctionalCalculus

/-!
# Frobenius estimates for the real symmetric functional calculus

The formulas in arbitrary eigenframes are transferred to mathlib's cfc.
The Fréchet derivative is stated within the symmetric matrices. Its
linear extension is defined on all real matrices. The normal block is
the compression to both low eigenspaces, including the kernel.
-/

noncomputable section
open Matrix Filter Asymptotics
open scoped Matrix.Norms.Frobenius Topology
namespace Fast.Gevrey
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {X Y : Matrix ι ι ℝ}

def eig (hX : X.IsHermitian) : DiagData ι where
  U := hX.eigenvectorUnitary
  d := hX.eigenvalues
  gram := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using (unitary.coe_star_mul_self hX.eigenvectorUnitary)
  full := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using (Matrix.mem_unitaryGroup_iff.mp hX.eigenvectorUnitary.property)

theorem base_eig (hX : X.IsHermitian) : (eig hX).base = X := by
  have he := hX.spectral_theorem
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at he
  exact he.symm

theorem filtered_eig (hX : X.IsHermitian) (a : ℝ) :
    (eig hX).filtered a = cfc (response a) X := by
  rw [hX.cfc_eq, Matrix.IsHermitian.cfc, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

/-- Low spectral projector. The boundary eigenvalues are in the high space. -/
def low (a : ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  cfc (fun x : ℝ => if |x| < a/4 then (1 : ℝ) else 0) X

theorem low_eig (hX : X.IsHermitian) (a : ℝ) :
    low a X = (eig hX).U * diagonal (fun i => if |(eig hX).d i| < a/4 then 1 else 0) *
      (eig hX).Uᵀ := by
  rw [low, hX.cfc_eq, Matrix.IsHermitian.cfc, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

theorem project_low (hX : X.IsHermitian) (a : ℝ) (E : Matrix ι ι ℝ) :
    (eig hX).project a E = E - low a X * E * low a X := by
  let B := eig hX
  rw [low_eig hX]
  let d := fun i => if |B.d i| < a/4 then (1 : ℝ) else 0
  let P := B.U * diagonal d * B.Uᵀ
  have he : B.mixed B (P * E * P) = diagonal d * B.mixed B E * diagonal d := by
    unfold P DiagData.mixed
    simp only [← Matrix.mul_assoc]
    rw [B.gram, one_mul, Matrix.mul_assoc _ B.Uᵀ, B.gram, mul_one]
  change B.project a E = E - P * E * P
  apply B.mixed_injective
  ext i j
  rw [B.mixed_project, B.mixed_sub, Matrix.sub_apply, he, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  by_cases hi : a/4 ≤ |B.d i|
  · simp [d, hi, not_lt.mpr hi]
  by_cases hj : a/4 ≤ |B.d j|
  · simp [d, hj, not_lt.mpr hj]
  simp [d, hi, hj, lt_of_not_ge hi, lt_of_not_ge hj]

def differential (a : ℝ) (hX : X.IsHermitian) : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  ((eig hX).linear a).toContinuousLinearMap


theorem cfc_pair {a C : ℝ} (ha : 0 < a) (hc : 0 ≤ C)
    (hb : ∀ x y, |kernel a x y| ≤ C)
    (hl : ∀ x y z, |kernel a x y - kernel a z y| ≤ (C / a) * |x-z|)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ‖cfc (response a) X - cfc (response a) Y‖ ≤ C * ‖X - Y‖ ∧
    ‖cfc (response a) X - cfc (response a) Y - differential a hY (X - Y)‖ ≤
      C * ‖X - Y‖ ^ 2 / a := by
  have h₁ := (eig hX).lipschitz (eig hY) ha hc hb
  have h₂ := (eig hX).quadratic (eig hY) ha hc hl
  rw [base_eig, base_eig, filtered_eig, filtered_eig] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem cfc_derivative {a : ℝ} (ha : 0 < a) (hY : Y.IsHermitian) :
    HasFDerivWithinAt (fun Z : Matrix ι ι ℝ => cfc (response a) Z)
      (differential a hY) {Z | Z.IsHermitian} Y := by
  obtain ⟨C,hc,h⟩ := kernel_bounds
  obtain ⟨hb,hl⟩ := h a ha
  have hc' := zero_lt_one.trans_le hc
  rw [HasFDerivWithinAt, hasFDerivAtFilter_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have he : ∀ᶠ X in 𝓝 Y, ‖X-Y‖ < ε*a/C := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      (show ∀ᶠ X in 𝓝 Y, X ∈ Metric.ball Y (ε*a/C) from
        Metric.ball_mem_nhds Y (by positivity))
  filter_upwards [eventually_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with X hX hxy
  apply (cfc_pair ha hc'.le hb hl hX hY).2.trans
  rw [div_le_iff₀ ha, sq, ← mul_assoc]
  have hsmall := (lt_div_iff₀ hc').mp hxy
  calc
    _ ≤ ε*a*‖X-Y‖ := mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact hsmall.le)
      (norm_nonneg _)
    _ = _ := by ring

/-- A single constant works at every dimension and positive scale. This
gives the full Lipschitz and quadratic estimates for the spectral map on
real symmetric matrices and the sharper projected estimate for the derivative. -/
theorem symmetric_filter_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ι : Type*) [Fintype ι] [DecidableEq ι],
      ∀ (a : ℝ), 0 < a → ∀ {Y : Matrix ι ι ℝ} (hY : Y.IsHermitian),
      HasFDerivWithinAt (fun Z : Matrix ι ι ℝ => cfc (response a) Z)
        (differential a hY) {Z | Z.IsHermitian} Y ∧
      (∀ E, ‖differential a hY E‖ ≤ C * ‖E - low a Y * E * low a Y‖) ∧
      (∀ X : Matrix ι ι ℝ, X.IsHermitian →
        ‖cfc (response a) X - cfc (response a) Y‖ ≤ C * ‖X - Y‖ ∧
        ‖cfc (response a) X - cfc (response a) Y - differential a hY (X-Y)‖ ≤
          C * ‖X-Y‖ ^ 2 / a) := by
  obtain ⟨C,hc,h⟩ := kernel_bounds
  refine ⟨C,hc,?_⟩
  intro ι _ _ a ha Y hY
  obtain ⟨hb,hl⟩ := h a ha
  have hc' := zero_le_one.trans hc
  refine ⟨cfc_derivative ha hY, ?_, fun _ hX => cfc_pair ha hc' hb hl hX hY⟩
  intro E
  rw [← project_low hY]
  exact (eig hY).projected_linear ha hc' hb E

end Fast.Gevrey

