import Fast.DuhamelMatrix
import Fast.GevreyMatrix

/-!
# The ordered Fourier filter equals the real spectral filter

The proof works on each column of any orthogonal diagonalization.
Neither the size of the spectrum nor the multiplicities matter.
-/

noncomputable section
namespace Fast.Duhamel
open NormedSpace MeasureTheory Gevrey
open scoped Matrix.Norms.L2Operator Matrix

section Algebra
variable {A : Type*} [CStarAlgebra A] {N D : A} {x : ℝ}

theorem wave_mul_eigen (he : N * D = (x : ℂ) • D) (t : ℝ) :
    wave N t * D = Complex.exp (Complex.I * t * x) • D := by
  let X := t • (Complex.I • N)
  let c := Complex.I * t * x
  have hx : X * D = c • D := by
    simp only [X, c, smul_mul_assoc, he, ← Complex.coe_smul, smul_smul]
    rw [mul_comm (t : ℂ) Complex.I, mul_assoc]
  have hp (n : ℕ) : X^n * D = c^n • D := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, hx, smul_smul, pow_succ]
  change exp ℝ X * D = Complex.exp c • D
  rw [Complex.exp_eq_exp_ℂ, exp_eq_exp ℝ ℂ, exp_eq_tsum, exp_eq_tsum,
    ← (expSeries_summable' (𝕂 := ℂ) X).tsum_mul_right D,
    ← Summable.tsum_smul_const (expSeries_summable' (𝕂 := ℂ) c)]
  apply tsum_congr
  intro n
  rw [smul_mul_assoc, hp, smul_smul, smul_eq_mul]

theorem response_mul_eigen [Nontrivial A] (hN : IsSelfAdjoint N)
    (he : N * D = (x : ℂ) • D) : response N * D = (f x : ℂ) • D := by
  have hn : Integrable (fun t => ghat t • wave N t) :=
    term_integrable hN hN 0 (fun _ => 0)
  rw [response, add_mul, he, ← integral_mul_const_of_integrable hn]
  simp only [smul_mul_assoc, wave_mul_eigen he, smul_smul]
  rw [integral_smul_const, filter_inversion, ← add_smul, g, Complex.ofReal_sub]
  congr 1
  ring

end Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise inclusion of a real matrix. -/
def incl : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix

theorem incl_apply (Y : Matrix ι ι ℝ) (i j : ι) : incl Y i j = (Y i j : ℂ) := rfl

theorem incl_diagonal (v : ι → ℝ) :
    incl (Matrix.diagonal v) = Matrix.diagonal (fun i => (v i : ℂ)) := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [incl_apply, h]

theorem incl_self {Y : Matrix ι ι ℝ} (h : Yᵀ = Y) :
    IsSelfAdjoint (incl Y) := by
  change (incl Y)ᴴ = incl Y
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply, incl_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrArg (fun Z => Z i j) h)

private theorem diagonal_single (v : ι → ℝ) (j : ι) :
    incl (Matrix.diagonal v) * Matrix.single j j 1 =
      (v j : ℂ) • (Matrix.single j j 1 : Matrix ι ι ℂ) := by
  rw [incl_diagonal]
  apply Matrix.ext
  intro k l
  by_cases h : k = j
  · subst k
    rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  · simp [Matrix.diagonal_mul, Ne.symm h]

theorem response_diagonalizes [Nonempty ι] {Y U : Matrix ι ι ℝ} {v : ι → ℝ}
    (hY : IsSelfAdjoint (incl Y)) (he : Y * U = U * Matrix.diagonal v) :
    response (incl Y) * incl U = incl U * incl (Matrix.diagonal (f ∘ v)) := by
  apply Matrix.ext
  intro i j
  let D : Matrix ι ι ℂ := Matrix.single j j 1
  have hu : incl Y * (incl U * D) = (v j : ℂ) • (incl U * D) := by
    rw [← mul_assoc, ← map_mul, he, map_mul, mul_assoc, diagonal_single, mul_smul_comm]
  have hr : response (incl Y) * incl U * D = incl U * incl (Matrix.diagonal (f ∘ v)) * D := by
    rw [mul_assoc, response_mul_eigen hY hu, mul_assoc, diagonal_single, mul_smul_comm]
    rfl
  simpa only [D, Matrix.mul_single_apply_same, mul_one] using
    congrArg (fun Z => Z i j) hr

theorem response_diagonalization [Nonempty ι] (A : DiagData ι) :
    response (incl A.base) = incl (A.filtered 1) := by
  have hs : IsSelfAdjoint (incl A.base) := by
    apply incl_self
    rw [DiagData.base, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have he : A.base * A.U = A.U * Matrix.diagonal A.d := by
    rw [DiagData.base, mul_assoc, A.gram, mul_one]
  have hd : Gevrey.response 1 ∘ A.d = f ∘ A.d := by
    funext i
    simp [Gevrey.response]
  rw [DiagData.filtered, hd, map_mul, map_mul, ← response_diagonalizes hs he,
    mul_assoc, ← map_mul, A.full, map_one, mul_one]

end Fast.Duhamel
