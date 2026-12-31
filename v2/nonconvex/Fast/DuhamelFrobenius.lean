import Fast.DuhamelSpectral

/-!
# Frobenius estimates and change of scale

The Hilbert-Schmidt norm on endomorphisms is represented by the ℓ² norm
of their columns in any chosen orthonormal basis. This section instantiates
the general ideal-norm estimates and restores the positive cutoff scale.
-/
noncomputable section
namespace Fast.Duhamel
open Finset
open scoped InnerProductSpace

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype ι]
local notation "Op" => (H →L[ℂ] H)

/-- The norm in the target of this map is the Frobenius norm. -/
def columns (e : OrthonormalBasis ι ℂ H) :
    Op →L[ℂ] PiLp 2 (fun _ : ι => H) :=
  LinearMap.toContinuousLinearMap {
    toFun X := WithLp.toLp 2 (fun i => X (e i))
    map_add' := by intro X Y; ext; simp
    map_smul' := by intro c X; ext; simp }

theorem columns_sq (e : OrthonormalBasis ι ℂ H) (X : Op) :
    ‖columns e X‖^2 = ∑ i, ‖X (e i)‖^2 := PiLp.norm_sq_eq_of_L2 .. 

theorem columns_left (e : OrthonormalBasis ι ℂ H) (X Y : Op) :
    ‖columns e (X*Y)‖ ≤ ‖X‖ * ‖columns e Y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [columns_sq, mul_pow, columns_sq, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm (Y (e i))) 2

variable [CompleteSpace H]

theorem columns_star (e : OrthonormalBasis ι ℂ H) (X : Op) :
    ‖columns e (star X)‖ = ‖columns e X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [columns_sq, columns_sq]
  simp_rw [← e.sum_sq_norm_inner_left ((star X) _), ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => e.sum_sq_norm_inner_right _

theorem columns_right (e : OrthonormalBasis ι ℂ H) (X Y : Op) :
    ‖columns e (X*Y)‖ ≤ ‖columns e X‖ * ‖Y‖ := by
  rw [← columns_star e (X*Y), star_mul, mul_comm]
  exact (columns_left e _ _).trans_eq (by rw [norm_star, columns_star, mul_comm])

theorem columns_ideal (e : OrthonormalBasis ι ℂ H) : Ideal (columns e) := by
  intro X Y Z
  exact (columns_right e (X*Y) Z).trans
    (mul_le_mul_of_nonneg_right (columns_left e X Y) (norm_nonneg Z))

theorem op_le_columns (e : OrthonormalBasis ι ℂ H) (X : Op) :
    ‖X‖ ≤ ‖columns e X‖ := by
  apply X.opNorm_le_bound (norm_nonneg _)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← e.sum_sq_norm_inner_right, mul_pow, ← columns_star e X, columns_sq, sum_mul]
  apply sum_le_sum
  intro i _
  rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_left, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

variable [Nontrivial H] {N B Q : H →L[ℂ] H} {a : ℝ}

def scaled (a : ℝ) (N : Op) : Op := a • response (a⁻¹ • N)

omit [Fintype ι] [FiniteDimensional ℂ H] [Nontrivial H] in
theorem self_scaled (hN : IsSelfAdjoint N) (a : ℝ) : IsSelfAdjoint (a⁻¹ • N) :=
  IsSelfAdjoint.smul (show IsSelfAdjoint a⁻¹ from star_trivial _) hN

/-- Global Lipschitz bound in Frobenius norm. -/
theorem scaled_lipschitz (e : OrthonormalBasis ι ℂ H) (ha : 0 < a)
    (hN : IsSelfAdjoint N) (hB : IsSelfAdjoint B) :
    ‖columns e (scaled a (N+B) - scaled a N)‖ ≤ (moment 1 + 1) * ‖columns e B‖ := by
  have ht := lipschitz (columns_ideal e) (self_scaled hN a) (a⁻¹ • B)
    ((self_scaled hN a).add (self_scaled hB a))
  rw [scaled, scaled, smul_add, ← smul_sub, ← Complex.coe_smul, map_smul,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  refine (mul_le_mul_of_nonneg_left ht ha.le).trans_eq ?_
  rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  field_simp

/-- Frobenius quadratic Taylor error at any positive scale. -/
theorem scaled_quadratic (e : OrthonormalBasis ι ℂ H) (ha : 0 < a)
    (hN : IsSelfAdjoint N) (hB : IsSelfAdjoint B) :
    ‖columns e (scaled a (N+B) - scaled a N - linear (self_scaled hN a) B)‖ ≤
      moment 2 * ‖columns e B‖^2 / a := by
  have ht := quadratic (columns_ideal e) (self_scaled hN a) (a⁻¹ • B)
    ((self_scaled hN a).add (self_scaled hB a))
  have eq : linear (self_scaled hN a) B =
      a • linear (self_scaled hN a) (a⁻¹ • B) := by
    rw [← Complex.coe_smul a⁻¹ B, map_smul, Complex.coe_smul, smul_inv_smul₀ ha.ne']
  rw [scaled, scaled, smul_add, eq, ← smul_sub, ← smul_sub, ← Complex.coe_smul a, map_smul,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  refine (mul_le_mul_of_nonneg_left ht ha.le).trans ?_
  rw [← Complex.coe_smul a⁻¹, map_smul, norm_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (op_le_columns e B)
      (by positivity : 0 ≤ a⁻¹)) (by positivity)) (moment_nonneg _)) ha.le).trans_eq ?_
  field_simp

/-- The derivative only sees the block incident to the retained subspace. -/
theorem scaled_projected (e : OrthonormalBasis ι ℂ H)
    (hN : IsSelfAdjoint N) (hq : Discard (a⁻¹ • N) Q) (hB : IsSelfAdjoint B) :
    ‖columns e (linear (self_scaled hN a) B)‖ ≤
      (moment 1 + 1) * ‖columns e (B - Q*B*Q)‖ :=
  projected (columns_ideal e) (self_scaled hN a) hq hB

end Fast.Duhamel
