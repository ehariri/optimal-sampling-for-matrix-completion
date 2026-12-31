import Fast.NumericsCore

/-!
# Scalar accuracy and the two-sided projected core

The eigenvalue comparisons are proved in mixed orthonormal bases.
The perturbation in the scalar routine is multiplied by C B_R, which
is a contraction, even for a core of arbitrarily large norm.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery
noncomputable section
namespace Fast.Numerics

variable {n q l k : ℕ} {C H : Sq n} {ζ κ : ℝ}

theorem norm_of_columns {E : Sq n} {a : ℝ} (ha : 0 ≤ a)
    (V : OrthonormalBasis (Fin n) ℝ (Row n))
    (he : ∀ i, ‖E (V i)‖ ≤ a) : ‖E‖ ≤ Real.sqrt n * a := by
  rw [← adjoint.norm_map E]
  apply opNorm_le_bound _ (by positivity)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [← V.sum_sq_norm_inner_right, mul_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h (i : Fin n) : ‖⟪V i, (E†) x⟫‖^2 ≤ (a * ‖x‖)^2 := by
    rw [adjoint_inner_right]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (he i) (norm_nonneg _))) 2
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

/-- The exact and approximated functional calculus in the respective
eigenbases. The scalar Lipschitz bound is needed only on the two finite
spectra. -/
structure Scalar (g : Screen C q ζ) (κ : ℝ) where
  K : Sq n
  computed : Sq n
  U : OrthonormalBasis (Fin n) ℝ (Row n)
  V : OrthonormalBasis (Fin n) ℝ (Row n)
  μ : Fin n → ℝ
  ν : Fin n → ℝ
  f : ℝ → ℝ
  values : Fin n → ℝ
  lip_nonneg : 0 ≤ κ
  left : ∀ i, (g.B†) (U i) = μ i • U i
  left_filter : ∀ i, (K†) (U i) = f (μ i) • U i
  right : ∀ j, g.A (V j) = ν j • V j
  right_filter : ∀ j, computed (V j) = values j • V j
  scalar : ∀ j, |f (ν j) - values j| ≤ ζ
  lip : ∀ i j, |f (μ i) - f (ν j)| ≤ κ * |μ i - ν j|

namespace Scalar
variable {g : Screen C q ζ} (d : Scalar g κ)

theorem mixed (j : Fin n) :
    ‖d.K (d.V j) - d.f (d.ν j) • d.V j‖ ≤ κ * ‖(g.B - g.A) (d.V j)‖ := by
  have hκ := d.lip_nonneg
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← d.U.sum_sq_norm_inner_right, ← d.U.sum_sq_norm_inner_right
    ((g.B - g.A) (d.V j)), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [sub_apply, inner_sub_right, inner_sub_right, ← adjoint_inner_left d.K,
    ← adjoint_inner_left g.B, d.left_filter, d.left, d.right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, ← sub_mul, ← sub_mul, norm_mul, norm_mul,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (d.lip i j) (abs_nonneg _)

theorem approximation : ‖d.K - d.computed‖ ≤ Real.sqrt n * (κ * ζ + ζ) := by
  have hκ := d.lip_nonneg
  have hζ := (_root_.norm_nonneg _).trans g.jacobi
  apply norm_of_columns (by positivity) d.V
  intro j
  have he := (g.B-g.A).le_of_opNorm_le g.jacobi (d.V j)
  rw [d.V.norm_eq_one, mul_one] at he
  have hs : ‖d.f (d.ν j) • d.V j - d.values j • d.V j‖ ≤ ζ := by
    rw [← sub_smul, norm_smul, d.V.norm_eq_one, mul_one, Real.norm_eq_abs]
    exact d.scalar j
  rw [sub_apply, d.right_filter, ← sub_add_sub_cancel _ (d.f (d.ν j) • d.V j)]
  exact (norm_add_le _ _).trans (add_le_add
    ((d.mixed j).trans (mul_le_mul_of_nonneg_left he hκ)) hs)

def raw : Sq n := C - (C.comp g.B).comp d.computed

theorem raw_error (hH : H = C - (C.comp g.B).comp d.K) :
    ‖d.raw - H‖ ≤ 1 / 2 * (Real.sqrt n * (κ * ζ + ζ)) := by
  rw [raw, hH, sub_sub_sub_cancel_left, ← comp_sub]
  exact (opNorm_comp_le _ _).trans
    (mul_le_mul g.damping d.approximation (norm_nonneg _) (by norm_num))

end Scalar

/-- A core with the QR supports of C Q_R and Cᵀ Q_L. The two widths are
not required to coincide. H denotes the ideal cutoff response at C. -/
structure Core (C H : Sq n) (ζ κ : ℝ) where
  l : ℕ
  r : ℕ
  l' : ℕ
  r' : ℕ
  L : Block n l
  R : Block n r
  rightGram : Screen C r' ζ
  leftGram : Screen (C†) l' ζ
  leftSupport : rightGram.Support L
  rightSupport : leftGram.Support R
  leftActive : rightGram.Active H
  rightActive : leftGram.Active (H†)
  scalar : Scalar rightGram κ
  exactFilter : H = C - (C.comp rightGram.B).comp scalar.K

namespace Core
variable (d : Core C H ζ κ)

def out : Sq n := (onto d.L).comp (d.scalar.raw.comp (onto d.R))

theorem accuracy (hζ : ζ ≤ 1/200) :
    ‖d.out - H‖ ≤ 1/2 * (Real.sqrt n * (κ * ζ + ζ)) + 80 * ζ := by
  have h₁ := d.rightGram.capture hζ d.leftSupport d.leftActive
  have h₂ := d.leftGram.capture hζ d.rightSupport d.rightActive
  rw [← adjoint.norm_map ((off d.R).comp (H†)), adjoint_comp, adjoint_adjoint,
    off_adjoint] at h₂
  have heq : d.out - H =
      (onto d.L).comp ((d.scalar.raw - H).comp (onto d.R)) -
      (onto d.L).comp (H.comp (off d.R)) - (off d.L).comp H := by
    simp only [out, off, sub_comp, comp_sub, id_comp, comp_id]
    abel
  have ha : ‖(onto d.L).comp ((d.scalar.raw - H).comp (onto d.R))‖ ≤
      1/2 * (Real.sqrt n * (κ * ζ + ζ)) :=
    (left_bound d.leftSupport.iso.proj _).trans
      ((right_bound d.rightSupport.iso.proj _).trans (d.scalar.raw_error d.exactFilter))
  rw [heq]
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add ha ((left_bound d.leftSupport.iso.proj _).trans h₂)))
    h₁).trans_eq (by ring))

theorem leakage (m : Middle C k) (hζ : ζ ≤ 1/200) :
    ‖(off m.U).comp d.L‖ ≤ 23*ζ ∧ ‖(off m.V).comp d.R‖ ≤ 23*ζ :=
  ⟨d.rightGram.support_leak m hζ d.leftSupport,
   d.leftGram.support_leak m.transpose hζ d.rightSupport⟩

end Core
end Fast.Numerics
