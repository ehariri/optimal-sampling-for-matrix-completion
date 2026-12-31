import Fast.NumericsOccupied
import Fast.GevreyArithmetic

/-!
# Constructing the two inverse-Gram screens

A computed orthonormal basis is used only through its off-diagonal energy.
The proof constructs the retained frame and the scalar approximation from
the actual diagonal entries in that basis. The exact eigenbasis is an
analysis device.
-/

open scoped RealInnerProductSpace InnerProduct Matrix
open ContinuousLinearMap Fast.Recovery Fast.Isometry
noncomputable section
namespace Fast.Numerics

variable {n r q c : ℕ} {C B : Sq n} {ζ κ : ℝ}

theorem Scalar.functional {g : Screen C q ζ} (s : Scalar g κ) (x : Row n) (a : ℝ)
    (h : g.B x = a • x) : s.K x = s.f a • x := by
  apply s.U.repr.injective
  ext i
  have he : s.μ i * ⟪s.U i,x⟫ = a * ⟪s.U i,x⟫ := by
    rw [← real_inner_smul_left, ← s.left, adjoint_inner_left, h, real_inner_smul_right]
  rw [s.U.repr_apply_apply, s.U.repr_apply_apply, ← adjoint_inner_left s.K,
    s.left_filter, real_inner_smul_left, real_inner_smul_right]
  by_cases hz : ⟪s.U i,x⟫ = 0
  · rw [hz, mul_zero, mul_zero]
  · rw [mul_right_cancel₀ hz he]

/-- The squared Frobenius norm of the off-diagonal part in basis V. -/
def offEnergy (B : Sq n) (V : OrthonormalBasis (Fin n) ℝ (Row n)) :=
  ∑ j, ∑ i, if i = j then (0:ℝ) else ‖⟪V i,B (V j)⟫‖^2

/-- Inverse and Jacobi output data, prior to any thresholding. -/
structure Jacobi (C : Sq n) (ζ : ℝ) where
  B : Sq n
  inverse : B + (C†).comp (C.comp B) = ContinuousLinearMap.id ℝ (Row n)
  V : OrthonormalBasis (Fin n) ℝ (Row n)
  accuracy : offEnergy B V ≤ ζ^2
  nonnegative : 0 ≤ ζ

abbrev ONB (n : ℕ) := OrthonormalBasis (Fin n) ℝ (Row n)

def unitaryBasis (V : ONB n) : Sq n :=
  V.repr.symm.toLinearIsometry.toContinuousLinearMap

theorem unitaryBasis_ortho (V : ONB n) : Ortho (unitaryBasis V) :=
  V.repr.symm.norm_map

theorem unitaryBasis_adjoint (V : ONB n) (x : Row n) :
    ((unitaryBasis V)†) x = V.repr x := by
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left]
  change ⟪x, V.repr.symm y⟫ = ⟪V.repr x, y⟫
  rw [← V.repr.inner_map_map x, V.repr.apply_symm_apply]

def basisOp (V : ONB n) (d : Fin n → ℝ) : Sq n :=
  (unitaryBasis V).comp ((Isometry.frame (Matrix.diagonal d)).comp ((unitaryBasis V)†))

theorem basisOp_coord (V : ONB n) (d : Fin n → ℝ) (x : Row n) (i : Fin n) :
    V.repr (basisOp V d x) i = d i * V.repr x i := by
  rw [basisOp, comp_apply, comp_apply, unitaryBasis_adjoint]
  change V.repr (V.repr.symm _) i = _
  rw [V.repr.apply_symm_apply, diagonal_frame]

theorem basisOp_eigen (V : ONB n) (d : Fin n → ℝ) (i : Fin n) :
    basisOp V d (V i) = d i • V i := by
  apply V.repr.injective
  ext j
  rw [basisOp_coord, map_smul, V.repr_self]
  by_cases h : j = i
  · subst j; rfl
  · simp [EuclideanSpace.single_apply, h]

theorem basisOp_symmetric (V : ONB n) (d : Fin n → ℝ) :
    (basisOp V d)† = basisOp V d := by
  rw [basisOp, adjoint_comp, adjoint_comp, adjoint_adjoint, ← transpose_frame,
    Matrix.diagonal_transpose, comp_assoc]

def basisPart (V : ONB n) (t : Finset (Fin n)) : Block n t.card :=
  (unitaryBasis V).comp ((chooseRows t)†)

theorem basisPart_ortho (V : ONB n) (t : Finset (Fin n)) : Ortho (basisPart V t) := by
  intro x
  rw [basisPart, comp_apply, unitaryBasis_ortho V, chooseRows_ortho t]

theorem basisPart_coord (V : ONB n) (t : Finset (Fin n)) (x : Row t.card) :
    V.repr (basisPart V t x) = ((chooseRows t)†) x :=
  V.repr.apply_symm_apply _

theorem offBasis_coord (V : ONB n) (t : Finset (Fin n)) (x : Row n) (i : Fin n) :
    V.repr (off (basisPart V t) x) i = if i ∈ t then 0 else V.repr x i := by
  have h : (basisPart V t)† = (chooseRows t).comp ((unitaryBasis V)†) := by
    rw [basisPart, adjoint_comp, adjoint_adjoint]
  rw [off, sub_apply, id_apply, map_sub, PiLp.sub_apply, onto, comp_apply,
    h, comp_apply, unitaryBasis_adjoint, basisPart_coord]
  split
  next hi =>
    have hi' : i ∈ Set.range (t.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    obtain ⟨j,rfl⟩ := hi'
    rw [chooseRows_selected, chooseRows_apply, sub_self]
  next hi => rw [chooseRows_outside _ _ hi, sub_zero]

theorem basisPart_retained (V : ONB n) (t : Finset (Fin n)) (d : Fin n → ℝ) :
    (basisOp V d).comp (basisPart V t) = (basisPart V t).comp
      (Isometry.frame (Matrix.diagonal (d ∘ t.orderEmbOfFin rfl))) := by
  apply ContinuousLinearMap.ext
  intro x
  apply V.repr.injective
  ext i
  rw [comp_apply, comp_apply, basisOp_coord, basisPart_coord, basisPart_coord]
  by_cases hi : i ∈ t
  · have hi' : i ∈ Set.range (t.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    obtain ⟨j,rfl⟩ := hi'
    rw [chooseRows_selected, chooseRows_selected, diagonal_frame]
    rfl
  · rw [chooseRows_outside _ _ hi, chooseRows_outside _ _ hi, mul_zero]

theorem basisPart_dropped (V : ONB n) (t : Finset (Fin n)) (d : Fin n → ℝ)
    (hd : ∀ i, i ∉ t → 4/5 ≤ d i) (x : Row n) :
    4/5 * ‖off (basisPart V t) x‖ ≤ ‖off (basisPart V t) (basisOp V d x)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← V.repr.norm_map (off _ x), ← V.repr.norm_map (off _ _), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [offBasis_coord, offBasis_coord, basisOp_coord, ← mul_pow]
  by_cases hi : i ∈ t
  · simp [hi]
  · simp only [if_neg hi, norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      ((hd i hi).trans ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm)) (norm_nonneg _)) 2

theorem diagonal_bound {d : Fin r → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, |d i| ≤ a) : ‖Isometry.frame (Matrix.diagonal d)‖ ≤ a := by
  apply opNorm_le_bound _ ha
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [diagonal_frame, norm_mul, Real.norm_eq_abs (d i), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)) 2

/-- Frobenius to operator norm in a specified basis, without an additional
dimension factor. -/
theorem columns_sq_bound (V : ONB n) (hζ : 0 ≤ ζ)
    (hh : ∑ j, ‖B (V j)‖^2 ≤ ζ^2) : ‖B‖ ≤ ζ := by
  rw [← adjoint.norm_map B]
  apply opNorm_le_bound _ hζ
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [← V.sum_sq_norm_inner_right, mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [adjoint_inner_right, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

namespace Jacobi
variable (j : Jacobi C ζ)

def d (i : Fin n) := ⟪j.V i, j.B (j.V i)⟫
def kept := Finset.univ.filter fun i => j.d i ≤ 4/5

theorem norm_error : ‖j.B - basisOp j.V j.d‖ ≤ ζ := by
  apply columns_sq_bound j.V j.nonnegative
  refine le_trans ?_ j.accuracy
  unfold offEnergy
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← j.V.sum_sq_norm_inner_right]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sub_apply, basisOp_eigen, inner_sub_right, real_inner_smul_right,
    orthonormal_iff_ite.mp j.V.orthonormal i k]
  split
  next h => subst i; simp [d]
  next _ => simp

theorem equation (x : Row n) : j.B x + (C†) (C (j.B x)) = x :=
  congrArg (fun T : Sq n => T x) j.inverse

theorem positive (i : Fin n) : 0 ≤ j.d i := by
  unfold d
  conv => rhs; lhs; rw [← j.equation (j.V i)]
  rw [inner_add_left, adjoint_inner_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  positivity

theorem symmetric : j.B† = j.B := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left]
  conv => lhs; lhs; rw [← j.equation x]
  conv => rhs; rhs; rw [← j.equation y]
  rw [inner_add_left, inner_add_right, adjoint_inner_left, adjoint_inner_right]

def screen : Screen C j.kept.card ζ where
  B := j.B
  A := basisOp j.V j.d
  Q := basisPart j.V j.kept
  T := Isometry.frame (Matrix.diagonal (j.d ∘ j.kept.orderEmbOfFin rfl))
  inverse := j.inverse
  jacobi := j.norm_error
  iso := basisPart_ortho _ _
  retained := basisPart_retained _ _ _
  keep := by
    apply diagonal_bound (by norm_num)
    intro i
    rw [Function.comp_apply, abs_of_nonneg (j.positive _)]
    exact (Finset.mem_filter.mp (j.kept.orderEmbOfFin_mem rfl i)).2
  drop := basisPart_dropped _ _ _ fun i hi => le_of_not_gt fun he =>
    hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.le⟩)

end Jacobi

def coreLip : ℝ := Classical.choose Gevrey.core_lipschitz

theorem coreLip_spec : 0 ≤ coreLip ∧
    ∀ x y, |Gevrey.core x - Gevrey.core y| ≤ coreLip * |x-y| :=
  Classical.choose_spec Gevrey.core_lipschitz

namespace Jacobi
variable (j : Jacobi C (1/(n:ℝ)^100))

theorem isSymmetric : j.B.toLinearMap.IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp j.symmetric

/-- The finite computation uses only the computed basis and the approximate
scalar values. -/
def multiplier (c : ℕ) : Sq n := basisOp j.V (Gevrey.approxCore c ∘ j.d)

/-- The exact eigenbasis occurs only on the proof side of the scalar estimate. -/
def scalar (hn : 2 ≤ n) (hc : n ≤ 2^c) : Scalar j.screen coreLip := by
  have hd : Module.finrank ℝ (Row n) = n := by simp [Row, Fast.Transport.Vec]
  let U := j.isSymmetric.eigenvectorBasis hd
  let μ := j.isSymmetric.eigenvalues hd
  refine {
    K := basisOp U (Gevrey.core ∘ μ)
    computed := j.multiplier c
    U := U
    V := j.V
    μ := μ
    ν := j.d
    f := Gevrey.core
    values := Gevrey.approxCore c ∘ j.d
    lip_nonneg := coreLip_spec.1
    left := ?_
    left_filter := ?_
    right := basisOp_eigen j.V j.d
    right_filter := basisOp_eigen j.V _
    scalar := ?_
    lip := fun i k => coreLip_spec.2 _ _ }
  · intro i
    change (j.B†) (U i) = μ i • U i
    rw [j.symmetric]
    exact j.isSymmetric.apply_eigenvectorBasis hd i
  · intro i
    rw [basisOp_symmetric]
    exact basisOp_eigen U (Gevrey.core ∘ μ) i
  · intro i
    exact (Gevrey.approxCore_error c (n := (n:ℝ)) (by exact_mod_cast hn)
      (by exact_mod_cast hc) (j.d i)).trans_eq (one_div _).symm

theorem scalar_raw (hn : 2 ≤ n) (hc : n ≤ 2^c) :
    (j.scalar hn hc).raw = C - (C.comp j.B).comp (j.multiplier c) := rfl

theorem scalar_exact (hn : 2 ≤ n) (hc : n ≤ 2^c) : (j.scalar hn hc).f = Gevrey.core := rfl

end Jacobi

end Fast.Numerics
