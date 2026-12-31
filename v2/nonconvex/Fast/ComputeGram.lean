import Fast.NumericsPivot

/-!
# Inversion in the active space

If the row space of C is contained in the columns of an orthonormal
frame W, the only inverse taken is the width-by-width Gram inverse of
C W, regularized by the identity. The ambient formula acts as the
identity on the orthogonal complement.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery
noncomputable section
namespace Fast.Numerics.Pivot

variable {n q : ℕ} {C : Sq n} {W : Block n q}

/-- Rectangular normal equation. -/
def normal (T : Block n q) := ContinuousLinearMap.id ℝ (Row q) + (T†).comp T

theorem normal_injective (T : Block n q) : Function.Injective (normal T).toLinearMap := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  change x + (T†) (T x) = 0 at hx
  have he := congrArg (fun z : Row q => ⟪z,x⟫) hx
  dsimp only at he
  rw [inner_add_left,adjoint_inner_left,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,inner_zero_left] at he
  exact norm_eq_zero.mp (by nlinarith only [he,sq_nonneg ‖T x‖])

def normalEquiv (T : Block n q) : Row q ≃ₗ[ℝ] Row q :=
  LinearEquiv.ofBijective (normal T).toLinearMap
    ⟨normal_injective T, LinearMap.surjective_of_injective (normal_injective T)⟩

def smallInverse (T : Block n q) := (normalEquiv T).symm.toLinearMap.toContinuousLinearMap

theorem small_equation (T : Block n q) (x : Row q) :
    smallInverse T x + (T†) (T (smallInverse T x)) = x :=
  (normalEquiv T).apply_symm_apply x

def compressed (C : Sq n) (W : Block n q) : Sq n :=
  off W + (W.comp (smallInverse (C.comp W))).comp (W†)

theorem gram_fixed (x : Row n) (hx : (W†) x = 0) :
    compressed C W x = x := by
  simp [compressed,off,onto,hx]

theorem gram_inverse (hk : (off W).comp (C†) = 0) :
    compressed C W + (C†).comp (C.comp (compressed C W)) =
      ContinuousLinearMap.id ℝ (Row n) := by
  have hl : C.comp (off W) = 0 := by
    have he := congrArg (fun A : Sq n => A†) hk
    simpa only [adjoint_comp,off_adjoint,adjoint_adjoint,map_zero] using he
  have hr (y : Row n) : W ((W†) ((C†) y)) = (C†) y := by
    have he : (C†) y - W ((W†) ((C†) y)) = 0 :=
      congrArg (fun A : Sq n => A y) hk
    exact (sub_eq_zero.mp he).symm
  apply ContinuousLinearMap.ext
  intro x
  have he := congrArg W (small_equation (C.comp W) ((W†) x))
  simp only [adjoint_comp,comp_apply,map_add,hr] at he
  have hz : C (off W x) = 0 := congrArg (fun A : Sq n => A x) hl
  simp only [compressed,add_apply,comp_apply,map_add,hz,zero_add,id_apply,add_assoc,he]
  exact sub_add_cancel x (W ((W†) x))

theorem gram_symmetric (hk : (off W).comp (C†) = 0) :
    (compressed C W)† = compressed C W := by
  have equation (x : Row n) :
      compressed C W x + (C†) (C (compressed C W x)) = x :=
    congrArg (fun A : Sq n => A x) (gram_inverse hk)
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left]
  conv => lhs; lhs; rw [← equation x]
  conv => rhs; rhs; rw [← equation y]
  rw [inner_add_left,inner_add_right,adjoint_inner_left,adjoint_inner_right]

end Fast.Numerics.Pivot

