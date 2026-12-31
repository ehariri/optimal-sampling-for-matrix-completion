import Fast.RectQRSupport

/-!
# Small systems for a rectangular core

The normal equations and the active part of a Jacobi trace use only
inner products in the physical subspace. These statements work for
general isometries, including the two successive compressions into
the true row and column coordinates and the thin factors.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Numerics
noncomputable section
namespace Fast.RectCore

variable {N m n q r : ℕ} {C : Sq N} {W : Block N q} {U : Block N m}

theorem compressed_apply (ho : Ortho W) (x : Row q) :
    Pivot.compressed C W (W x) = W (Pivot.smallInverse (C.comp W) x) := by
  rw [Pivot.compressed, add_apply, ← comp_apply (off W), ho.exact, zero_apply, zero_add,
    comp_apply, ← comp_apply (W†), ho.gram, id_apply, comp_apply]

theorem small_inverse (hu : Ortho U) (D : Block m q) :
    Pivot.smallInverse (U.comp D) = Pivot.smallInverse D := by
  apply ContinuousLinearMap.ext
  intro x
  have he : Pivot.normal (U.comp D) = Pivot.normal D := by
    rw [Pivot.normal, adjoint_comp, comp_assoc, ← comp_assoc (U†), hu.gram, id_comp, Pivot.normal]
  apply Pivot.normal_injective D
  change Pivot.normal D (Pivot.smallInverse (U.comp D) x) =
    Pivot.normal D (Pivot.smallInverse D x)
  conv_lhs => rw [← he]
  exact (Pivot.small_equation (U.comp D) x).trans (Pivot.small_equation D x).symm

theorem inverse_intertwine (hu : Ortho U) (hw : Ortho W)
    {D : Block m q} (hd : C.comp W = U.comp D) (x : Row q) :
    Pivot.compressed C W (W x) = W (Pivot.smallInverse D x) := by
  rw [compressed_apply hw, hd, small_inverse hu]

end Fast.RectCore
