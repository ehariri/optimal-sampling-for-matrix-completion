import Fast.ComputeTrace
import Fast.NumericsProcedure

/-!
# Two compressed traces from the powered data

The projected operator has left support in the joint powered frame U.
Its right support is obtained by a thin QR of Y† U. The two inverse
normal equations and rotation schedules consequently have at most
twice the target width. The construction is total, including on a
zero input or on a rank-deficient sketch.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery
noncomputable section
namespace Fast.Numerics

variable {n r k q c : ℕ} {g : Gaussian.Draw n r} {Y : Sq n}

theorem Thin.width_le {V : Submodule ℝ (Row n)} (d : Thin V) : d.width ≤ n := by
  rw [d.width_eq]
  simpa only [Row,Fast.Transport.Vec,finrank_euclideanSpace_fin] using V.finrank_le

theorem Thin.qr_width (T : Block n q) : (Thin.qr T).width ≤ q := by
  rw [Thin.width_eq]
  simpa [Row,Fast.Transport.Vec] using T.toLinearMap.finrank_range_le

namespace Computation

/-- Canonical QR of the two powered blocks in start order. -/
def initialQR (s : State n r) (Y : Sq n) (c : ℕ) (g : Gaussian.Draw n r) :
    Thin (sketchSpace s Y c g) :=
  Thin.qrJoint (powered Y c (Gaussian.block g)) (powered Y c s.W)

theorem left_compressed {U : Block n q} (hU : Ortho U) (Y : Sq n) :
    (off U).comp ((((onto U).comp Y)†)†) = 0 := by
  rw [adjoint_adjoint,onto,← comp_assoc,← comp_assoc,hU.exact,zero_comp,zero_comp]

theorem right_compressed (U : Block n q) (Y : Sq n) :
    (off (Thin.qr ((Y†).comp U)).Q).comp (((onto U).comp Y)†) = 0 := by
  let d := Thin.qr ((Y†).comp U)
  have he : (off d.Q).comp ((Y†).comp U) = 0 := d.kill le_rfl
  rw [adjoint_comp,onto_adjoint,onto,← comp_assoc (Y†),← comp_assoc,he,zero_comp]

/-- Total deterministic computation for the specified starting block.
Only QR on the supplied columns, two small inverses, and Jacobi
rotations enter this choice of witnesses. -/
def algorithm (s : State n r) (Y : Sq n) (c : ℕ) (g : Gaussian.Draw n r) :
    Computation s Y c g :=
  let u := initialQR s Y c g
  let v := Thin.qr ((Y†).comp u.Q)
  let C := (onto u.Q).comp Y
  let hw := sketch_width u
  { basis := u
    right := Pivot.fromBlock C (2*r) c v.Q v.iso (right_compressed u.Q Y)
      v.width_le ((Thin.qr_width _).trans hw)
    left := Pivot.fromBlock (C†) (2*r) c u.Q u.iso (left_compressed u.iso Y)
      u.width_le hw }

end Computation
end Fast.Numerics

