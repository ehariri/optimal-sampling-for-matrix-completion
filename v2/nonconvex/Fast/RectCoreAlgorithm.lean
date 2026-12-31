import Fast.RectCoreFinish

/-!
# Exact simulation by a rectangular spectral update

For every admissible dimension, state and fresh draw, restricting the
ambient pair gives the same two factors as the physical update. This
includes ties, dependent columns, empty supports and both outcomes of
the width test. No spectral success event is required.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Numerics Fast.Rect Fast.RectQR
noncomputable section
namespace Fast.RectCore

variable {N m n q l r c : ℕ} {u : Fin m ↪ Fin N} {v : Fin n ↪ Fin N} {Y : Sq N}

def initialRecord (r c : ℕ) (a : ℝ) (Y : Sq N) (U : Factor N) : Record N N :=
  finishRecord r c a Y U (factor (Thin.qr ((Y†).comp U.2)).Q)

theorem record_lift (hy : RectTrajectory.OnMatrix u v Y) (r c : ℕ) (a : ℝ)
    (U : Block m l) :
    initialRecord r c a Y (factor ((embed u).comp U)) =
      liftRecord u v (record (finish r c a U (second (physical u v Y) U).Q
        (matrix U (physical u v Y) (second (physical u v Y) U).Q))) := by
  have hr : rows u ((embed u).comp U) = U := by
    rw [rows, ← comp_assoc, (embed_ortho u).gram, id_comp]
  have he := second_eq hy ((embed u).comp U)
  rw [hr] at he
  refine Eq.trans (congrArg (finishRecord r c a Y (factor ((embed u).comp U))) he) ?_
  exact finish_lift u v r c a Y U _

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
theorem active_pair (s : State N r) (Y : Sq N) (g : Gaussian.Draw N r) (h : Setup N r c) :
    let d := Computation.algorithm s Y c g
    let U := Computation.initialQR s Y c g
    let V := Thin.qr ((Y†).comp U.Q)
    let D := matrix U.Q Y V.Q
    let t := Pivot.count (2*r) c
    Active d.C U.Q V.Q D (d.jr h) t ∧ Active (d.C†) V.Q U.Q (D†) (d.jl h) t := by
  let U := Computation.initialQR s Y c g
  let V := Thin.qr ((Y†).comp U.Q)
  have hb : 1 ≤ 2*r := by have := h.positive; omega
  have hn : 1 ≤ N := by have := h.dimension; omega
  have hu := sketch_width U
  have hv := (Thin.qr_width ((Y†).comp U.Q)).trans hu
  have hm : (off V.Q).comp ((Y†).comp U.Q) = 0 := V.kill le_rfl
  exact ⟨trace_active U.iso V.iso (Computation.right_compressed U.Q Y)
    (compression_forward U.Q Y V.Q) V.width_le hv hb hn h.powers,
    trace_active V.iso U.iso (Computation.left_compressed U.iso Y)
      (compression_backward U.iso hm) U.width_le hu hb hn h.powers⟩

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
theorem algorithm_record (s : State N r) (Y : Sq N) (g : Gaussian.Draw N r)
    (h : Setup N r c) (a : ℝ) :
    ambient (Trajectory.Pair.next (Computation.algorithm s Y c g) h a) =
      initialRecord r c a Y (factor (Computation.initialQR s Y c g).Q) := by
  have hp := active_pair s Y g h
  exact (ambient_next _ h a).trans (emit_eq hp.1.basis hp.2.basis (hp.1.raw c))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 600000 in
/-- The spectral update of the two physical factors. The right side
uses only a rectangular input, a draw with n rows, and the old
right frame with n rows. -/
theorem step_eq (hy : RectTrajectory.OnMatrix u v Y) (s : State N r)
    (g : Gaussian.Draw N r) (h : Setup N r c) (a : ℝ) :
    RectCost.restrict (hy.next (Computation.algorithm s Y c g) h a) =
      step c a (physical u v Y) (rows v (Gaussian.block g)) (rows v s.W) := by
  apply record_inj
  apply liftRecord_inj u v
  exact (lift_restrict _).trans ((algorithm_record s Y g h a).trans
    ((congrArg (initialRecord r c a Y) (first_eq hy s g c)).trans
      (record_lift hy r c a _)))

end Fast.RectCore
