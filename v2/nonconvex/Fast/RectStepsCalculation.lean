import Fast.RectStepsDraw
import Fast.RectStepsSupport
import Fast.RectCoreAlgorithm

/-!
# Equality of the spectral computations

The draw occurs in the *type* of the numerical trace as well as in
the arguments to the power method. We transport the proof of the
sketch range and leave its width, columns, and the two pivot traces
unchanged. Equality of the powered blocks identifies this transported
trace with the actual trace for the second draw. In particular the two
stored pairs are identical even in the presence of ties.
-/

open Fast.Recovery Fast.Numerics Fast.Trajectory Fast.Rect ContinuousLinearMap
open Fast.Gaussian (Draw Seed block)
open scoped InnerProduct
noncomputable section
namespace Fast.RectTrajectory

variable {N a b r c q : ℕ} {u : Fin a ↪ Fin N} {v : Fin b ↪ Fin N}
    {s : State N r} {g g' : Draw N r} {Y : Sq N}

private def moveThin {V V' : Submodule ℝ (Row N)} (he : V = V') (d : Thin V) : Thin V' :=
  ⟨d.width,d.Q,d.iso,d.range.trans he⟩

private theorem moveQR {A A' : Block N r} (h : A = A') (B : Block N q) :
    moveThin (congrArg (fun T => joint T B) h) (Thin.qrJoint A B) = Thin.qrJoint A' B := by
  subst A'
  rfl

/-- A change of the phantom draw index. The numerical values are copied. -/
def reindex (he : sketchSpace s Y c g = sketchSpace s Y c g')
    (d : Computation s Y c g) : Computation s Y c g' := by
  let A : Thin (sketchSpace s Y c g') :=
    ⟨d.basis.width,d.basis.Q,d.basis.iso,d.basis.range.trans he⟩
  exact ⟨A, d.right, d.left⟩

/-- Isolate the part of the deterministic algorithm following thin QR. -/
private def finish (d : Thin (sketchSpace s Y c g)) : Computation s Y c g :=
  let w := Thin.qr ((Y†).comp d.Q)
  let C := (onto d.Q).comp Y
  let hw := sketch_width d
  { basis := d
    right := Pivot.fromBlock C (2*r) c w.Q w.iso (Computation.right_compressed d.Q Y)
      w.width_le ((Thin.qr_width _).trans hw)
    left := Pivot.fromBlock (C†) (2*r) c d.Q d.iso (Computation.left_compressed d.iso Y)
      d.width_le hw }

private theorem reindex_finish (he : sketchSpace s Y c g = sketchSpace s Y c g')
    (d : Thin (sketchSpace s Y c g)) :
    reindex he (finish d) = finish (s := s) (Y := Y) (c := c) (g := g') (moveThin he d) := by
  cases d
  rfl

theorem reindex_algorithm (s : State N r)
    (he : powered Y c (block g) = powered Y c (block g')) :
    reindex (congrArg (fun A => joint A (powered Y c s.W)) he)
        (Computation.algorithm s Y c g) = Computation.algorithm s Y c g' := by
  refine (reindex_finish (s := s) (Y := Y) (c := c) (g := g) (g' := g')
    (congrArg (fun A => joint A (powered Y c s.W)) he) (Computation.initialQR s Y c g)).trans ?_
  exact congrArg (finish (s := s) (Y := Y) (c := c) (g := g')) (moveQR he (powered Y c s.W))

/-- A packed record determines the stored pair, since its two remaining
fields are proofs of orthogonality and a width bound. -/
theorem ambient_injective :
    Function.Injective (RectCore.ambient (N := N) (r := r)) := by
  rintro ⟨k,L,W,hW,hk⟩ ⟨j,M,V,hV,hj⟩ h
  have he : k = j := congrArg Sigma.fst h
  subst j
  have hp : (L,W) = (M,V) := eq_of_heq (Sigma.mk.inj h).2
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
  rfl

theorem restrict_injective {z w : Pair N r} (hz : OnPair u v z) (hw : OnPair u v w)
    (e : RectCost.restrict hz = RectCost.restrict hw) : z = w := by
  apply ambient_injective
  rw [← RectCore.lift_restrict hz,← RectCore.lift_restrict hw,e]

/-- Adjoining any auxiliary coordinates to the Gaussian draw has no
effect on the factors, including the retained right frame. -/
theorem OnMatrix.next_eq (hy : OnMatrix u v Y) (s : State N r) (h : Setup N r c) (t : ℝ)
    (hg : ∀ j i, g j (v i) = g' j (v i)) :
    Pair.next (choices N r c s Y g) h t = Pair.next (choices N r c s Y g') h t := by
  have hgg : (fun j i => g j (v i)) = fun j i => g' j (v i) := funext fun j => funext (hg j)
  have hb : RectCore.rows v (block g) = RectCore.rows v (block g') := by
    rw [RectCore.rows,RectCore.rows,restrict_block,restrict_block,hgg]
  have he := congrArg (fun G => RectCore.step c t (RectCore.physical u v Y) G
    (RectCore.rows v s.W)) hb
  exact restrict_injective (hy.next (Computation.algorithm s Y c g) h t)
    (hy.next (Computation.algorithm s Y c g') h t)
    ((RectCore.step_eq hy s g h t).trans (he.trans (RectCore.step_eq hy s g' h t).symm))

end Fast.RectTrajectory
