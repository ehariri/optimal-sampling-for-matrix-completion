import Fast.RectCoreData
import Fast.RectCostSparse
import Fast.RectCostTrace
import Fast.RectStepsSupport

/-!
# The physical rectangular update

The input is the rectangular correction operator, the fresh draw, and
the preceding right frame. Every intermediate operator has physical row
and column dimensions or one of the thin dimensions. In particular the
Jacobi loop acts on a pair of square arrays of orders at most twice the
target rank. The number of iterations and the scalar multiplier precision
are the same as in the ambient proof.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Numerics Fast.Rect Fast.RectQR
noncomputable section
namespace Fast.RectCore

variable {N m n q r l c : ℕ}

def first (T : Block m n) (G : Block n r) (W : Block n q) (c : ℕ) :=
  Thin.qrJoint (RectCost.powerLoop T G (100*c)) (RectCost.powerLoop T W (100*c))

def second (T : Block m n) (U : Block m l) := Thin.qr ((T†).comp U)

def activeFrame (D : Block l q) (t : ℕ) :=
  basisPart (RectPivot.small D t) (RectPivot.keep D t)

def candidate (U : Block m l) (D : Block l q) (t : ℕ) :=
  Thin.qr ((U.comp D).comp (activeFrame D t))

def smallRaw (D : Block l q) (t c : ℕ) :=
  D - (D.comp (Pivot.smallInverse D)).comp
    (basisOp (RectPivot.small D t) (Gevrey.approxCore c ∘ RectPivot.diagonal D t))

def liftedRaw (U : Block m l) (V : Block n q) (D : Block l q) (t c : ℕ) :=
  U.comp ((smallRaw D t c).comp (V†))

def finish (r c : ℕ) (a : ℝ) (U : Block m l) (V : Block n q) (D : Block l q) :
    RectCost.Factors m n r :=
  let t := Pivot.count (2*r) c
  let L := candidate U D t
  let R := candidate V (D†) t
  if ht : L.width ≤ r ∧ R.width ≤ r then
    ⟨R.width, a • (onto L.Q).comp ((liftedRaw U V D t c).comp R.Q), R.Q, R.iso, ht.2⟩
  else ⟨0,0,0,(State.initial n r).iso,Nat.zero_le _⟩

def step (c : ℕ) (a : ℝ) (T : Block m n) (G : Block n r) (W : Block n q) :
    RectCost.Factors m n r :=
  let U := first T G W c
  let V := second T U.Q
  finish r c a U.Q V.Q (matrix U.Q T V.Q)

theorem width_controls (T : Block m n) (G : Block n r) (W : Block n q)
    (c : ℕ) (hw : q ≤ r) :
    (first T G W c).width ≤ 2*r ∧ (second T (first T G W c).Q).width ≤ (first T G W c).width :=
  ⟨(joint_width _).trans (by omega), Thin.qr_width _⟩

variable {u : Fin m ↪ Fin N} {v : Fin n ↪ Fin N} {Y : Sq N}

theorem powered_physical (hy : RectTrajectory.OnMatrix u v Y)
    (c : ℕ) (A : Block N q) :
    powered Y c A =
      (embed u).comp (RectCost.powerLoop (physical u v Y) (rows v A) (100*c)) := by
  have he : RectCost.lift u v (physical u v Y) = Y := physical_recover hy.1 hy.2
  exact (congrArg (fun Z => powered Z c A) he.symm).trans (RectCost.powered_eq u v _ A c)

theorem first_eq (hy : RectTrajectory.OnMatrix u v Y) (s : State N r)
    (g : Gaussian.Draw N r) (c : ℕ) :
    factor (Computation.initialQR s Y c g).Q =
      factor ((embed u).comp (first (physical u v Y) (rows v (Gaussian.block g))
        (rows v s.W) c).Q) := by
  change factor (Thin.qrJoint (powered Y c (Gaussian.block g)) (powered Y c s.W)).Q = _
  rw [powered_physical hy, powered_physical hy]
  exact qrJoint_map (embed_ortho u) _ _

theorem second_eq (hy : RectTrajectory.OnMatrix u v Y) (U : Block N l) :
    factor (Thin.qr ((Y†).comp U)).Q =
      factor ((embed v).comp (second (physical u v Y) (rows u U)).Q) := by
  have ht : Rows u ((Y†)†) := by rw [adjoint_adjoint]; exact hy.1
  rw [physical_apply hy.2 ht, ← adjoint_physical]
  exact qr_map (embed_ortho v) _

end Fast.RectCore
