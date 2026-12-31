import Fast.RectSteps
import Fast.RectQRBlock

/-!
# The powered sketch reads only physical Gaussian coordinates

The stream in the smaller dimension uses the ambient quantization grid.
Every lift of the same draw gives exactly the same powered columns.
-/

open Fast.Recovery Fast.Numerics Fast.Trajectory Fast.Rect ContinuousLinearMap
open Fast.Gaussian (Draw Seed block col)
open scoped InnerProduct
noncomputable section
namespace Fast.RectTrajectory

variable {N a b r c : ℕ} {u : Fin a ↪ Fin N} {v : Fin b ↪ Fin N}
    {g g' : Draw N r} {Y : Sq N}

def lift (v : Fin b ↪ Fin N) (y : Seed b r) : Seed N r :=
  fun k j => Function.extend v (y k j) 0

@[simp] theorem lift_apply (v : Fin b ↪ Fin N) (y : Seed b r)
    (k : ℕ) (j : Fin r) (i : Fin b) : lift v y k j (v i) = y k j i :=
  v.injective.extend_apply _ _ _

theorem lift_outside (v : Fin b ↪ Fin N) (y : Seed b r)
    (k : ℕ) (j : Fin r) {i : Fin N} (hi : i ∉ Set.range v) :
    lift v y k j i = 0 := by
  rw [lift,Function.extend_apply' _ _ _ hi]
  rfl

@[simp] theorem seed_lift (v : Fin b ↪ Fin N) (y : Seed b r) :
    RectLaw.seed v (lift v y) = y := by
  funext k j i
  exact lift_apply _ _ _ _ _

def rounded (N : ℕ) (z : Seed b r) : Seed b r :=
  fun k j i => Quantized.decode N (Quantized.encode N (z k j i))

theorem seed_stream (v : Fin b ↪ Fin N) (y : Seed N r) :
    RectLaw.seed v (Quantized.stream y) = rounded N (RectLaw.seed v y) := rfl

theorem lift_rounded (v : Fin b ↪ Fin N) (y : Seed b r) :
    lift v (rounded N y) = Quantized.stream (lift v y) := by
  funext k j i
  by_cases hi : i ∈ Set.range v
  · obtain ⟨i,rfl⟩ := hi
    simp [Quantized.stream,Quantized.rounded,rounded]
  · simp [Quantized.stream,Quantized.rounded,lift_outside _ _ _ _ hi,Quantized.decode,
      Quantized.encode]

theorem restrict_block (v : Fin b ↪ Fin N) (g : Draw N r) :
    ((embed v)†).comp (block g) = block (fun j i => g j (v i)) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [comp_apply,Gaussian.block_apply,Gaussian.block_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  apply congrArg (fun z : Row b => x j • z)
  ext i
  rw [embed_adjoint]
  rfl

theorem OnMatrix.project_right (hy : OnMatrix u v Y) :
    (Y.comp (embed v)).comp ((embed v)†) = Y := by
  have h := congrArg (fun T : Sq N => T†) (reconstruct_rows v hy.2)
  simpa only [adjoint_comp,adjoint_adjoint] using h

/-- The first multiplication by Y removes all dependence on the
auxiliary rows. This works even for dependent or zero columns. -/
theorem OnMatrix.block_eq (hy : OnMatrix u v Y)
    (hg : ∀ j i, g j (v i) = g' j (v i)) :
    Y.comp (block g) = Y.comp (block g') := by
  have hgg : (fun j i => g j (v i)) = fun j i => g' j (v i) := funext fun j => funext (hg j)
  rw [← hy.project_right, comp_assoc _ _ (block g), comp_assoc _ _ (block g'),
    restrict_block, restrict_block, hgg]

theorem OnMatrix.powered_eq (hy : OnMatrix u v Y) (c : ℕ)
    (hg : ∀ j i, g j (v i) = g' j (v i)) :
    powered Y c (block g) = powered Y c (block g') := by
  rw [powered,powered,Power.sketch,comp_assoc,comp_assoc,hy.block_eq hg]

end Fast.RectTrajectory
