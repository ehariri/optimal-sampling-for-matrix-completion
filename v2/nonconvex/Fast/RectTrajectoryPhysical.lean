import Fast.RectTrajectoryPhysicalBase
import Fast.RectTrajectory

/-!
# The physical recurrence computes the coupled trajectory

The implementation uses a rectangular sparse residual and two thin
physical factors. No ambient state or additional random entries are
required by the recurrence. Equality of the restricted factors holds
at every stage, including all width-cut and zero-scale cases.
-/

open Fast.Recovery Fast.Numerics Fast.Trajectory Fast.Rect
open Fast.Gaussian (Draw Seed block)
open ContinuousLinearMap
open scoped InnerProduct
noncomputable section
namespace Fast.RectTrajectory

variable {N a b r c : ℕ} (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N)

theorem physical_lift (T : Block a b) :
    RectCore.physical u v (RectCost.lift u v T) = T := by
  rw [RectCore.physical,RectCost.lift,comp_assoc,comp_assoc,
    (embed_ortho v).gram,comp_id,← comp_assoc,(embed_ortho u).gram,id_comp]

theorem physical_input (p : ℝ) (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b)
    {z : Pair N r} (hz : OnPair u v z) (t : ℝ) :
    RectCore.physical u v (t • Pair.input (Ω.map (pair u v)) p (pad u v B) z) =
      t • RectCost.input Ω p B (RectCost.restrict hz) := by
  rw [RectCost.input_eq hz,mask_map,RectCost.lift_smul,physical_lift]

theorem physical_block (y : Seed b r) (k : ℕ) :
    RectCore.rows v (block (lift v y k)) = block (y k) := by
  rw [RectCore.rows,restrict_block]
  exact congrArg block (funext fun j => funext fun i => lift_apply v y k j i)

variable [NeZero N] (p : ℝ) (h : Setup N r c)

/-- A single physical step includes the observed scale, the correction,
the starting block, the recycled frame, and the entire spectral procedure. -/
theorem restrict_advance (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b)
    {z : Pair N r} (hz : OnPair u v z) (y : Seed b r) (k : ℕ) :
    RectCost.restrict (hz.advance p h (observe_pad u v (Ω.map (pair u v)) B) k (lift v y k)) =
      physicalStep c p Ω B (RectCost.restrict hz) k (y k) := by
  let Θ := Ω.map (pair u v)
  let t := Windows.step (initial p (observe Θ (pad u v B))) k
  let Y := t⁻¹ • Pair.input Θ p (pad u v B) z
  have hy : OnMatrix u v Y := (hz.input p (observe_pad u v Θ B)).smul _
  refine (RectCore.step_eq hy z.state (lift v y k) h t).trans ?_
  have ht : t = Windows.step (RectCost.initialPhysical p Ω B) k := by
    unfold t Θ
    rw [RectCost.initial_eq]
  have he : RectCore.physical u v Y = t⁻¹ • RectCost.input Ω p B (RectCost.restrict hz) :=
    physical_input u v p Ω B hz t⁻¹
  rw [he,physical_block,ht]
  rfl

omit [NeZero N] in
theorem restrict_zero :
    RectCost.restrict (OnPair.zero (r := r) u v) = start a b r := by
  apply RectCore.record_inj
  change (⟨0,((embed u)†).comp (0 : Block N 0),((embed v)†).comp (0 : Block N 0)⟩ :
      RectCore.Record a b) = _
  rw [comp_zero,comp_zero]
  rfl

omit [NeZero N] in
theorem restrict_congr {z w : Pair N r} (hz : OnPair u v z) (hw : OnPair u v w) (e : z = w) :
    RectCost.restrict hz = RectCost.restrict hw := by
  subst w
  rfl

theorem stored_succ (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b)
    (y : Seed b r) (k : ℕ) :
    stored u v p h Ω B y (k+1) =
      Pair.advance p h (choices N r c) (Ω.map (pair u v)) (pad u v B) k
        (stored u v p h Ω B y k,lift v y k) := by
  unfold stored
  rw [Quantized.Program.state]
  rfl

/-- Both stored factors and the retained width match the physical
recurrence, with no assumption on the draw or mask. -/
theorem restrict_stored (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b)
    (y : Seed b r) (k : ℕ) :
    RectCost.restrict (support u v p h Ω B y k) = physical r c p Ω B y k := by
  induction k with
  | zero => exact restrict_zero u v
  | succ k ih =>
    rw [physical]
    have hz := support u v p h Ω B y k
    have hw := hz.advance p h (observe_pad u v (Ω.map (pair u v)) B) k (lift v y k)
    exact (restrict_congr u v (support u v p h Ω B y (k+1)) hw
      (stored_succ u v p h Ω B y k)).trans ((restrict_advance u v p h Ω B hz y k).trans
        (congrArg (fun z => physicalStep c p Ω B z k (y k)) ih))

/-- A requested entry can be read from two physical factors. -/
theorem output_eq_readout (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b)
    (y : Seed b r) (k : ℕ) :
    output u v p h Ω B y k = readout (physical r c p Ω B y k) := by
  rw [← restrict_stored u v p h Ω B y k,output_stored]
  ext e
  exact (RectCost.readout (support u v p h Ω B y k) e).symm

/-- Restricting the stored factors of *any* square extension of the
physical input gives the same pair, with exactly the same width. -/
theorem coupled_physical_state (Ω : Finset (Entry N)) (B : ArrayM a b)
    (y : Seed N r) (k : ℕ) :
    RectCost.restrict (stored_support u v p h Ω (observe_pad u v Ω B) y k) =
      physical r c p (RectLaw.mask (pair u v) Ω) B (RectLaw.seed v y) k := by
  have e := coupled_state u v p h Ω B y k
  exact (restrict_congr u v _ (support u v p h _ B _ k) e).trans
    (restrict_stored u v p h _ B _ k)

/-- The rounded, observation-only version of the entire coupling. -/
theorem coupled_physical (Ω : Finset (Entry N)) (B : ArrayM a b) (y : Seed N r) (k : ℕ) :
    (factoredProgram p h).output Ω (observe Ω (pad u v B)) (Quantized.stream y) k =
      pad u v (readout (physical r c p (RectLaw.mask (pair u v) Ω)
        (observed (RectLaw.mask (pair u v) Ω) B) (rounded N (RectLaw.seed v y)) k)) := by
  rw [coupled_observed,output_eq_readout]

end Fast.RectTrajectory
