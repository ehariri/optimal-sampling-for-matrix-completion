import Fast.RectTrajectoryBase
import Fast.RectStepsCalculation

/-!
# Coupling all iterates, including the retained frames

All masks extending the physical mask and all starting blocks extending
the physical draws give identical stored factors at every stage. This
is a deterministic identity, with no rank, spectral gap, probability,
or positive scale assumptions beyond the dimension setup.
-/

open Fast.Recovery Fast.Numerics Fast.Trajectory Fast.Rect
open Fast.Gaussian (Draw Seed)
noncomputable section
namespace Fast.RectTrajectory

variable {N a b r c : ℕ} [NeZero N] {u : Fin a ↪ Fin N} {v : Fin b ↪ Fin N}
    {z : Pair N r} {Ω Ω' : Finset (Entry N)} {B B' : Mat N} {X : ArrayM a b}

private def transition (h : Setup N r c) (z : Pair N r) (t : ℝ) (Y : Sq N) (g : Draw N r) :=
  Pair.next (choices N r c z.state (t⁻¹ • Y) g) h t

theorem OnPair.advance_eq (hz : OnPair u v z) (p : ℝ) (h : Setup N r c)
    (hΩ : RectLaw.mask (pair u v) Ω = RectLaw.mask (pair u v) Ω')
    (hb : observe Ω B = observe Ω' B') (hx : observe Ω' B' = pad u v X)
    (k : ℕ) {g g' : Draw N r} (hg : ∀ j i, g j (v i) = g' j (v i)) :
    Pair.advance p h (choices N r c) Ω B k (z,g) =
      Pair.advance p h (choices N r c) Ω' B' k (z,g') := by
  change transition h z (Windows.step (initial p (observe Ω B)) k) (Pair.input Ω p B z) g =
    transition h z (Windows.step (initial p (observe Ω' B')) k) (Pair.input Ω' p B' z) g'
  rw [hb,hz.input_eq p hΩ hb]
  let t := Windows.step (initial p (observe Ω' B')) k
  exact ((hz.input p hx).smul t⁻¹).next_eq z.state h t hg

/-- Equality holds for arbitrary auxiliary observations of value zero
and arbitrary auxiliary Gaussian coordinates. Only the physical draws
prior to k need to agree. -/
theorem same_state (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N) (p : ℝ) (h : Setup N r c)
    (hΩ : RectLaw.mask (pair u v) Ω = RectLaw.mask (pair u v) Ω')
    (hb : observe Ω B = observe Ω' B') (hx : observe Ω' B' = pad u v X)
    {y y' : Seed N r} (k : ℕ) (hy : ∀ t < k, ∀ j i, y t j (v i) = y' t j (v i)) :
    (factoredProgram p h).state Ω B y k = (factoredProgram p h).state Ω' B' y' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Quantized.Program.state,Quantized.Program.state,ih (fun t ht => hy t (Nat.lt_succ_of_lt ht))]
    exact (stored_support u v p h Ω' hx y' k).advance_eq p h hΩ hb hx k (hy k k.lt_succ_self)

variable (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N) (p : ℝ) (h : Setup N r c)

/-- Exact equality of the square pair and the zero-extended pair, not
just equality of their products. -/
theorem coupled_state (Ω : Finset (Entry N)) (B : ArrayM a b) (y : Seed N r) (k : ℕ) :
    (factoredProgram p h).state Ω (pad u v B) y k =
      stored u v p h (RectLaw.mask (pair u v) Ω) B (RectLaw.seed v y) k := by
  unfold stored
  apply same_state u v p h (mask_map u v _).symm _ (observe_pad u v _ B)
  · intro t _ j i
    rw [lift_apply]
    rfl
  · rw [observe_pad,observe_pad,mask_map]

/-- The full virtual square trajectory is the padding of the physical
readout for all k simultaneously. -/
theorem coupled (Ω : Finset (Entry N)) (B : ArrayM a b) (y : Seed N r) (k : ℕ) :
    (factoredProgram p h).output Ω (pad u v B) y k =
      pad u v (output u v p h (RectLaw.mask (pair u v) Ω) B (RectLaw.seed v y) k) := by
  rw [stored_output]
  exact congrArg (fun z => z.state.X) (coupled_state u v p h Ω B y k)

/-- The version with zero-filled data and rounded draws, as in the
sampling theorem. The rectangular grid retains the ambient precision. -/
theorem coupled_observed (Ω : Finset (Entry N)) (B : ArrayM a b) (y : Seed N r) (k : ℕ) :
    (factoredProgram p h).output Ω (observe Ω (pad u v B)) (Quantized.stream y) k =
      pad u v (output u v p h (RectLaw.mask (pair u v) Ω)
        (observed (RectLaw.mask (pair u v) Ω) B) (rounded N (RectLaw.seed v y)) k) := by
  rw [observe_pad,coupled,seed_stream]

end Fast.RectTrajectory
