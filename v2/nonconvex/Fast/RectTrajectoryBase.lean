import Fast.RectStepsSupport
import Fast.RectStepsDraw

/-!
# Observation-only rectangular trajectory

The mask of the virtual operator contains exactly the physical sample.
Its entries outside the rectangle vanish by construction. The Gaussian
stream uses the original number of columns as its physical row count.
The stored pair is represented on the ambient index set, with support
in the two physical coordinate sets at every time.
-/

open Fast.Recovery Fast.Numerics Fast.Trajectory Fast.Rect
open Fast.Gaussian (Seed)
noncomputable section
namespace Fast.RectTrajectory

variable {N a b r c : ℕ} (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N)

@[simp] theorem mask_map (Ω : Finset (Fin a × Fin b)) :
    RectLaw.mask (pair u v) (Ω.map (pair u v)) = Ω := by
  ext e
  rw [RectLaw.mem_mask,Finset.mem_map']
  
theorem observed_idem (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b) :
    observed Ω (observed Ω B) = observed Ω B := by
  ext e
  by_cases h : e ∈ Ω <;> simp [observed,h]

variable [NeZero N] (p : ℝ) (h : Setup N r c)

/-- The state of the rectangular implementation in ambient coordinates. -/
def stored (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b) (y : Seed b r) (k : ℕ) :
    Pair N r :=
  (factoredProgram p h).state (Ω.map (pair u v)) (pad u v B) (lift v y) k

def output (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b) (y : Seed b r) (k : ℕ) :
    ArrayM a b :=
  cut u v ((factoredProgram p h).output (Ω.map (pair u v)) (pad u v B) (lift v y) k)

theorem output_stored (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b) (y : Seed b r) (k : ℕ) :
    output u v p h Ω B y k = cut u v (stored u v p h Ω B y k).state.X := rfl

theorem support (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b) (y : Seed b r) (k : ℕ) :
    OnPair u v (stored u v p h Ω B y k) :=
  stored_support u v p h _ (observe_pad u v _ B) _ _

theorem stored_output (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b) (y : Seed b r) (k : ℕ) :
    pad u v (output u v p h Ω B y k) = (stored u v p h Ω B y k).state.X :=
  (support u v p h Ω B y k).padding

theorem output_zero (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b) (y : Seed b r) :
    output u v p h Ω B y 0 = 0 := by
  rw [output,Quantized.Program.output_zero]
  rfl

/-- No value at an unobserved position can influence the answer. -/
theorem observations (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b) (y : Seed b r) :
    output u v p h Ω (observed Ω B) y = output u v p h Ω B y := by
  funext k
  unfold output
  rw [factored_output,factored_output]
  apply congrArg (cut u v)
  refine observed_output p h ?_ (fun _ _ => rfl)
  intro e he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp he
  simp [observed,hi]

end Fast.RectTrajectory
