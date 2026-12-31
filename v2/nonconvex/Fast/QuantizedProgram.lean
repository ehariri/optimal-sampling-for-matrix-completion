import Fast.Quantized
import Fast.GaussianRun

/-!
# Arbitrary deterministic processing of rounded draws

The program is a recursion on the observed mask and data with arbitrary
state. Its output function takes the supplied draws as-is. The sampling
theorem feeds it the rounded stream defined below. The state need not
have a measurable structure, and all deterministic tie rules are allowed.
-/

open Fast.Recovery Fast.Numerics Fast.MaskAverage Fast.Isometry Fast.Gaussian MeasureTheory
noncomputable section
namespace Fast.Quantized

variable {n r : ℕ} {H : Type*}

def stream (y : Seed n r) : Seed n r := fun k => rounded (y k)

structure Program (n r : ℕ) (H : Type*) where
  init : Finset (Entry n) → Mat n → H
  estimate : H → Mat n
  zero : ∀ Ω B, estimate (init Ω B) = 0
  update : Finset (Entry n) → Mat n → ℕ → H × Draw n r → H

namespace Program

variable (a : Program n r H) (Ω : Finset (Entry n)) (B : Mat n)

def state (y : Seed n r) : ℕ → H
  | 0 => a.init Ω B
  | k+1 => a.update Ω B k (state y k, y k)

def output (y : Seed n r) (k : ℕ) := a.estimate (a.state Ω B y k)

theorem output_zero (y : Seed n r) : a.output Ω B y 0 = 0 := a.zero Ω B

theorem state_past {k : ℕ} {y z : Seed n r} (h : ∀ i < k, y i = z i) :
    a.state Ω B y k = a.state Ω B z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state, state, ih (fun i hi => h _ (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self _)]

variable [NeZero n] (p : ℝ)

/-- The normalized matrix after the sparse residual correction. -/
def input (k : ℕ) (y : Seed n r) : Sq n :=
  (Windows.step (initial p B) k)⁻¹ • action (correction Ω p B (a.output Ω B y k))

theorem input_past {k : ℕ} {y z : Seed n r} (h : ∀ i < k, y i = z i) :
    a.input Ω B p k y = a.input Ω B p k z := by
  unfold input output
  rw [a.state_past Ω B h]

variable {M : MatrixCompletion.Mat n n} (S : MatrixCompletion.CompactSVD M r)

/-- Replace the estimate field of the comparison data by the actual
trajectory. The algorithm receives the observation mask and only the
zero-filled data. The other fields are for analysis. -/
def run (d : Run n) (Ω : Finset (Entry n)) (p : ℝ)
    (M : MatrixCompletion.Mat n n) (y : Seed n r) : Run n :=
  { d with Ω := Ω, p := p, M := vector M, r := r, X := a.output Ω (observe Ω (vector M)) y }

end Program
end Fast.Quantized
