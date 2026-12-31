import Fast.TrajectoryFactors
import Fast.ComputeProcedure

/-!
# The observation-only recovery algorithm

The program makes a single deterministic choice of ordered thin QR,
compressed normal equations and pivot sequences. It starts at zero
and uses only the sampling rate, the observed entries, and one fresh
starting block per update. Neither the target nor its singular data
enter the program. The calculation guarantee needs no success condition
on any random draw.
-/

open Fast.Recovery Fast.Numerics Fast.Gaussian Fast.Isometry Fast.Comparison.Canonical
noncomputable section
namespace Fast.Trajectory

def choices (n r c : ℕ) : Choice n r c :=
  fun s Y g => Computation.algorithm s Y c g

variable {n r c : ℕ} [NeZero n] {p μ δ : ℝ} {M : MatrixCompletion.Mat n n}
    {S : MatrixCompletion.CompactSVD M r} {Ω : Finset (Entry n)}

def program (p : ℝ) (h : Setup n r c) : Quantized.Program n r (State n r) :=
  ofChoice p h (choices n r c)

theorem calculations (h : Setup n r c) (g : Geometry S μ p δ Ω)
    (η : ℝ) (Q : Jets n) (K : ℕ) (y : Seed n r) :
    Calculations ((instanceData (program p h) Ω S p μ δ η y).run Q K) c y :=
  calculations_of_choice h (choices n r c) g η Q K y

/-- Agreement on the mask and on the first k draws implies equal estimates
at time k, including for the rounded streams in the probability theorem. -/
theorem observed_output (p : ℝ) (h : Setup n r c) {B B' : Mat n}
    (hb : ∀ e ∈ Ω, B e = B' e) {k : ℕ} {y y' : Seed n r}
    (hy : ∀ i < k, y i = y' i) :
    (program p h).output Ω B y k = (program p h).output Ω B' y' k := by
  unfold program
  rw [output_eq p h _ hb]
  exact congrArg (program p h).estimate ((program p h).state_past Ω B' hy)

theorem rank_le (p : ℝ) (h : Setup n r c)
    (Ω : Finset (Entry n)) (B : Mat n) (y : Seed n r) (k : ℕ) :
    rank ((program p h).output Ω B y k) ≤ r :=
  output_rank p h (choices n r c) Ω B y k

/-- The same trajectory with two rectangular factors as the only stored
state. This is the implementation with storage proportional to n times r. -/
def factoredProgram (p : ℝ) (h : Setup n r c) : Quantized.Program n r (Pair n r) :=
  Pair.program p h (choices n r c)

theorem factored_output (p : ℝ) (h : Setup n r c)
    (Ω : Finset (Entry n)) (B : Mat n) (y : Seed n r) :
    (factoredProgram p h).output Ω B y = (program p h).output Ω B y :=
  Pair.output_eq p h (choices n r c) Ω B y

theorem factored_calculations (h : Setup n r c) (g : Geometry S μ p δ Ω)
    (η : ℝ) (Q : Jets n) (K : ℕ) (y : Seed n r) :
    Calculations ((instanceData (factoredProgram p h) Ω S p μ δ η y).run Q K) c y := by
  unfold instanceData
  rw [factored_output]
  exact calculations h g η Q K y

end Fast.Trajectory
