import Fast.TrajectoryData
import Fast.QuantizedProgram

/-!
# The trajectory of the numerical procedure

A deterministic rule fixes all choices of thin bases and pivot traces.
The trajectory then takes a single observation mask, its observed values,
and a sequence of starting blocks. All comparison data are attached only
after the trajectory is defined. The local calculation specification
holds for every sequence of draws on a mask with positive starting scale.
-/

open Fast.Recovery Fast.Numerics Fast.Gaussian Fast.Isometry Fast.Comparison.Canonical
open scoped InnerProduct
noncomputable section
namespace Fast.Trajectory

variable {n r c : ℕ}

/-- Choices of bases and traces depend only on the current state, the
normalized corrected operator and the current draw. -/
abbrev Choice (n r c : ℕ) :=
  ∀ (s : State n r) (Y : Sq n) (g : Draw n r), Computation s Y c g

variable [NeZero n]

def update (h : Setup n r c) (choose : Choice n r c) (z : State n r × Draw n r)
    (a : ℝ) (Y : Sq n) : State n r :=
  (choose z.1 (a⁻¹ • Y) z.2).next h a

def advance (p : ℝ) (h : Setup n r c) (choose : Choice n r c)
    (Ω : Finset (Entry n)) (B : Mat n) (k : ℕ) (z : State n r × Draw n r) : State n r :=
  update h choose z (Windows.step (initial p (observe Ω B)) k) (corrected Ω p B z.1)

def ofChoice (p : ℝ) (h : Setup n r c) (choose : Choice n r c) :
    Quantized.Program n r (State n r) where
  init _ _ := State.initial n r
  estimate := State.X
  zero _ _ := rfl
  update := advance p h choose

variable {p μ δ : ℝ} {M : MatrixCompletion.Mat n n}
    {S : MatrixCompletion.CompactSVD M r} {Ω : Finset (Entry n)}

theorem advance_eq (p : ℝ) (h : Setup n r c) (choose : Choice n r c)
    {B B' : Mat n} (hb : ∀ e ∈ Ω, B e = B' e) :
    advance p h choose Ω B = advance p h choose Ω B' := by
  funext k z
  simp only [advance, corrected_eq, observed_equal Ω hb]

/-- Even arbitrary changes to all unobserved coordinates leave the
full sequence of stored states unchanged. -/
theorem state_eq (p : ℝ) (h : Setup n r c) (choose : Choice n r c)
    {B B' : Mat n} (hb : ∀ e ∈ Ω, B e = B' e) (y : Seed n r) :
    (ofChoice p h choose).state Ω B y = (ofChoice p h choose).state Ω B' y := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Quantized.Program.state, Quantized.Program.state, ih]
    exact congrFun (congrFun (advance_eq p h choose hb) k) _

theorem output_eq (p : ℝ) (h : Setup n r c) (choose : Choice n r c)
    {B B' : Mat n} (hb : ∀ e ∈ Ω, B e = B' e) (y : Seed n r) :
    (ofChoice p h choose).output Ω B y = (ofChoice p h choose).output Ω B' y := by
  funext k
  unfold Quantized.Program.output
  rw [state_eq p h choose hb]

/-- The estimate always has rank at most r, even without a favorable
sampling event and even when the local width test fails. -/
theorem output_rank (p : ℝ) (h : Setup n r c) (choose : Choice n r c)
    (Ω : Finset (Entry n)) (B : Mat n) (y : Seed n r) (k : ℕ) :
    rank ((ofChoice p h choose).output Ω B y k) ≤ r :=
  rank_bound ((ofChoice p h choose).state Ω B y k)

/-- At a positive scale, the actual update supplies the calculation
witness at every input where the spectral width guarantee applies. -/
theorem calculation (h : Setup n r c) (choose : Choice n r c)
    (S : MatrixCompletion.CompactSVD M r) (d : Run n) (k : ℕ) (s : State n r)
    (z : Draw n r) (ht : d.M = vector M) (ha : 0 < d.scale (k+1))
    (he : op (d.input k - d.M) ≤ d.scale (k+1) / 100)
    (hf : d.F k (d.input k) = Comparison.Spectral.filter (d.scale (k+1)) (d.input k))
    (hs : d.X k = s.X)
    (hx : d.X (k+1) = (advance d.p h choose d.Ω d.data k (s,z)).X) :
    Nonempty (Calculation d k c z) := by
  let a := d.scale (k+1)
  let Y := a⁻¹ • corrected d.Ω d.p d.data s
  have hy : action (d.input k) = d.scale (k+1) • Y := by
    change action (d.input k) = a • a⁻¹ • corrected d.Ω d.p d.data s
    rw [smul_inv_smul₀ ha.ne', corrected_data d k s hs]
  apply (choose s Y z).calculation h S d ht ha hy he hf hs
  have hd : observe d.Ω d.data = d.data := observed_twice _ _
  simp only [advance, hd] at hx
  exact hx

/-- Introduce the target, its SVD, and comparison parameters solely to
analyze the trajectory. The program is called with the zero-filled data. -/
def instanceData {H : Type*} (a : Quantized.Program n r H) (Ω : Finset (Entry n))
    (S : MatrixCompletion.CompactSVD M r) (p μ δ η : ℝ) (y : Seed n r) : Input n :=
  ⟨Ω,p,M,r,S,μ,δ,η,a.output Ω (observe Ω (vector M)) y⟩

theorem calculations_of_positive (h : Setup n r c) (choose : Choice n r c)
    (S : MatrixCompletion.CompactSVD M r)
    (ha : 0 < initial p (observe Ω (vector M))) (μ δ η : ℝ)
    (Q : Jets n) (K : ℕ) (y : Seed n r) :
    Calculations ((instanceData (ofChoice p h choose) Ω S p μ δ η y).run Q K) c y := by
  let a := ofChoice p h choose
  let i := instanceData a Ω S p μ δ η y
  let d := i.run Q K
  intro k he _ _
  let s := a.state Ω (observe Ω (vector M)) y k
  have hk : 0 < d.scale (k+1) := Windows.step_pos ha k
  apply calculation h choose S d k s (y k) rfl hk he rfl rfl
  change (a.state Ω (observe Ω (vector M)) y (k+1)).X = _
  rw [Quantized.Program.state]
  rfl

theorem calculations_of_choice (h : Setup n r c) (choose : Choice n r c)
    (g : Geometry S μ p δ Ω) (η : ℝ) (Q : Jets n) (K : ℕ) (y : Seed n r) :
    Calculations ((instanceData (ofChoice p h choose) Ω S p μ δ η y).run Q K) c y := by
  have ha := (instanceData (ofChoice p h choose) Ω S p μ δ η y).positive g
  exact calculations_of_positive h choose S ha μ δ η Q K y

end Fast.Trajectory
