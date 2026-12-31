import Fast.GaussianSchedule
import Fast.NumericsImplementation
import Fast.ComparisonAnalytic

/-!
# From the Gaussian tests to the actual trajectory

The leading band of the input in Calculation is auxiliary. Replacing it
by any other ordered leading band leaves the computations and output
unchanged. Thus the measurable existential test suffices, even at a tie.
The occupied and recycled starts give the deterministic comparison event.
Finally the same input mask and the same observed entries specify both
the algorithm trajectory and the event in the probability calculation.
-/

open scoped InnerProduct
open Fast.Recovery Fast.Numerics Fast.Isometry Fast.Comparison Fast.MaskAverage
open Filter Topology MeasureTheory
noncomputable section
namespace Fast.Gaussian

variable {n r k c K : ℕ} [NeZero n] {d : Run n} {g : Draw n r}
    {M : MatrixCompletion.Mat n n} {μ η C α : ℝ}

/-- A change of proof data only. No power computation is repeated. -/
def chooseBand (u : Calculation d k c g) (b : Band u.Y r) (hb : Ordered b) :
    Calculation d k c g :=
  { u with sketch := {u.sketch with leading := b, ordered := hb} }

theorem implementation (u : Calculation d k c g)
    (h : Numerics.Budget d η) (hc : n ≤ 2^c)
    (S : MatrixCompletion.CompactSVD M r) (ht : d.M = vector M) (ha : 0 < d.scale (k+1))
    (he : op (d.input k-d.M) ≤ d.scale (k+1)/100)
    (hx : op (d.X k-d.M) ≤ 6*d.scale (k+1))
    (hpass : k ∈ Windows.occupied S.σ (initial d.p d.data) →
      Pass ((d.scale (k+1))⁻¹ • action (d.input k)) g) :
    Nonempty (Implementation d η k) := by
  have ha' : 0 < initial d.p d.data := by
    by_contra! hle
    exact ha.not_ge (mul_nonpos_of_nonpos_of_nonneg hle
      (show (0:ℝ) ≤ (1 / 2 : ℝ)^(k+1) by positivity))
  by_cases hop : k ∈ Windows.occupied S.σ (initial d.p d.data)
  · have hp := hpass hop
    rw [u.normalized, inv_smul_smul₀ ha.ne'] at hp
    obtain ⟨b,hb,hg⟩ := hp ⟨u.sketch.leading, u.sketch.ordered⟩
    exact (chooseBand u b hb).implementation h hc S ht ha he hx (fun _ => hg)
  · exact u.implementation h hc S ht ha he hx
      (fun hocc => False.elim (hop ((Windows.mem_occupied ha').mpr hocc)))

/-- Local algorithmic identities and spectral data at admissible inputs.
This includes neither a good starting block nor a response-accuracy bound. -/
def Calculations (d : Run n) (c : ℕ) (y : Seed n r) : Prop := ∀ k,
  op (d.input k - d.M) ≤ d.scale (k+1) / 100 →
  op (d.X k - d.M) ≤ 6 * d.scale (k+1) →
  op (d.input k - d.u k) ≤ d.b * d.scale (k+1) →
  Nonempty (Calculation d k c (y k))

variable {S : MatrixCompletion.CompactSVD M d.r} {y : Seed n d.r}

def Tests (d : Run n) (S : MatrixCompletion.CompactSVD M d.r) (y : Seed n d.r) : Prop :=
  ∀ k ∈ Windows.occupied S.σ (initial d.p d.data),
    Pass ((d.scale (k+1))⁻¹ • action (d.input k)) (y k)

theorem successful (h : Parameters d S μ η C α K) (hG : Geometry S μ d.p d.δ d.Ω)
    (hc : n ≤ 2^c) (he : 1/(n:ℝ)^17 ≤ η) (hf : 25*η ≤ d.η)
    (hcalc : Calculations d c y) (ht : Tests d S y) : Successful d η := by
  intro k h₁ h₂ h₃
  obtain ⟨u⟩ := hcalc k h₁ h₂ h₃
  exact implementation u (Numerics.Budget.of_parameters h hG he hf)
    hc S h.target (h.scale_pos hG _) h₁ h₂ (ht k)

/-- The remaining deterministic data on a mask. The coefficient tests
are indexed by the finite, mask-independent list of comparison cases. -/
structure Analysis (d : Run n) (S : MatrixCompletion.CompactSVD M d.r)
    (μ η C α : ℝ) (K c : ℕ) where
  parameters : Parameters d S μ η C α K
  geometry : Geometry S μ d.p d.δ d.Ω
  powers : n ≤ 2^c
  floor : 1/(n:ℝ)^17 ≤ η
  frame : 25*η ≤ d.η
  process : Process n K (Row (2*n))
  expansion : process.Expansion d C α
  filter : ∀ k, Spectral.Model d M (process.B k) k
  constant : 2*Spectral.kernelConstant ≤ d.C
  D : Sq (2*n) →ₗ[ℝ] Sq (2*n)
  T : Submodule ℝ (Sq (2*n))
  history : Windows.History S.σ (initial d.p d.data) process.B process.Q D T
  family : ℝ → ℕ → Fin K → Sq (2*n)
  select : family (initial d.p d.data) = process.B
  tests : ∀ a k, (a,k) ∈ Windows.casesList d.M S.σ K →
    Coefficients S d.w d.m η (family a k)

theorem Analysis.event (h : Analysis d S μ η C α K c)
    (hz : d.X 0 = 0) (hcalc : Calculations d c y) (ht : Tests d S y) : d.Event :=
  Spectral.finite_event h.parameters h.geometry h.expansion h.filter h.constant
    h.history h.family h.select h.tests hz
    (successful h.parameters h.geometry h.powers h.floor h.frame hcalc ht)

/-- Accuracy, rank, coherence, exact asymptotic recovery and a separate
finite iteration count. Here μ is the standard incoherence parameter. -/
def Recovers (M : Mat n) (μ : ℝ) (r : ℕ) (X : ℕ → Mat n) : Prop :=
  (∀ k : ℕ, 0 < k →
    rank (X k) ≤ r ∧
    Leverage (rows n) (Real.sqrt (μ*r/n)) (X k) ∧
    Leverage (cols n) (Real.sqrt (μ*r/n)) (X k) ∧
    op (X k - M) ≤ 15 * (1/2 : ℝ)^k * ‖M‖ ∧
    ‖X k - M‖ ≤ 15 * Real.sqrt (2*r) * (1/2 : ℝ)^k * ‖M‖) ∧
  Tendsto X atTop (𝓝 M) ∧
  ∀ ε : ℝ, 0 < ε → ε < 1 → ‖X (iterations r ε) - M‖ ≤ ε * ‖M‖

theorem Analysis.recovers (h : Analysis d S μ η C α K c)
    (hz : d.X 0 = 0) (hcalc : Calculations d c y) (ht : Tests d S y) :
    Recovers d.M μ d.r d.X := by
  have hr := (conditional_recovery (h.event hz hcalc ht)).2
  rw [h.parameters.leverage] at hr
  exact hr

namespace Algorithm
variable {H : Type*} [MeasurableSpace H] (a : Algorithm n r H)
    {p : ℝ} {S : MatrixCompletion.CompactSVD M r} {Ω : Finset (Entry n)}
    {y : Seed n r}

/-- Replace the estimate field of the comparison data by the actual
trajectory. The algorithm receives the observation mask and only the
zero-filled data. The other fields are for analysis. -/
def run (d : Run n) (Ω : Finset (Entry n)) (p : ℝ)
    (M : MatrixCompletion.Mat n n) (y : Seed n r) : Run n :=
  { d with Ω := Ω, p := p, M := vector M, r := r, X := a.output Ω (observe Ω (vector M)) y }

theorem accepted_tests {guard : Finset (Entry n) → Prop}
    (hy : y ∈ a.accepted Ω p S guard) (d : Run n) :
    Tests (a.run d Ω p M y) S y := fun k hk => (hy k).2 hk

theorem accepted_event {guard : Finset (Entry n) → Prop}
    (hy : y ∈ a.accepted Ω p S guard)
    (h : Analysis (a.run d Ω p M y) S μ η C α K c)
    (hcalc : Calculations (a.run d Ω p M y) c y) :
    (a.run d Ω p M y).Event :=
  h.event (a.output_zero _ _ _) hcalc (a.accepted_tests hy d)

/-- Deterministic obligations on a good mask. Comparison quantities
can depend on the mask, but the template must work for all seeds.
No test of the random draws is assumed. -/
def Verified (Ω : Finset (Entry n)) (p : ℝ) (S : MatrixCompletion.CompactSVD M r)
    (μ η C α : ℝ) (K c : ℕ) : Prop :=
  ∃ d : Run n, ∀ y : Seed n r,
    Nonempty (Analysis (a.run d Ω p M y) S μ η C α K c) ∧
    Calculations (a.run d Ω p M y) c y

theorem accepted_recovery {guard : Finset (Entry n) → Prop}
    (hy : y ∈ a.accepted Ω p S guard) (h : guard Ω → a.Verified Ω p S μ η C α K c) :
    Recovers (vector M) μ r (a.output Ω (observe Ω (vector M)) y) := by
  obtain ⟨d,hd⟩ := h (hy 0).1
  obtain ⟨⟨hA⟩,hcalc⟩ := hd y
  exact hA.recovers (a.output_zero _ _ _) hcalc (a.accepted_tests hy d)

/-- The same measurable family of successful seeds works for the
Bernoulli and uniform fixed-size laws. Each accepted path uses the actual
outputs at all times. The final hypotheses concern mask-only probabilities
and deterministic comparison and implementation formulas. -/
theorem recovery {A : Type*}
    (hn : 2 ≤ n) (hr : r ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : Finset A) (hs : s.card ≤ 3) (bad : A → Finset (Entry n) → Prop)
    (hmask : ∀ i ∈ s, probability p (bad i) ≤ 1 / (n:ℝ)^20)
    (h : ∀ Ω, (∀ i ∈ s, ¬bad i Ω) → a.Verified Ω p S μ η C α K c) :
    ∃ E : Finset (Entry n) → Set (Seed n r),
      (∀ Ω, MeasurableSet (E Ω)) ∧
      (1 - 1 / (n : ℝ)^10 ≤ bernoulli p (fun Ω => (sequenceLaw n r).real (E Ω))) ∧
      (∀ m : ℕ, m ≤ n^2 → p * (n : ℝ)^2 = m →
        1 - 1 / (n : ℝ)^10 ≤ fixed m (fun Ω => (sequenceLaw n r).real (E Ω))) ∧
      ∀ Ω, ∀ y ∈ E Ω, Recovers (vector M) μ r (a.output Ω (observe Ω (vector M)) y) := by
  let guard := fun Ω => ∀ i ∈ s, ¬bad i Ω
  obtain ⟨hb,hf⟩ := a.probability_bounds p S hn hr hp hp' s hs bad hmask
  exact ⟨fun Ω => a.accepted Ω p S guard,
    fun Ω => a.accepted_measurable Ω p S guard, hb, hf,
    fun Ω _ hy => a.accepted_recovery hy (h Ω)⟩

end Algorithm
end Fast.Gaussian
