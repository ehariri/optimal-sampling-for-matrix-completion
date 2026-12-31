import Fast.ComparisonDilation
import Fast.ComparisonTangent
import Fast.ComparisonScales
import Fast.Numerics

/-!
# From a single comparison coefficient event to recovery

The frame tolerances of the run are allowed to be a fixed multiple of
the small coefficient parameter. The scalar assumptions in Parameters
simultaneously pay for the comparison series, the frame approximations
and the dyadic stability induction.
-/

open Fast.Recovery Fast.Transport Fast.Numerics Fast.Isometry
open Filter Topology
noncomputable section
namespace Fast.Comparison

variable {n K : ℕ} [NeZero n] {d : Run n} {M : MatrixCompletion.Mat n n}
    {S : MatrixCompletion.CompactSVD M d.r} {μ η C α : ℝ}
    {s : Process n K (Row (2*n))}

/-- The geometric parameters refer to exactly the same mask used by
the comparison recurrence and by each update. -/
structure Parameters (d : Run n) (S : MatrixCompletion.CompactSVD M d.r)
    (μ η C α : ℝ) (K : ℕ) : Prop where
  target : d.M = vector M
  tangent : d.T = Isometry.tangent S
  leverage : d.m = Real.sqrt (μ*d.r/n)
  incoherence : 1 ≤ μ
  dimension : 4 ≤ n
  degree : cutoff n ≤ K
  series : Small η C α
  constant : C ≤ n
  floor : 1/(n:ℝ)^99 ≤ η
  frame : 18*η ≤ d.η
  cap : d.η ≤ 1/2
  d_nonneg : 0 ≤ d.C
  d_bound : d.C ≤ n
  contraction : d.C * (d.δ + 30*d.η) ≤ 1/8
  tolerance : d.ρ = 1 / (n:ℝ)^20
  radius : d.b = 1 / (n:ℝ)^18

namespace Parameters

variable (h : Parameters d S μ η C α K)
    (g : Geometry S μ d.p d.δ d.Ω)

include h in
omit [NeZero n] in
theorem run_eta : 0 ≤ d.η := by linarith only [h.frame, h.series.η_nonneg]

include h in
omit [NeZero n] in
theorem approx_budget : (17*η + 5*Real.sqrt n*0) * (1 + 4/100) ≤ d.η := by
  linarith only [h.frame, h.series.η_nonneg]

include h g in
theorem budget : d.ρ ≤ 1/2 ∧ d.b ≤ 1/200 ∧
    Stability.Budget n d.C (d.δ + 30*d.η) d.ρ d.b := by
  obtain ⟨hρ,hb,_,_,hr⟩ := paper_budget
    (show (4:ℝ) ≤ n by exact_mod_cast h.dimension)
    h.d_nonneg h.d_bound g.δ_lo h.run_eta h.contraction
  rw [h.tolerance, h.radius]
  exact ⟨hρ,hb,hr⟩

include h g in
theorem tests : TestBudget d.w d.m (Real.sqrt n) η K := by
  obtain ⟨h₁,h₂,h₃⟩ := g.extraction_bounds h.incoherence
  rw [h.leverage]
  exact ⟨h₁, h₂, h₃, (TestBudget.cutoff_tail
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) h.degree).trans h.floor, h.series.η_le⟩

include h g in
theorem left : Isometry.Reference (cols n) d.T d.m (Isometry.frame S.U) := by
  rw [h.leverage, h.tangent]
  exact g.left

include h g in
theorem right : Isometry.Reference (rows n) d.T d.m (Isometry.frame S.V) := by
  rw [h.leverage, h.tangent]
  exact g.right

include h g in
theorem listed : initial d.p d.data ∈ scaleList d.M := by
  rw [Run.data, h.target]
  exact initial_mem_scaleList g.p_pos g.p_le g.p_inv g.rip g.δ_lo g.δ_hi g.target g.nonzero

include h g in
theorem scale_pos (k : ℕ) : 0 < d.scale k := by
  have h₀ := (norm_pos_iff.mpr g.nonzero).trans_le g.initial.2.1
  rw [Run.scale, Run.data, h.target]
  exact mul_pos h₀ (by positivity)

end Parameters

/-- A singular block at the comparison input. The response uses the
selected columns and the differential vanishes on the complementary
block. Derivative estimates on the full space suffice. -/
structure Linearization (d : Run n) (M : MatrixCompletion.Mat n n)
    (B : Fin K → Sq (2*n)) (k : ℕ) where
  Y : Sq n
  normalized : action (d.u k) = d.scale (k+1) • Y
  symmetrized : symm Y = (d.scale (k+1))⁻¹ • dilation M + atOne B
  q : ℕ
  plus : Plus Y q
  space : ∀ z, z ∈ d.U k ↔ normal plus.U plus.V z = 0
  output : (off plus.U).comp (action (d.F k (d.u k))) = 0
  cutoff : op (d.F k (d.u k) - d.u k) ≤ 2 * d.scale (k+1)
  low : ∀ z, d.L k (normal plus.U plus.V z) = 0
  linear : ∀ z, ‖d.L k z‖ ≤ d.C * ‖z‖
  quadratic : ∀ z, ‖d.F k (d.u k + z) - d.F k (d.u k) - d.L k z‖ ≤
    d.C * ‖z‖^2 / d.scale (k+1)

namespace Linearization
variable {k : ℕ} {B : Fin K → Sq (2*n)}

theorem base (l : Linearization d M B k) : NearbyInput M B (d.scale (k+1)) 0 l.Y :=
  ⟨by rw [l.symmetrized, sub_self, norm_zero], by norm_num⟩

theorem reference_support (l : Linearization d M B k)
    (h : Parameters d S μ η C α K) (g : Geometry S μ d.p d.δ d.Ω)
    (hc : Coefficients S d.w d.m η B) : d.has (cols n) (d.F k (d.u k)) :=
  output_support ((l.base.left hc (h.tests g) l.plus).approx (h.left g) (h.tests g)
    hc.tree h.approx_budget) l.output

theorem test_space (l : Linearization d M B k)
    (h : Parameters d S μ η C α K) (g : Geometry S μ d.p d.δ d.Ω)
    (hc : Coefficients S d.w d.m η B) (z : Mat n) (hz : z ∈ d.U k) :
    ∃ X Y, z = X - Y ∧ d.has (rows n) X ∧ d.has (cols n) Y :=
  normal_support ((l.base.left hc (h.tests g) l.plus).approx (h.left g) (h.tests g)
      hc.tree h.approx_budget)
    ((l.base.right hc (h.tests g) l.plus).approx (h.right g) (h.tests g)
      hc.tree h.approx_budget) ((l.space z).mp hz)

theorem annihilate (l : Linearization d M B k) (z : Mat n) :
    d.L k (z - d.proj k z) = 0 := by
  change d.L k (z - (d.U k).starProjection z) = 0
  rw [normal_eq l.plus.left l.plus.right l.space z]
  exact l.low _

end Linearization

/-- Local implementation data before power estimates. Nothing here
assumes the accuracy, rank, or frame bounds of the returned matrix. -/
structure Implementation (d : Run n) (η : ℝ) (k : ℕ) where
  tol : Tolerances n d.w d.m d.η d.ρ
  epsilon : tol.ε = 17*η
  delta : tol.Δ = d.b
  Y : Sq n
  normalized : action (d.input k) = d.scale (k+1) • Y
  P : Sq n
  project : Projection P
  H : Sq n → Sq n
  laws : FilterLaws H tol.L
  target : action (d.F k (d.input k)) = d.scale (k+1) • H Y
  q : ℕ
  l : ℕ
  plus : Plus Y q
  start : plus.Start P tol.τ
  middle : Middle (P.comp Y) l
  core : Core (P.comp Y) (H (P.comp Y)) tol.ζ tol.κ
  product : action (d.X (k+1)) = d.scale (k+1) • core.out

def Successful (d : Run n) (η : ℝ) : Prop := ∀ k,
  op (d.input k - d.M) ≤ d.scale (k+1) / 100 →
  op (d.X k - d.M) ≤ 6 * d.scale (k+1) →
  op (d.input k - d.u k) ≤ d.b * d.scale (k+1) →
  Nonempty (Implementation d η k)

theorem local_of_coefficients
    (h : Parameters d S μ η C α K) (g : Geometry S μ d.p d.δ d.Ω)
    (hc : ∀ k, Coefficients S d.w d.m η (s.B k))
    (l : ∀ k, Linearization d M (s.B k) k) (hi : Successful d η) : Numerics.Local d := by
  intro k h₁ h₂ h₃
  obtain ⟨u⟩ := hi k h₁ h₂ h₃
  have hy := NearbyInput.of_normalized (h.scale_pos g (k+1)) u.normalized (l k).normalized
    (l k).symmetrized h₃ (h.budget g).2.1
  refine ⟨⟨u.tol, (h.scale_pos g _).le, u.Y, u.normalized, u.P, u.project, u.H, u.laws,
    u.target, u.q, u.l, u.plus, u.start, u.middle, u.core, u.product, ?_, ?_⟩⟩
  · rw [u.epsilon, u.delta]
    exact (hy.left (hc k) (h.tests g) u.plus).powers (h.left g) (h.tests g) (hc k).tree
  · rw [u.epsilon, u.delta]
    exact (hy.right (hc k) (h.tests g) u.plus).powers (h.right g) (h.tests g) (hc k).tree

/-- Build the entire deterministic event. Forest and tree tests use
only the doubled true frame, including in the numerical response. -/
theorem event (h : Parameters d S μ η C α K) (g : Geometry S μ d.p d.δ d.Ω)
    (e : s.Expansion d C α) (hc : ∀ k, Coefficients S d.w d.m η (s.B k))
    (l : ∀ k, Linearization d M (s.B k) k) (z : d.X 0 = 0)
    (hi : Successful d η) : d.Event := by
  obtain ⟨hρ,hb,hu⟩ := h.budget g
  have ht : s.Trees η := fun k => (hc k).tree
  exact {
    p_pos := g.p_pos
    p_le := g.p_le
    p_inv := g.p_inv
    r_pos := g.r_pos
    rank_target := by rw [h.target]; exact g.rank_target
    nonzero := by rw [h.target]; exact g.nonzero
    m_nonneg := by rw [h.leverage]; exact g.m_nonneg
    δ_lo := g.δ_lo
    δ_hi := g.δ_hi
    η_lo := h.run_eta
    η_hi := h.cap
    ρ_hi := hρ
    b_hi := hb
    budget := hu
    rip := by rw [h.tangent]; exact g.rip
    tangent := by rw [h.target, h.tangent]; exact g.target
    initX := z
    initA := e.zero
    reference := e.output
    shrink := e.shrink h.series ht
    tail := e.tail h.series ht g.p_pos g.p_le g.p_inv h.dimension h.constant h.degree h.tolerance
    left_support := fun k => by rw [e.output]; exact (l k).reference_support h g (hc k)
    test_space := fun k => (l k).test_space h g (hc k)
    cutoff := fun k => (l k).cutoff
    annihilate := fun k => (l k).annihilate
    derivative := fun k x => ((l k).linear _).trans
      (mul_le_mul_of_nonneg_left (d.proj_norm k x) h.d_nonneg)
    taylor := fun k x _ => (l k).quadratic x
    numerical := (local_of_coefficients h g hc l hi).numerical
  }

/-- Uniform accuracy, coherence and convergence for a single run.
The initial scale is chosen from the observations, so the coefficient
event may be supplied on the deterministic list of starting scales. -/
theorem recovery (h : Parameters d S μ η C α K) (g : Geometry S μ d.p d.δ d.Ω)
    (e : s.Expansion d C α) (hc : ∀ k, Coefficients S d.w d.m η (s.B k))
    (l : ∀ k, Linearization d M (s.B k) k) (z : d.X 0 = 0)
    (hi : Successful d η) :
    initial d.p d.data ∈ scaleList d.M ∧
    (∀ k, ‖d.X k - d.A k‖ ≤ d.ρ * d.scale k) ∧
    (∀ k : ℕ, 0 < k →
      rank (d.X k) ≤ d.r ∧
      Leverage (rows n) d.m (d.X k) ∧ Leverage (cols n) d.m (d.X k) ∧
      op (d.X k - d.M) ≤ 15 * (1/2 : ℝ)^k * ‖d.M‖ ∧
      ‖d.X k - d.M‖ ≤ 15 * Real.sqrt (2*d.r) * (1/2 : ℝ)^k * ‖d.M‖) ∧
    Tendsto d.X atTop (𝓝 d.M) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ‖d.X (iterations d.r ε) - d.M‖ ≤ ε * ‖d.M‖ :=
  ⟨h.listed g, conditional_recovery (event h g e hc l z hi)⟩

end Fast.Comparison
