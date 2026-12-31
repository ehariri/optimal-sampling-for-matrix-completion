import Fast.ComparisonCanonical
import Fast.Windows
import Fast.Coefficients

/-!
# Deterministic recovery from the finite list for the explicit recurrence

This specializes the event constructor with concrete choices of every
auxiliary sequence. The Taylor hypotheses are stated on the exact
physical spectral filter. The tree and forest tests are those in the
single-mask probability statement of Fast.Coefficients.
-/

open Fast.Recovery Fast.Numerics Fast.Isometry Fast.Windows
open Fast.Comparison.Spectral Filter Topology
noncomputable section
namespace Fast.Comparison.Canonical.Input

variable {n K : ℕ} [NeZero n] {i : Input n} {Q : Jets n} {C α : ℝ}

/-- The deterministic tuning, including the same frame factor used
by the numerical tolerances. -/
structure Regime (i : Input n) (K : ℕ) (C α : ℝ) : Prop where
  dimension : 4 ≤ n
  incoherence : 1 ≤ i.μ
  degree : cutoff n ≤ K
  positive : 0 < K
  series : Small i.η C α
  constant : C ≤ n
  floor : 1/(n:ℝ)^17 ≤ i.η
  differential : 2*kernelConstant ≤ n
  small : 2*kernelConstant * (i.δ + 30 * (25*i.η)) ≤ 1/8

theorem Regime.parameters (h : Regime i K C α) (Q : Jets n) :
    Parameters (i.run Q K) i.S i.μ i.η C α K := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := h.dimension; omega)
  have hf : 1/(n:ℝ)^99 ≤ i.η := (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hn (show 17 ≤ 99 by decide))).trans h.floor
  exact ⟨rfl, rfl, rfl, h.incoherence, h.dimension, h.degree, h.series, h.constant, hf,
    show 18*i.η ≤ 25*i.η by linarith only [h.series.η_nonneg],
    show 25*i.η ≤ 1/2 by linarith only [h.series.η_le],
    show 0 ≤ 2*kernelConstant by linarith only [kernel_spec.1], h.differential,
    h.small, rfl, rfl⟩

theorem local_expansion (h : Regime i K C α) (ha : 0 < i.start)
    (t : Taylor i.M Q K C α) : LocalExpansion i.M (i.run Q K) (i.process Q K) := by
  intro k
  let c := C^(K+2) * ((K+1).factorial : ℝ)^α
  have hc : 0 ≤ c := by unfold c; have := h.series.C_nonneg; positivity
  exact ⟨c,hc,Eventually.of_forall fun _ hz => t.remainder _ (step_pos ha k) _ hz⟩

theorem run_event (h : Regime i K C α) (g : Geometry i.S i.μ i.p i.δ i.Ω)
    (t : Taylor i.M Q K C α)
    (l : Fast.Coefficients.Listed i.S i.μ i.p i.η (array i.M i.p Q K) i.Ω)
    (z : i.X 0 = 0) (s : Successful (i.run Q K) i.η) : (i.run Q K).Event := by
  have ha := i.positive g
  exact finite_event_of_taylor (h.parameters Q) g (i.expansion Q K ha h.positive t)
    (i.model Q K ha) le_rfl rfl (array_mem i.M i.p Q K i.Ω i.start)
    (local_expansion h ha t) (array i.M i.p Q K i.Ω) rfl l z s


/-- Full statement on the iterates of a run, with rank, leverage,
both error metrics, asymptotic convergence and a finite accuracy index. -/
def Results (d : Run n) : Prop :=
    (∀ k, ‖d.X k - d.A k‖ ≤ d.ρ * d.scale k) ∧
    (∀ k : ℕ, 0 < k →
      rank (d.X k) ≤ d.r ∧
      Leverage (rows n) d.m (d.X k) ∧ Leverage (cols n) d.m (d.X k) ∧
      op (d.X k - d.M) ≤ 15 * (1/2 : ℝ)^k * ‖d.M‖ ∧
      ‖d.X k - d.M‖ ≤ 15 * Real.sqrt (2*d.r) * (1/2 : ℝ)^k * ‖d.M‖) ∧
    Tendsto d.X atTop (𝓝 d.M) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ‖d.X (iterations d.r ε) - d.M‖ ≤ ε * ‖d.M‖

theorem results_of_event {d : Run n} (e : d.Event) : Results d := conditional_recovery e

/-- All comparison data are now determined by the fixed instance,
the mask and the filter jets. -/
theorem recovery (h : Regime i K C α) (g : Geometry i.S i.μ i.p i.δ i.Ω)
    (t : Taylor i.M Q K C α)
    (l : Fast.Coefficients.Listed i.S i.μ i.p i.η (array i.M i.p Q K) i.Ω)
    (z : i.X 0 = 0) (s : Successful (i.run Q K) i.η) : Results (i.run Q K) :=
  results_of_event (run_event h g t l z s)

end Fast.Comparison.Canonical.Input
