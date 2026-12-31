import Fast.Isometry.Moment
import Fast.Isometry.Dilation

/-!
# One-mask tangent restricted isometry at the single-log rate

For each fixed compact SVD under standard incoherence, the probability
that the very sampler in `Recovery.Run.Event` fails its quadratic RIP
is at most `n⁻³⁰` under Bernoulli sampling. The bound is independent
of the positive singular values. Its strong exponent also allows
conditioning on the sample size.

`Fast.Isometry.Basis`, `Cumulants` and `Contraction` retain the
degree-one argument from the earlier proof of *Optimal Matrix
Completion*. Thus the endpoint probability here is a proved result,
independent of the estimates needed for higher-degree mask trees.
-/

open MatrixCompletion Fast.Transport
open scoped Classical

noncomputable section
namespace Fast.Isometry

variable {n r : ℕ} {M : Mat n n} {μ p δ : ℝ}

theorem event_mono {E F : Sample n n → Prop} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : ∀ Ω, E Ω → F Ω) :
    eventProbability p E ≤ eventProbability p F := by
  unfold eventProbability
  refine Finset.sum_le_sum fun Ω _ => ?_
  by_cases he : E Ω
  · simp [he, h Ω he]
  · simp [he]
    split_ifs <;> simp [bernoulliWeight_nonneg hp hp']

/-- Bernoulli sampling on a single mask, with no assumption on the
condition number. The event refers to the Euclidean sampler from the
conditional recovery theorem. -/
theorem rip_failure (S : CompactSVD M r) (hn : 2 ≤ n) (hμ : 0 ≤ μ)
    (inc : Incoherent S μ) (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (rate : (16384 / δ^2) * μ * r * Real.log (2*n) / n ≤ p) :
    eventProbability p (fun Ω => ¬ RIP (Recovery.sampler Ω p) (tangent S) δ)
      ≤ (n:ℝ)⁻¹ ^ 30 := by
  refine (event_mono hp.le hp' ?_).trans (centered_failure S hn hμ inc hp hp' hd hd' rate)
  exact fun _ => mt (rip_of_centered S hp)

/-- The same isometry together with the actual dyadic initialization
from the observed entries. No additional mask is used. -/
theorem initialization_failure [NeZero n] (S : CompactSVD M r)
    (hn : 2 ≤ n) (hr : 1 ≤ r) (hμ : 0 ≤ μ) (inc : Incoherent S μ)
    (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (rate : (16384 / δ^2) * μ * r * Real.log (2*n) / n ≤ p) :
    eventProbability p (fun Ω =>
      let X := vector M
      let B := Recovery.observe Ω X
      ¬ (RIP (Recovery.sampler Ω p) (tangent S) δ ∧
        0 < Recovery.peak B ∧ ‖X‖ ≤ Recovery.initial p B ∧
        Recovery.initial p B ≤ 5 * ‖X‖)) ≤ (n:ℝ)⁻¹ ^ 30 := by
  refine (event_mono hp.le hp' ?_).trans
    (rip_failure S hn hμ inc hp hp' hd (by linarith only [hd']) rate)
  exact fun _ h hR => h ⟨hR, Recovery.initial_bounds hp hp' hR hd.le hd'
    (target_mem S) (target_ne_zero S hr)⟩

/-- At saturation, the all-entries sampler is an exact isometry on
every subspace, even when the sparse rate would exceed one. -/
theorem saturation (T : Submodule ℝ (Recovery.Mat n)) (hd : 0 ≤ δ) :
    RIP (Recovery.sampler Finset.univ 1) T δ := by
  intro X _
  have h : Recovery.sampler Finset.univ 1 X = X := by
    ext i
    simp [Recovery.sampler]
  rw [h, sub_self, abs_zero]
  exact mul_nonneg hd (sq_nonneg _)

/-- Coordinates of the actual sampler on the observation mask. -/
def weights (Ω : Sample n n) (p : ℝ) (i : Entry n n) : ℝ :=
  if i ∈ Ω then 1 / Real.sqrt p else 0

theorem inverse_rate (hn : 2 ≤ n) (hr : 1 ≤ r) (hμ : 1 ≤ μ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (rate : (16384 / δ^2) * μ * r * Real.log (2*n) / n ≤ p) :
    1 ≤ p * n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd₁ : 16384 ≤ (16384 : ℝ) / δ^2 := by
    apply le_div_iff₀ (by positivity) |>.mpr
    nlinarith only [pow_le_one₀ hd.le hd' (n := 2)]
  have hlog : (1:ℝ)/2 ≤ Real.log (2*n) := by
    apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ 2*n by linarith only [hn']))
    linarith only [Real.log_two_gt_d9]
  refine le_trans ?_ ((div_le_iff₀ (by linarith only [hn'] : (0:ℝ) < n)).mp rate)
  calc
    (1:ℝ) ≤ 16384 * 1 * 1 * (1/2) := by norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul
      (mul_le_mul hd₁ hμ zero_le_one (by positivity)) hr' zero_le_one
      (by have := zero_le_one.trans hμ; positivity)) hlog (by norm_num)
      (by have := zero_le_one.trans hμ; positivity)

/-- These are the true-target and true-frame inputs of the recovery
argument, including every one-column and one-row test of the mask.
No spectral or comparison trajectory is an input to this event. -/
structure Geometry [NeZero n] (S : CompactSVD M r) (μ p δ : ℝ) (Ω : Sample n n) : Prop where
  p_pos : 0 < p
  p_le : p ≤ 1
  p_inv : 1 / p ≤ n
  r_pos : 1 ≤ r
  rank_target : Recovery.rank (vector M) ≤ r
  nonzero : vector M ≠ 0
  m_nonneg : 0 ≤ Real.sqrt (μ*r/n)
  δ_lo : 0 ≤ δ
  δ_hi : δ ≤ 1/4
  rip : RIP (Recovery.sampler Ω p) (tangent S) δ
  target : vector M ∈ tangent S
  left : Reference (Recovery.cols n) (tangent S) (Real.sqrt (μ*r/n)) (frame S.U)
  right : Reference (Recovery.rows n) (tangent S) (Real.sqrt (μ*r/n)) (frame S.V)
  left_sampled : ∀ j : Fin n,
    ‖(weight (fun i => weights Ω p (i,j))).comp (frame S.U)‖ ≤ 1 + δ/2
  right_sampled : ∀ i : Fin n,
    ‖(weight (fun j => weights Ω p (i,j))).comp (frame S.V)‖ ≤ 1 + δ/2
  initial :
    let B := Recovery.observe Ω (vector M)
    0 < Recovery.peak B ∧ ‖vector M‖ ≤ Recovery.initial p B ∧
      Recovery.initial p B ≤ 5 * ‖vector M‖

theorem geometry_of_rip [NeZero n] (S : CompactSVD M r) {Ω : Sample n n}
    (hr : 1 ≤ r) (inc : Incoherent S μ) (hp : 0 < p) (hp' : p ≤ 1)
    (hinv : 1 / p ≤ n) (hd : 0 ≤ δ) (hd' : δ ≤ 1/4)
    (hR : RIP (Recovery.sampler Ω p) (tangent S) δ) :
    Geometry S μ p δ Ω := by
  have hl := left_reference S inc
  have hv := right_reference S inc
  refine ⟨hp, hp', hinv, hr, target_rank S, target_ne_zero S hr,
    Real.sqrt_nonneg _, hd, hd', hR, target_mem S, hl, hv, ?_, ?_,
    Recovery.initial_bounds hp hp' hR hd hd' (target_mem S) (target_ne_zero S hr)⟩
  · exact hl.sampled (w := weights Ω p) hR hd
  · exact hv.sampled (w := weights Ω p) hR hd

/-- All geometric inputs and the initialization follow simultaneously
from the incoherent target and one Bernoulli mask. -/
theorem geometry_failure [NeZero n] (S : CompactSVD M r)
    (hn : 2 ≤ n) (hr : 1 ≤ r) (hμ : 1 ≤ μ) (inc : Incoherent S μ)
    (hp' : p ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (rate : (16384 / δ^2) * μ * r * Real.log (2*n) / n ≤ p) :
    eventProbability p (fun Ω => ¬ Geometry S μ p δ Ω) ≤ (n:ℝ)⁻¹ ^ 30 := by
  have hd₁ : δ ≤ 1 := by linarith only [hd']
  have hpn := inverse_rate hn hr hμ hd hd₁ rate
  have hp : 0 < p := pos_of_mul_pos_left (zero_lt_one.trans_le hpn) (by positivity)
  have hinv : 1 / p ≤ n := (div_le_iff₀ hp).mpr (by rwa [mul_comm])
  refine (event_mono hp.le hp' ?_).trans
    (rip_failure S hn (zero_le_one.trans hμ) inc hp hp' hd hd₁ rate)
  exact fun _ => mt (geometry_of_rip S hr inc hp hp' hinv hd.le hd')

/-- The three deterministic scaling inequalities for frame extraction
hold with a common K = √n, uniformly over all rows and columns. -/
theorem Geometry.extraction_bounds [NeZero n] {S : CompactSVD M r} {Ω : Sample n n}
    (h : Geometry S μ p δ Ω) (hμ : 1 ≤ μ) :
    1 ≤ Real.sqrt n ∧ (∀ i, |weights Ω p i| ≤ Real.sqrt n) ∧
      1 ≤ Real.sqrt n * Real.sqrt (μ*r/n) := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast h.r_pos
  have hp := h.p_pos
  refine ⟨by simpa using Real.sqrt_le_sqrt hn, ?_, ?_⟩
  · intro i
    unfold weights
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      simpa only [Real.sqrt_div zero_le_one, Real.sqrt_one] using Real.sqrt_le_sqrt h.p_inv
    · rw [abs_zero]
      apply Real.sqrt_nonneg
  · rw [← Real.sqrt_mul (by positivity), mul_div_cancel₀ _ (by positivity)]
    simpa using Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hμ hr)

end Fast.Isometry
