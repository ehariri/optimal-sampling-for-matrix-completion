import Fast.RectEstimate
import Fast.LowerBound

/-!
# The physical recovery algorithm as a minimax decoder

Push the independent physical Gaussian stream forward to a law on full
trajectories for each mask and each zero-filled data matrix. Apply the
same measurable limit used in the lower bound. Both kernels are defined
before fixing a target. Their success bounds use the exact design law.
-/

noncomputable section
namespace Fast.RectMinimax
open MatrixCompletion MatrixCompletion.Minimax MeasureTheory Filter Topology
open LowerBound Gaussian Rect
open scoped Classical

attribute [local instance] LowerBound.rectMatSpace LowerBound.rectMatSingleton

variable {a b r k : ℕ} {M : Mat a b} {S : CompactSVD M r} {μ p : ℝ}

def rate : Design a b → ℝ
  | .bernoulli p _ _ => p
  | .fixed k _ => (k:ℝ) / (a*b:ℕ)

theorem rate_count (hk : k ≤ a*b) : rate (Design.fixed k hk) * (a*b:ℕ) = k := by
  change ((k:ℝ) / (a*b:ℕ)) * (a*b:ℕ) = k
  by_cases h : a*b = 0
  · rw [show k = 0 by omega]
    simp
  · exact div_mul_cancel₀ _ (by exact_mod_cast h)

theorem spend_eq (d : Design a b) : d.spend = rate d * (a*b:ℕ) := by
  cases d with
  | bernoulli p hp hp' => simp [Design.spend,rate]
  | fixed k hk => exact (rate_count hk).symm

theorem measurable_lift {N : ℕ} (v : Fin b ↪ Fin N) :
    Measurable (RectTrajectory.lift (r := r) v) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    measurable_pi_lambda _ fun l => ?_
  by_cases h : l ∈ Set.range v
  · obtain ⟨x,rfl⟩ := h
    simp only [RectTrajectory.lift_apply]
    fun_prop
  · simp only [RectTrajectory.lift_outside _ _ _ _ h]
    exact measurable_const

variable [NeZero (max a b)]

/-- Coordinate path of the estimator given the mask and the recorded data. -/
def path (r : ℕ) (p : ℝ) (Ω : Sample a b) (Z : Mat a b) (y : Seed b r) :
    LowerBound.Path a b :=
  fun k i j => estimate r p Ω (vec Z) y k (i,j)

theorem measurable_path (r : ℕ) (p : ℝ) (Ω : Sample a b) (Z : Mat a b) :
    Measurable (path r p Ω Z) := by
  refine measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun i =>
    measurable_pi_lambda _ fun j => ?_
  unfold path estimate
  split_ifs with hp h
  · exact measurable_const
  · simp only [RectTrajectory.output,RectTrajectory.lift_rounded]
    let u := left a b
    let v := right a b
    have hm := (Quantized.measurable_output (Trajectory.factoredProgram p h)
      (Ω.map (pair u v)) (pad u v (vec Z)) k).comp (measurable_lift v)
    exact (PiLp.continuous_apply 2 (fun _ => ℝ) (pair u v (i,j))).measurable.comp hm
  · exact measurable_const

theorem path_converges {Ω : Sample a b} {Z : Mat a b} {y : Seed b r}
    (h : Recovers S μ (estimate r p Ω (vec Z) y)) :
    Tendsto (path r p Ω Z y) atTop (𝓝 (fun i j => M i j)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  exact ((PiLp.continuous_apply 2 (fun _ : Phys a b => ℝ) (i,j)).tendsto _).comp h.2.1

def physical (b r : ℕ) : ProbabilityMeasure (Seed b r) :=
  ⟨sequenceLaw b r, inferInstance⟩

/-- The joint law of the whole trajectory, using one physical seed. -/
def procedure (r : ℕ) (p : ℝ) : Procedure a b :=
  fun Ω Z => (physical b r).map (measurable_path r p Ω Z).aemeasurable

/-- On convergent paths return the coordinate limit. On all other
paths return zero, as in the decoder used in the lower bound. -/
def decoder (r : ℕ) (p : ℝ) : Decoder a b :=
  asDecoder (procedure r p)

theorem convergence_probability (r : ℕ) (p : ℝ) (Ω : Sample a b) (M : Mat a b) :
    pathSuccess (procedure r p) M Ω =
      (sequenceLaw b r).real {y | Tendsto (path r p Ω (sampleProj Ω M) y)
        atTop (𝓝 (fun i j => M i j))} := by
  unfold pathSuccess procedure
  rw [ProbabilityMeasure.toMeasure_map,Measure.real,
    Measure.map_apply (measurable_path _ _ _ _) (measurable_path_success M)]
  rfl

theorem success_probability (r : ℕ) (p : ℝ) (Ω : Sample a b) (M : Mat a b) :
    success (decoder r p) M Ω =
      (sequenceLaw b r).real {y | LowerBound.limit (path r p Ω (sampleProj Ω M) y) =
        (fun i j => M i j)} := by
  unfold success decoder asDecoder procedure
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, Measure.real]
  change (Measure.map LowerBound.limit
    (Measure.map (path r p Ω (sampleProj Ω M)) (sequenceLaw b r))
    ({fun i j => M i j} : Set (Coordinates a b))).toReal = _
  rw [Measure.map_apply LowerBound.measurable_limit (measurableSet_singleton _),
    Measure.map_apply (measurable_path _ _ _ _) (LowerBound.measurable_limit
      (measurableSet_singleton _))]
  rfl

omit [NeZero (max a b)] in
theorem large_avg (d : Design a b) {E : Sample a b → Set (Seed b r)}
    (h : Large a b r (rate d) E) :
    1 - 1/((max a b:ℕ):ℝ)^10 ≤ d.law.avg (fun Ω => (sequenceLaw b r).real (E Ω)) := by
  cases d with
  | bernoulli p hp hp' => exact h.2.1
  | fixed m hm =>
    rw [Design.law,Law.avg_uniform]
    exact h.2.2 m hm (rate_count hm)

/-- Every accepted physical seed gives convergence on the actual
zero-filled observation record. -/
theorem path_success (d : Design a b) (h : Success S μ (rate d)) :
    1 - 1/((max a b:ℕ):ℝ)^10 ≤ d.law.avg (pathSuccess (procedure r (rate d)) M) := by
  obtain ⟨E,hE,hgood⟩ := h
  refine (large_avg d hE).trans (Finset.sum_le_sum fun Ω _ =>
    mul_le_mul_of_nonneg_left ?_ (d.law.nonneg Ω))
  rw [convergence_probability]
  refine measureReal_mono fun y hy => path_converges
    ((hgood Ω y hy).2.2 (vec (sampleProj Ω M)) ?_)
  rintro ⟨i,j⟩ hij
  change sampleProj Ω M i j = M i j
  exact if_pos hij

/-- For each fixed admissible target, the limit decoder succeeds at
least as often as the trajectory converges to that target. -/
theorem decoder_success (d : Design a b) (h : Success S μ (rate d)) :
    1 - 1/((max a b:ℕ):ℝ)^10 ≤ d.law.avg (success (decoder r (rate d)) M) :=
  (path_success d h).trans (Finset.sum_le_sum fun Ω _ =>
    mul_le_mul_of_nonneg_left (path_le _ _ _) (d.law.nonneg Ω))

theorem bernoulli_success (hp : 0 ≤ p) (hp' : p ≤ 1) (h : Success S μ p) :
    1 - 1/((max a b:ℕ):ℝ)^10 ≤
      MaskAverage.bernoulli p (success (decoder r p) M) :=
  decoder_success (.bernoulli p hp hp') h

theorem uniform_success (hk : k ≤ a*b) (h : Success S μ ((k:ℝ)/(a*b:ℕ))) :
    1 - 1/((max a b:ℕ):ℝ)^10 ≤
      MaskAverage.fixed k (success (decoder r ((k:ℝ)/(a*b:ℕ))) M) := by
  have ht := decoder_success (.fixed k hk) h
  rw [Design.law,Law.avg_uniform] at ht
  exact ht

omit [NeZero (max a b)] in
theorem target_nonempty (hr : 1 ≤ r) (hra : r ≤ a) (hrb : r ≤ b) (hμ : 1 ≤ μ) :
    Nonempty {X : Mat a b // Target r μ X} := by
  obtain ⟨F⟩ := rectangular_family hr hra hrb hμ
  obtain ⟨j⟩ := F.inhabited
  obtain ⟨T,hi,ht⟩ := F.admissible j
  exact ⟨⟨F.matrix j,LowerBound.rank_eq T ht,T,hi,ht⟩⟩

omit [NeZero (max a b)] in
theorem success_le_one (d : Design a b) (A : Decoder a b) (X : Mat a b) :
    d.law.avg (success A X) ≤ 1 := by
  rw [← d.law.total]
  exact Finset.sum_le_sum fun Ω _ =>
    mul_le_of_le_one_right (d.law.nonneg Ω) measureReal_le_one

/-- The same decoder works on the entire condition-number-one class.
The measurable subset witnessing success may vary with the fixed target. -/
theorem upper (d : Design a b) (hr : 1 ≤ r) (hra : r ≤ a) (hrb : r ≤ b)
    (hμ : 1 ≤ μ)
    (h : ∀ (M : Mat a b) (S : CompactSVD M r), Incoherent S μ → Success S μ (rate d)) :
    1 - 1/((max a b:ℕ):ℝ)^10 ≤ minimax d r μ := by
  haveI : Nonempty {X : Mat a b // Target r μ X} := target_nonempty hr hra hrb hμ
  unfold minimax
  refine le_trans ?_ (le_ciSup ?_ (decoder r (rate d)))
  · apply le_ciInf
    rintro ⟨X,_,T,hi,_⟩
    exact decoder_success d (h X T hi)
  · refine ⟨1, ?_⟩
    rintro _ ⟨A,rfl⟩
    obtain ⟨Z⟩ := target_nonempty hr hra hrb hμ
    refine (ciInf_le ?_ Z).trans (success_le_one d A Z.val)
    refine ⟨0, ?_⟩
    rintro _ ⟨X,rfl⟩
    exact success_nonneg d A X.val

end Fast.RectMinimax
