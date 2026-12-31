import Fast.SharpDetStage
import Fast.EndToEnd

/-!
# Coordinate leverage on the full path

The adaptive initial scale and every later frame are controlled by
one deterministic list of normalized forest tests. The unmodified
recovery event provides the tree bounds and the local stability
estimates. No fresh observations or additional Gaussian tests appear.
-/

open Fast.Recovery Fast.Numerics Fast.Isometry Fast.Comparison Fast.Windows
open Fast.Comparison.Canonical Fast.Duhamel ContinuousLinearMap
open scoped InnerProduct Matrix
noncomputable section
namespace Fast.SharpDet

variable {n r K : ℕ} {M : MatrixCompletion.Mat n n} {S : MatrixCompletion.CompactSVD M r}
    {μ p C η δ θ α : ℝ} {Ω : Finset (Entry n)}

/-- The exact target satisfies the stronger bound deterministically,
including the case of full observation. -/
theorem full (S : MatrixCompletion.CompactSVD M r) :
    Result S (fun _ => vector M) := by
  have he : action (vector M) =
      (frame S.U).comp ((frame (Matrix.diagonal S.σ)).comp ((frame S.V)†)) :=
    ContinuousLinearMap.ext (target_svd S)
  have ht : (action (vector M))† =
      (frame S.V).comp (((frame (Matrix.diagonal S.σ))†).comp ((frame S.U)†)) := by
    rw [he, adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc]
  intro _ _
  constructor
  · apply leverage_rows (frame_isometry _ S.orthV) ht
    exact fun i => (true_frame _ _).trans (by linarith only [scale_pos S.V i])
  · apply leverage_columns (frame_isometry _ S.orthU) he
    exact fun i => (true_frame _ _).trans (by linarith only [scale_pos S.U i])

variable [NeZero n] {i : Input n} {Q : Jets n}

theorem observed_tests (geom : Geometry S μ p δ Ω) (hη : 0 ≤ η)
    {X : Fast.Coefficients.Family n K}
    {J : ℕ → ∀ q : ℕ, Sq (2*n)[×q]→L[ℝ] Sq (2*n)}
    {D : Sq (2*n) →ₗ[ℝ] Sq (2*n)} {T : Submodule ℝ (Sq (2*n))}
    (h : History S.σ (initial p (observe Ω (vector M)))
      (X Ω (initial p (observe Ω (vector M)))) J D T)
    (hl : Listed S η X Ω) (k : ℕ) :
    Tests S η (X Ω (initial p (observe Ω (vector M))) k) := by
  obtain ⟨ha,hk⟩ := observed_cases geom K
  exact ⟨fun i => h.forest ha S.positive hη (fun l ht => (hl _ l (hk l ht)).left i) k,
    fun i => h.forest ha S.positive hη (fun l ht => (hl _ l (hk l ht)).right i) k⟩

set_option maxHeartbeats 550000 in
theorem history_result {d : Run n} {c : ℕ} {z : Gaussian.Seed n d.r}
    {s : Process n K (Row (2*n))} {S₀ : MatrixCompletion.CompactSVD M d.r}
    (hp : Parameters d S₀ μ η C α K) (g : Geometry S₀ μ d.p d.δ d.Ω)
    (h : d.Event) (hc : n ≤ 2^c) (hf : 1/(n:ℝ)^17 ≤ η) (hη : 25*η ≤ d.η)
    (hcalc : Gaussian.Calculations d c z) (passes : Gaussian.Tests d S₀ z)
    (e : s.Expansion d C α) (f : ∀ k, Spectral.Model d M (s.B k) k)
    (hk : 2*Spectral.kernelConstant ≤ d.C)
    (hb : s.b = upperRight n) (hm : ∀ k i, s.B k i ∈ LinearMap.range (double n))
    (htay : LocalExpansion M d s)
    (family : ℝ → ℕ → Fin K → Sq (2*n))
    (select : family (initial d.p d.data) = s.B)
    (ht : ∀ a k, (a,k) ∈ casesList d.M S₀.σ K →
      Comparison.Coefficients S₀ d.w d.m η (family a k))
    (hs : ∀ a k, (a,k) ∈ casesList d.M S₀.σ K → Tests S₀ η (family a k)) :
    Result S₀ d.X := by
  have ha : 0 < initial d.p d.data := by simpa [Run.scale] using h.scale_pos 0
  have hh := history S₀ ha e f hb hm htay
  have h₁ (k : ℕ) (ht' : k ∈ tests S₀.σ (initial d.p d.data) K) :
      Comparison.Coefficients S₀ d.w d.m η (s.B k) := by
    rw [← select]
    exact ht _ _ (mem_casesList.mpr ⟨hp.listed g,ht'⟩)
  have h₂ (k : ℕ) (ht' : k ∈ tests S₀.σ (initial d.p d.data) K) :
      Tests S₀ η (s.B k) := by
    rw [← select]
    exact hs _ _ (mem_casesList.mpr ⟨hp.listed g,ht'⟩)
  have hn := hp.series.η_nonneg
  exact all_stages hp g h hc hf hη hcalc passes
    (fun k => (f k).linearization (h.scale_pos _) hk)
    (hh.coefficients ha hn h₁)
    (fun k => ⟨fun i => hh.forest ha S₀.positive hn (fun l hl => (h₂ l hl).left i) k,
      fun i => hh.forest ha S₀.positive hn (fun l hl => (h₂ l hl).right i) k⟩)

set_option maxHeartbeats 500000 in
theorem listed_event {c : ℕ} {y : Gaussian.Seed n i.r}
    (reg : Input.Regime i K C α) (geom : Geometry i.S i.μ i.p i.δ i.Ω)
    (t : Taylor i.M Q K C α) (hc : n ≤ 2^c)
    (h : (i.run Q K).Event)
    (hcalc : Gaussian.Calculations (i.run Q K) c y)
    (ht : Gaussian.Tests (i.run Q K) i.S y)
    (hl : Fast.Coefficients.Listed i.S i.μ i.p i.η (array i.M i.p Q K) i.Ω)
    (hs : Listed i.S i.η (array i.M i.p Q K) i.Ω) :
    Result i.S i.X := by
  have ha := i.positive geom
  exact history_result (d := i.run Q K) (S₀ := i.S) (s := i.process Q K)
    (M := i.M) (c := c) (z := y) (reg.parameters Q) geom h hc reg.floor le_rfl hcalc ht
    (i.expansion Q K ha reg.positive t) (i.model Q K ha) le_rfl rfl
    (array_mem i.M i.p Q K i.Ω i.start) (Input.local_expansion reg ha t)
    (array i.M i.p Q K i.Ω) rfl hl hs

set_option maxHeartbeats 500000 in
/-- The sharp bound holds for the actual rounded and factorized
program on the ordinary good event intersected with the sharper
finite coordinate tests. -/
theorem program {H : Type} (a : Quantized.Program n r H) (U : Sums.Universal C) (h : Constants.Setup n r μ p C η δ θ)
    {y : Gaussian.Seed n r}
    (hy : y ∈ SingleMask.good a S μ p η δ Ω)
    (hs : Listed S η (array M p (canonicalJets M) (cutoff n)) Ω)
    (he : (SingleMask.run a S μ p η δ Ω (Quantized.stream y)).Event)
    (hcalc : Geometry S μ p δ Ω → Gaussian.Calculations
      (SingleMask.run a S μ p η δ Ω (Quantized.stream y)) (Runtime.rounds n)
      (Quantized.stream y)) :
    Result S (a.output Ω (observe Ω (vector M)) (Quantized.stream y)) := by
  obtain ⟨geom,hl⟩ := Constants.of_accepted (S := S) (Q := canonicalJets M) (Ω := Ω)
    (μ := μ) (p := p) (δ := δ) (η := η)
    (fun b _ => (hy 0).1 (some b) (Finset.mem_univ _))
  let i := Constants.data S μ p η δ Ω (a.output Ω (observe Ω (vector M)) (Quantized.stream y))
  have ht : Gaussian.Tests (SingleMask.run a S μ p η δ Ω (Quantized.stream y)) S
      (Quantized.stream y) := fun k => (hy k).2
  exact listed_event (i := i) (Q := canonicalJets M) (c := Runtime.rounds n)
    (y := Quantized.stream y) (h.regime i rfl rfl rfl) geom (U.taylor n M (cutoff n))
    (Optimal.ready h).powers he (hcalc geom) ht hl hs

theorem accepted (U : Sums.Universal C) (h : Constants.Setup n r μ p C η δ θ)
    {y : Gaussian.Seed n r}
    (hy : y ∈ SingleMask.good (Optimal.algorithm p (Optimal.ready h)) S μ p η δ Ω)
    (hs : Listed S η (array M p (canonicalJets M) (cutoff n)) Ω) :
    Result S ((Optimal.algorithm p (Optimal.ready h)).output Ω
      (observe Ω (vector M)) (Quantized.stream y)) :=
  program _ U h hy hs (Optimal.event U h hy) (fun g => Optimal.calculations _ g _ _)

theorem estimate (U : Sums.Universal C) (h : Constants.Setup n r μ p C η δ θ)
    (hp : p ≠ 1) {y : Gaussian.Seed n r}
    (hy : y ∈ SingleMask.good (Optimal.algorithm p (Optimal.ready h)) S μ p η δ Ω)
    (hs : Listed S η (array M p (canonicalJets M) (cutoff n)) Ω) :
    Result S (Optimal.estimate r p Ω (observe Ω (vector M)) y) := by
  rw [Optimal.estimate, if_neg hp, dif_pos (Optimal.ready h)]
  exact accepted U h hy hs

end Fast.SharpDet
