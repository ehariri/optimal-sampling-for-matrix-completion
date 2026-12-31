import Fast.SumsTrees
import Fast.RawFrames
import Fast.DuhamelTaylor
import Fast.Constants

/-!
# From standard incoherence to the simultaneous event

The analytic constant in the mask expansion can be chosen once for
all dimensions. The Gevrey cost includes the factor of two in the update.
-/
noncomputable section
namespace Fast.Sums
open Fast.RawFrames Comparison Windows Numerics Recovery Coefficients Isometry
open Comparison.Canonical
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {n r K : ℕ} [NeZero n] {M : MatrixCompletion.Mat n n}
    {S : MatrixCompletion.CompactSVD M r} {Q : Jets n} {C μ p a θ δ η : ℝ}

theorem frame_test (H : Raw.Model ℂ (u S) K (μ*r/n) p θ) (hh : 0 < μ*r/n)
    (hk : 0 < K) (hc : 2 ≤ C) (hC : Atoms.Covers C) (ha : 0 < a) (h : ‖vector M‖ ≤ a)
    (hq : Agrees M Q) (k : ℕ) (s : Shape) (hs : 0 < s.roots) (hd : s.degree ≤ K)
    (left : Bool) (z : FrameIndex n) :
    Term p Gevrey.alpha C Raw.B θ n (order K s.degree) 1 s (fun Ω =>
      frameShape S (weights Ω p) (Real.sqrt (μ*r/n)) ((updates M p Q Ω a).eval k)
        s.roots left z s) := by
  have hd0 := hs.trans_le (Shape.roots_le s)
  obtain ⟨w,hw,he⟩ := Shape.unpack (rfl : s.roots = s.roots)
  obtain ⟨o,t,hb⟩ := RawFrames.frame S μ p left z hw
  have ht := Atoms.forest_prod (w := w) (fun i => all_trees H hc hC ha h hq k (w i) (hw i))
  rw [he] at ht
  refine Term.dominated (Atoms.forest H hh (by linarith : 0 ≤ C) o
    (order_pos hk hd0) rfl hd0 hd ht (gram S) t) ?_
  intro Ω
  have he' := hb Ω ((updates M p Q Ω a).eval k)
  rw [he] at he'
  exact he'


theorem fixed (H : Raw.Model ℂ (u S) K (μ*r/n) p θ)
    (hh : 0 < μ*r/n) (hr : 1 ≤ r) (hk : 0 < K) (hc : 2 ≤ C)
    (hC : Atoms.Covers C) (hq : Agrees M Q) (ht : Taylor M Q K C Gevrey.alpha) :
    FixedInputs S μ p Gevrey.alpha C Raw.B θ (array M p Q K) (updates M p Q) := by
  have good (a : ℝ) (k : ℕ) (ha : (a,k) ∈ casesList (vector M) S.σ K) :
      0 < a ∧ ‖vector M‖ ≤ a := by
    have l := (Finset.mem_filter.mp (mem_casesList.mp ha).1).2.1
    exact ⟨(norm_pos_iff.mpr (target_ne_zero S hr)).trans_le l,l⟩
  constructor
  · intro a k ha Ω
    exact valid ht (by linarith) (good a k ha).1 Ω p
  · intro a k ha
    exact tree_test H hk hc hC (good a k ha).1 (good a k ha).2 hq k
  · intro a k ha
    exact frame_test H hh hk hc hC (good a k ha).1 (good a k ha).2 hq k

structure Universal (C : ℝ) : Prop where
  size : 2 ≤ C
  cover : Atoms.Covers C
  taylor : ∀ (n : ℕ) [NeZero n] (M : MatrixCompletion.Mat n n) (K : ℕ),
      Taylor M (Duhamel.canonicalJets M) K C Gevrey.alpha

theorem universal : ∃ C, Universal C := by
  obtain ⟨A,ha,h⟩ := Duhamel.moment_growth
  obtain ⟨D,hd⟩ := Atoms.covers_exists
  let L := max A D
  have hlo : A ≤ L := le_max_left .. 
  have hhi : D ≤ L := le_max_right ..
  refine ⟨2*L, by linarith, hd.mono (by linarith), fun n _ M K => ?_⟩
  refine Duhamel.canonicalJets_taylor_of_moment (ha.trans hlo) (fun q => (h q).trans ?_) M K
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans ha) hlo _) (by positivity)


theorem inputs (U : Universal C) (H : Constants.Setup n r μ p C η δ θ)
    (inc : MatrixCompletion.Incoherent S μ) :
    Coefficients.Inputs S μ p Gevrey.alpha C Raw.B θ
      (array M p (Duhamel.canonicalJets M) (cutoff n)) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hr := H.rank_pos
  have hμ := H.incoherence
  have hh : 0 < μ*r/n := by positivity
  have h := RawFrames.model S hn hμ inc H.p_pos H.p_le H.small H.θ_pos.le H.rates.theta_le
  exact (fixed h hh hr H.positive U.size U.cover
    (Duhamel.canonicalJets_agree M) (U.taylor n M (cutoff n))).inputs

/-- Failure probability for all listed coefficient tests. The target
is arbitrary and fixed, and the polynomial is the actual spectral jet. -/
theorem failure (U : Universal C) (H : Constants.Setup n r μ p C η δ θ)
    (inc : MatrixCompletion.Incoherent S μ) :
    MaskAverage.probability p (fun Ω => ¬ Coefficients.Listed S μ p η
      (array M p (Duhamel.canonicalJets M) (cutoff n)) Ω) ≤ 1/(n:ℝ)^20 :=
  H.coefficient_failure (inputs U H inc)

end Fast.Sums
