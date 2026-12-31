import Fast.WindowsJet
import Fast.WindowsDiagonal
import Fast.ComparisonAnalytic

/-!
# From one local Taylor bound per filter to infinite-horizon tests

The ideal responses are specified by the same spectral models used
for the comparison theorem. On physical perturbations we require a
Taylor bound in an arbitrary neighborhood at each stage. Agreement
between stages is proved from the filters, without a cross-stage
analytic assumption. The coefficients themselves need only satisfy
the extracted recurrence and be real dilations.
-/

open Fast.Recovery Fast.Numerics Fast.Isometry Fast.Comparison Fast.Comparison.Spectral
open Fast.Gevrey Filter Topology
open scoped Classical
noncomputable section
namespace Fast.Windows

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 500000

variable {n r k l K : ℕ} {M : MatrixCompletion.Mat n n} {a C α μ η : ℝ}
    {s : Process n K (Row (2*n))} {d : Run n}

/-- Full evaluation of the physical Taylor polynomial. -/
theorem full_scale {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (a : ℝ) (Q : ∀ q : ℕ, A[×q]→L[ℝ] A) (K : ℕ) (Z : A) :
    full (jet a Q) K Z = a • full Q K (a⁻¹ • Z) := by
  rw [full, full, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [jet, ContinuousMultilinearMap.smul_apply,
    (Q q).map_smul_univ (fun _ => a⁻¹) (fun _ => Z),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, smul_smul]

def output (M : MatrixCompletion.Mat n n) (d : Run n) (k : ℕ) (Z : Sq (2*n)) :=
  double n (d.F k (vector M + (upperRight n).extract Z) - vector M)

def doubledMask (d : Run n) :=
  (double n).comp ((perturbation d.Ω d.p).comp (upperRight n).extract)

private theorem smul_zero_sq (c : ℝ) (n : ℕ) : c • (0 : Sq n) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_zero]

variable [NeZero n] {S : MatrixCompletion.CompactSVD M d.r}

/-- A Taylor estimate locally at the normalized target. The constant
can vary with the scale. Only real dilation directions are necessary. -/
def LocalExpansion (M : MatrixCompletion.Mat n n) (d : Run n)
    (s : Process n K (Row (2*n))) : Prop :=
  ∀ k, let a := d.scale (k+1)
    TaylorOn (LinearMap.range (double n)) K (s.Q k) (fun Z => a⁻¹ • output M d k (a • Z))

theorem LocalExpansion.physical (h : LocalExpansion M d s)
    (ha : 0 < d.scale (k+1)) :
    TaylorOn (LinearMap.range (double n)) K (jet (d.scale (k+1)) (s.Q k)) (output M d k) := by
  obtain ⟨b,hb,he⟩ := h k
  let a := d.scale (k+1)
  have ha' : 0 < a := ha
  have ht : Tendsto (fun Z : Sq (2*n) => a⁻¹ • Z) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero_sq] using ((continuous_const.smul continuous_id : Continuous
      (fun Z : Sq (2*n) => a⁻¹ • Z)).tendsto 0)
  refine ⟨a * b * (a⁻¹)^(K+1),by positivity,?_⟩
  filter_upwards [ht.eventually he] with Z hZ hz
  have hu := hZ ((LinearMap.range (double n)).smul_mem a⁻¹ hz)
  change ‖a⁻¹ • output M d k (a • a⁻¹ • Z) - full (s.Q k) K (a⁻¹ • Z)‖ ≤
    b * ‖a⁻¹ • Z‖^(K+1) at hu
  rw [smul_inv_smul₀ ha'.ne'] at hu
  have hv := mul_le_mul_of_nonneg_left hu ha'.le
  rw [norm_smul a⁻¹ Z, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow] at hv
  conv_lhs at hv => lhs; rw [← show ‖a‖ = a by rw [Real.norm_eq_abs, abs_of_pos ha']]
  rw [← norm_smul, smul_sub, smul_inv_smul₀ ha'.ne'] at hv
  rw [full_scale]
  change ‖output M d k Z - a • full (s.Q k) K (a⁻¹ • Z)‖ ≤ _
  exact hv.trans_eq (by ring)

/-- The clean-filter agreement needed for composition follows from
the actual target singular values and the physical response formula. -/
theorem output_agrees (S : MatrixCompletion.CompactSVD M d.r)
    (f : ∀ k, Model d M (s.B k) k)
    (ha : 0 < initial d.p d.data)
    (hk : ¬ Transition S.σ (initial d.p d.data) k)
    (hl : ¬ Transition S.σ (initial d.p d.data) l)
    (he : retainedRank S.σ (initial d.p d.data) k = retainedRank S.σ (initial d.p d.data) l) :
    output M d k =ᶠ[𝓝 (0 : Sq (2*n))] output M d l := by
  have ht : Tendsto (fun Z => vector M + (upperRight n).extract Z) (𝓝 0) (𝓝 (vector M)) := by
    simpa using (continuous_const.add (upperRight n).extract.continuous_of_finiteDimensional :
      Continuous (fun Z => vector M + (upperRight n).extract Z)).tendsto 0
  filter_upwards [ht.eventually (local_filtered S ha hk hl he)] with Z hZ
  let X := vector M + (upperRight n).extract Z
  have h₀ : d.F k X = d.F l X := by
    apply dil_injective
    rw [← (f k).response, ← (f l).response]
    exact hZ _ _ ((f k).input X) ((f l).input X)
  exact congrArg (fun Y => double n (Y - vector M)) h₀

theorem history (S : MatrixCompletion.CompactSVD M d.r)
    (ha : 0 < initial d.p d.data)
    (e : s.Expansion d C α) (f : ∀ k, Model d M (s.B k) k)
    (hb : s.b = upperRight n) (hm : ∀ k i, s.B k i ∈ LinearMap.range (double n))
    (ht : LocalExpansion M d s) :
    History S.σ (initial d.p d.data) s.B s.Q (doubledMask d) (LinearMap.range (double n)) := by
  have hp (j : ℕ) : 0 < d.scale (j+1) := step_pos ha j
  refine ⟨hm, ?_, ?_, ?_⟩
  · intro j i
    have eq := e.recursion j i
    rw [hb] at eq
    obtain ⟨Y,hY⟩ := hm (j+1) i
    rw [← hY,extract_double] at eq
    rw [← hY,eq,map_smul]
    rfl
  · intro u v hu hv he D hd j hj
    exact (ht.physical (hp u)).congr (ht.physical (hp v)) (output_agrees S f ha hu hv he) hd hj.le
  · intro j hj
    have hy : d.F j (vector M) = vector M := by
      apply dil_injective
      rw [← (f j).response, full_filtered S (hp j) hj ((f j).input _), (f j).input]
    have h := (ht j).constant
    simpa only [output,smul_zero_sq,map_zero,add_zero,hy,sub_self] using h

/-- A direct finite-list constructor for the one-mask recovery event.
No agreement or vanishing condition is assumed for the coefficients. -/
theorem finite_event_of_taylor
    (h : Parameters d S μ η C α K) (g : Geometry S μ d.p d.δ d.Ω)
    (e : s.Expansion d C α) (f : ∀ k, Model d M (s.B k) k)
    (hk : 2*kernelConstant ≤ d.C)
    (hb : s.b = upperRight n) (hm : ∀ k i, s.B k i ∈ LinearMap.range (double n))
    (htay : LocalExpansion M d s)
    (family : ℝ → ℕ → Fin K → Sq (2*n))
    (select : family (initial d.p d.data) = s.B)
    (ht : ∀ a k, (a,k) ∈ casesList d.M S.σ K → Coefficients S d.w d.m η (family a k))
    (z : d.X 0 = 0) (hi : Successful d η) : d.Event := by
  have ha : 0 < initial d.p d.data := by simpa [Run.scale] using h.scale_pos g 0
  exact finite_event h g e f hk (history S ha e f hb hm htay) family select ht z hi

end Fast.Windows
