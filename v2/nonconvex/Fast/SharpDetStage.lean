import Fast.SharpDetFrames
import Fast.GaussianRun

/-!
# Sharper leverage at every stage of the finite spectral routine

The ordinary stability induction has already been proved for the
algorithm. Its conclusions put the actual update in the neighborhood
where normalized coordinate tests transfer to the implementation.
The extra tests never change the estimate, the support frames or the
random starting block.
-/

open Fast.Recovery Fast.Numerics Fast.Isometry Fast.Comparison ContinuousLinearMap
open scoped InnerProduct RealInnerProductSpace
noncomputable section
namespace Fast.SharpDet

variable {n r k c K : ℕ} [NeZero n] {M : MatrixCompletion.Mat n n}
    {d : Run n} {g : Gaussian.Draw n r} {η μ C α : ℝ}
    {S : MatrixCompletion.CompactSVD M r} {B : Fin K → Sq (2*n)}

/-- The same two norm estimates and the same comparison radius used
to establish the ordinary one-step accuracy. -/
theorem local_input (h : d.Event) (k : ℕ) :
    op (d.input k - d.M) ≤ d.scale (k+1)/100 ∧
    op (d.X k - d.M) ≤ 6*d.scale (k+1) ∧
    op (d.input k - d.u k) ≤ d.b*d.scale (k+1) := by
  have hc := h.stable k
  have ha := h.scale_pos (k+1)
  have hres := (h.tail k).trans
    (mul_le_mul_of_nonneg_right (show d.ρ^2 ≤ d.ρ by
      rw [sq]; exact mul_le_of_le_one_right h.budget.ρ_nonneg h.budget.ρ_le_one) ha.le)
  have hb : ‖d.input k - d.u k‖ ≤ d.b * d.scale (k+1) := by
    rw [d.input_identity, add_sub_cancel_left]
    have hd := (perturbation_bound (Ω := d.Ω) h.p_pos h.p_le h.p_inv (d.X k - d.A k)).trans
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n))
    rw [d.half k] at hd
    have hs := (norm_add_le _ _).trans (add_le_add hd hres)
    linarith only [hs, mul_le_mul_of_nonneg_right h.budget.radius ha.le]
  refine ⟨?_,?_,(op_le _).trans hb⟩
  · linarith only [op_triangle (d.input k) (d.u k) d.M, h.shrink k, hb,
      mul_le_mul_of_nonneg_right h.b_hi ha.le]
  · linarith only [h.estimate_op hc, d.half k]

theorem start (u : Calculation d k c g) (h : d.Event)
    (hn : 4 ≤ n) (hc : n ≤ 2^c) (S : MatrixCompletion.CompactSVD M r)
    (ht : d.M = vector M)
    (hpass : k ∈ Windows.occupied S.σ (initial d.p d.data) →
      Gaussian.Pass ((d.scale (k+1))⁻¹ • action (d.input k)) g) :
    Nonempty (u.plus.Start u.P (1/(n:ℝ)^60)) := by
  obtain ⟨he,hx,_⟩ := local_input h k
  rw [ht] at he hx
  have ha := h.scale_pos (k+1)
  have ha' : 0 < initial d.p d.data := by simpa [Run.scale] using h.scale_pos 0
  by_cases hop : k ∈ Windows.occupied S.σ (initial d.p d.data)
  · have hp := hpass hop
    rw [u.normalized, inv_smul_smul₀ ha.ne'] at hp
    obtain ⟨b,hb,hg⟩ := hp ⟨u.sketch.leading,u.sketch.ordered⟩
    exact (Gaussian.chooseBand u b hb).sketch.start_physical u.plus S
      (by omega) hc ha u.normalized u.previous he hx (fun _ => hg)
  · exact u.sketch.start_physical u.plus S (by omega) hc ha u.normalized u.previous he hx
      (fun hocc => False.elim (hop ((Windows.mem_occupied ha').mpr hocc)))

theorem leakage (u : Calculation d k c g) (hn : 4 ≤ n)
    (hstart : Nonempty (u.plus.Start u.P (1/(n:ℝ)^60)))
    (hb : d.b = 1/(n:ℝ)^18) :
    ‖(off u.plus.U).comp u.core.L‖ ≤ d.b ∧ ‖(off u.plus.V).comp u.core.R‖ ≤ d.b := by
  obtain ⟨hs⟩ := hstart
  obtain ⟨h₁,h₂⟩ := u.plus.middle_leakage u.project (u.plus.weighted u.project hs) u.middle
  have hz := leakage_precision (show (4:ℝ) ≤ n by exact_mod_cast hn)
  obtain ⟨h₃,h₄⟩ := u.core.leakage u.middle hz.1
  rw [hb]
  have h := hz.2.1.trans hz.2.2.1
  exact ⟨(combine_leakage u.plus.left u.middle.left u.core.leftSupport.iso h₁ h₃).trans h,
    (combine_leakage u.plus.right u.middle.right u.core.rightSupport.iso h₂ h₄).trans h⟩

omit [NeZero n] in
theorem radius (b : Budget d η) : Real.sqrt n * d.b ≤ η := by
  have hn : (4:ℝ) ≤ n := by exact_mod_cast b.dimension
  have hp : (0:ℝ) < n := by linarith only [hn]
  have h : Real.sqrt n ≤ (n:ℝ) := Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith only [hn]⟩
  rw [b.radius]
  exact (mul_le_mul_of_nonneg_right h (show 0 ≤ 1/(n:ℝ)^18 by positivity)).trans
    ((show (n:ℝ) * (1/(n:ℝ)^18) = 1/(n:ℝ)^17 by field_simp).le.trans b.floor)


set_option maxHeartbeats 650000 in
theorem stage (u : Calculation d k c g) (h : d.Event) (budget : Budget d η)
    (ht : d.M = vector M) (hc : n ≤ 2^c)
    (hpass : k ∈ Windows.occupied S.σ (initial d.p d.data) →
      Gaussian.Pass ((d.scale (k+1))⁻¹ • action (d.input k)) g)
    (lin : Linearization d M B k) (hb : TestBudget d.w d.m (Real.sqrt n) η K)
    (hcoeff : Comparison.Coefficients S d.w d.m η B) (htest : Tests S η B) :
    Leverage S.V (rows n) (d.X (k+1)) ∧ Leverage S.U (cols n) (d.X (k+1)) := by
  have hl := leakage u budget.dimension (start u h budget.dimension hc S ht hpass) budget.radius
  have hy := NearbyInput.of_normalized (h.scale_pos (k+1)) u.normalized lin.normalized
    lin.symmetrized (local_input h k).2.2 h.b_hi
  constructor
  · let R := (u.core.R†).comp ((u.core.scalar.raw†).comp (onto u.core.L))
    apply leverage_rows (T := d.scale (k+1) • R) u.core.rightSupport.iso
    · rw [u.product, Core.out, map_smulₛₗ, conj_trivial, adjoint_comp, adjoint_comp,
        onto_adjoint, onto_adjoint, onto, comp_assoc, comp_assoc, comp_smul]
    · exact support_test (hy.right hcoeff hb u.plus) hb hcoeff.tree (second_contracts r)
        (radius budget) htest.right u.core.rightSupport.iso hl.2
  · let L := (u.core.L†).comp (u.core.scalar.raw.comp (onto u.core.R))
    apply leverage_columns (T := d.scale (k+1) • L) u.core.leftSupport.iso
    · rw [u.product, Core.out, onto, comp_assoc, comp_smul]
    · exact support_test (hy.left hcoeff hb u.plus) hb hcoeff.tree (first_contracts r)
        (radius budget) htest.left u.core.leftSupport.iso hl.1

variable {S₀ : MatrixCompletion.CompactSVD M d.r} {y : Gaussian.Seed n d.r}

theorem all_stages
    (hp : Parameters d S₀ μ η C α K) (geom : Geometry S₀ μ d.p d.δ d.Ω)
    (h : d.Event) (hc : n ≤ 2^c) (hf : 1/(n:ℝ)^17 ≤ η) (hη : 25*η ≤ d.η)
    (hcalc : Gaussian.Calculations d c y) (passes : Gaussian.Tests d S₀ y)
    {B : ℕ → Fin K → Sq (2*n)}
    (lin : ∀ k, Linearization d M (B k) k)
    (hcoeff : ∀ k, Comparison.Coefficients S₀ d.w d.m η (B k))
    (htest : ∀ k, Tests S₀ η (B k)) : Result S₀ d.X := by
  intro t ht
  obtain _|k := t
  · omega
  obtain ⟨h₁,h₂,h₃⟩ := local_input h k
  obtain ⟨u⟩ := hcalc k h₁ h₂ h₃
  exact stage u h (Budget.of_parameters hp geom hf hη) hp.target hc (passes k)
    (lin k) (hp.tests geom) (hcoeff k) (htest k)

end Fast.SharpDet
