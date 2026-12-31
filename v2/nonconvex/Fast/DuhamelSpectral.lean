import Fast.DuhamelDerivative
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Eigenvalue action and support of the spectral derivative

The Fourier definition gives exactly the scalar response on every
eigenvector. The derivative kills any change confined to a reducing block
whose norm is strictly below the lower threshold. No separation from the
complementary spectrum is required.
-/

noncomputable section
namespace Fast.Duhamel
open NormedSpace MeasureTheory Gevrey Filter
open scoped Topology

section Wave
variable {A : Type*} [CStarAlgebra A] {N Z Q : A}

theorem wave_intertwine (h : N * Q = Q * Z) (t : ℝ) :
    wave N t * Q = Q * wave Z t := by
  let X := t • (Complex.I • N)
  let Y := t • (Complex.I • Z)
  have xy : X * Q = Q * Y := by simp only [X, Y, smul_mul_assoc, mul_smul_comm, h]
  have hp (n : ℕ) : X^n * Q = Q * Y^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ' Y, mul_assoc, ih, ← mul_assoc, xy, mul_assoc]
  change exp ℝ X * Q = Q * exp ℝ Y
  rw [exp_eq_tsum, ← (expSeries_summable' (𝕂 := ℝ) X).tsum_mul_right Q,
    ← (expSeries_summable' (𝕂 := ℝ) Y).tsum_mul_left Q]
  simp only [smul_mul_assoc, mul_smul_comm, hp]

@[simp] theorem wave_base_zero (t : ℝ) : wave (0 : A) t = 1 := by simp [wave]

/-- An exponential on a fixed support equals identity plus a change on
that same support, of norm at most two. -/
theorem wave_slot [Nontrivial A] (hN : IsSelfAdjoint N)
    (hl : Q * N = N) (hr : N * Q = N) (t : ℝ) :
    ∃ D : A, Q*D*Q = D ∧ ‖D‖ ≤ 2 ∧ wave N t = 1 + D := by
  have l := wave_intertwine (N := 0) (Q := 1-Q) (Z := N) (by rw [zero_mul,
      sub_mul, one_mul, hl, sub_self]) t
  have r := wave_intertwine (N := N) (Q := 1-Q) (Z := 0) (by rw [mul_zero,
      mul_sub, mul_one, hr, sub_self]) t
  rw [wave_base_zero, one_mul, sub_mul, one_mul] at l
  rw [wave_base_zero, mul_one, mul_sub, mul_one] at r
  have hl' : Q * (wave N t - 1) = wave N t - 1 := by
    rw [mul_sub, mul_one]
    have ht := congrArg (fun z => wave N t - z - Q) l
    convert ht.symm using 1 <;> abel_nf
  have hr' : (wave N t - 1) * Q = wave N t - 1 := by
    rw [sub_mul, one_mul]
    have ht := congrArg (fun z => wave N t - z - Q) r
    convert ht using 1 <;> abel_nf
  refine ⟨wave N t - 1, by rw [hl', hr'], ?_, by abel⟩
  refine (norm_sub_le ..).trans ?_
  rw [wave_norm hN, norm_one]
  norm_num

theorem response_intertwine [Nontrivial A] (hN : IsSelfAdjoint N) (hZ : IsSelfAdjoint Z)
    (h : N * Q = Q * Z) : response N * Q = Q * response Z := by
  have hn : Integrable (fun t => ghat t • wave N t) :=
    term_integrable hN hN 0 (fun _ => 0)
  have hz : Integrable (fun t => ghat t • wave Z t) :=
    term_integrable hZ hZ 0 (fun _ => 0)
  rw [response, response, add_mul, mul_add, h,
    ← integral_mul_const_of_integrable hn, ← integral_const_mul_of_integrable hz]
  simp only [smul_mul_assoc, mul_smul_comm, wave_intertwine h]

end Wave

section Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N : H →L[ℂ] H} {v : H} {x : ℝ}

theorem wave_eigen (he : N v = (x : ℂ) • v) (t : ℝ) :
    wave N t v = Complex.exp (Complex.I * t * x) • v := by
  let X := t • (Complex.I • N)
  let c := Complex.I * t * x
  have hx : X v = c • v := by
    simp only [X, c, ContinuousLinearMap.smul_apply, he, ← Complex.coe_smul, smul_smul]
    rw [mul_comm (t : ℂ) Complex.I, mul_assoc]
  have hp (n : ℕ) : (X^n) v = c^n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, hx, smul_smul, pow_succ]
  let E := ContinuousLinearMap.apply ℂ H v
  change E (exp ℝ X) = Complex.exp c • v
  rw [Complex.exp_eq_exp_ℂ, exp_eq_exp ℝ ℂ, exp_eq_tsum, exp_eq_tsum,
    E.map_tsum (expSeries_summable' (𝕂 := ℂ) X),
    ← Summable.tsum_smul_const (expSeries_summable' (𝕂 := ℂ) c)]
  apply tsum_congr
  intro n
  rw [map_smul]
  change _ • (X^n) v = _
  rw [hp, smul_smul, smul_eq_mul]

variable [Nontrivial H]

theorem response_eigen (hN : IsSelfAdjoint N) (he : N v = (x : ℂ) • v) :
    response N v = (f x : ℂ) • v := by
  have hn : Integrable (fun t => ghat t • wave N t) :=
    term_integrable hN hN 0 (fun _ => 0)
  let E := ContinuousLinearMap.apply ℂ H v
  change N v + E (∫ t : ℝ, ghat t • wave N t) = _
  rw [he, ← E.integral_comp_comm hn]
  change _ + (∫ t : ℝ, (ghat t • wave N t) v) = _
  simp only [ContinuousLinearMap.smul_apply, wave_eigen he, smul_smul]
  rw [integral_smul_const, filter_inversion, ← add_smul, g, Complex.ofReal_sub]
  congr 1
  ring

variable [FiniteDimensional ℂ H]

theorem response_small (hN : IsSelfAdjoint N) (hn : ‖N‖ ≤ 1) : response N = 0 := by
  let b := hN.isSymmetric.eigenvectorBasis rfl
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro i
  let x := hN.isSymmetric.eigenvalues rfl i
  have he : N (b i) = (x : ℂ) • b i := hN.isSymmetric.apply_eigenvectorBasis rfl i
  have hb := N.le_opNorm (b i)
  rw [he, norm_smul, b.norm_eq_one, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at hb
  change response N (b i) = 0
  rw [response_eigen hN he, f_zero (hb.trans hn), Complex.ofReal_zero, zero_smul]


variable {Q B : H →L[ℂ] H}

/-- Projection onto the discarded block, with no condition on the
spectrum in the complementary block. -/
structure Discard (N Q : H →L[ℂ] H) : Prop where
  self : IsSelfAdjoint Q
  idem : Q*Q = Q
  invariant : N * Q = Q * N
  small : ‖N * Q‖ < 1

theorem response_reduce (hN : IsSelfAdjoint N) (hq : Discard N Q) :
    response N * Q = 0 := by
  have hs : IsSelfAdjoint (N*Q) := by
    rw [IsSelfAdjoint, star_mul, hq.self.star_eq, hN.star_eq, hq.invariant]
  have ht : N * Q = Q * (N*Q) := by
    rw [← mul_assoc, ← hq.invariant, mul_assoc, hq.idem]
  rw [response_intertwine hN hs ht, response_small hs hq.small.le, mul_zero]

theorem response_inactive (hN : IsSelfAdjoint N) (hq : Discard N Q)
    (hB : IsSelfAdjoint B) (hl : Q * B = B) (hr : B * Q = B)
    (hs : ‖(N+B) * Q‖ < 1) : response (N+B) = response N := by
  have hq' : Discard (N+B) Q :=
    ⟨hq.self, hq.idem, by rw [add_mul, mul_add, hq.invariant, hl, hr], hs⟩
  have hn : N * (1-Q) = (1-Q) * N := by
    rw [mul_sub, sub_mul, mul_one, one_mul, hq.invariant]
  have hb : (N+B) * (1-Q) = (1-Q) * N := by
    rw [add_mul, hn, mul_sub B, mul_one, hr, sub_self, add_zero]
  have ht := (response_intertwine (hN.add hB) hN hb).trans
    (response_intertwine hN hN hn).symm
  rw [mul_sub, mul_sub, mul_one, mul_one, response_reduce hN hq,
    response_reduce (hN.add hB) hq', sub_zero, sub_zero] at ht
  exact ht

theorem linear_inactive (hN : IsSelfAdjoint N) (hq : Discard N Q)
    (hB : IsSelfAdjoint B) (hl : Q * B = B) (hr : B * Q = B) : linear hN B = 0 := by
  have hc : Continuous (fun t : ℝ => ‖(N+t • B)*Q‖) := by fun_prop
  have hs : ∀ᶠ t : ℝ in 𝓝 0, ‖(N+t • B)*Q‖ < 1 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using hq.small))
  have he : (fun t : ℝ => response (N+t • B)) =ᶠ[𝓝 0] fun _ => response N := by
    filter_upwards [hs] with t ht
    exact response_inactive hN hq (IsSelfAdjoint.smul (show IsSelfAdjoint t from star_trivial t) hB)
      (by rw [mul_smul_comm, hl]) (by rw [smul_mul_assoc, hr]) ht
  exact (hasDeriv hN hB).unique ((hasDerivAt_const (0 : ℝ) (response N)).congr_of_eventuallyEq he)

/-- The right side only sees the part of the perturbation incident to
the retained spaces. This is the tangent projection on a dilation. -/
theorem projected {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {T : (H →L[ℂ] H) →L[ℂ] F} (hT : Ideal T)
    (hN : IsSelfAdjoint N) (hq : Discard N Q) (hB : IsSelfAdjoint B) :
    ‖T (linear hN B)‖ ≤ (moment 1 + 1) * ‖T (B - Q*B*Q)‖ := by
  have ha : IsSelfAdjoint (Q*B*Q) := by
    rw [IsSelfAdjoint, star_mul, star_mul, hq.self.star_eq, hB.star_eq, mul_assoc]
  have he := linear_inactive hN hq ha
    (by rw [← mul_assoc, ← mul_assoc, hq.idem]) (by rw [mul_assoc, hq.idem])
  simpa only [map_sub, he, map_zero, sub_zero] using linear_ideal hT hN (B-Q*B*Q)

end Spectral
end Fast.Duhamel
