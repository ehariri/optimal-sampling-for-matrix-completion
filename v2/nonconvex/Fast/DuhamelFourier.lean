import Fast.DuhamelBase
import Fast.GevreyFourier

/-!
# Fourier-integrated polynomial coefficients

The scalar function is the Gevrey filter from Fast.GevreyFourier. No
smallness, spectral gap, rank or commutativity of the perturbation is used.
The terminal operator in `kernel` distinguishes the coefficients from the
remainder. The difference between the base N and base zero eliminates the
all-identity word exactly, including the degree-one correction.
-/
noncomputable section
namespace Fast.Duhamel
open MeasureTheory Gevrey
open scoped Nat

def moment (q : ℕ) : ℝ := (∫ t : ℝ, |t|^q * ‖ghat t‖) / (q ! : ℝ)

theorem moment_nonneg (q : ℕ) : 0 ≤ moment q := by
  unfold moment
  exact div_nonneg (integral_nonneg fun t => by positivity) (by positivity)

theorem moment_growth : ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, moment q ≤ C^(q+1) * (q ! : ℝ)^alpha := by
  obtain ⟨C,hC,h⟩ := fourier_moments
  exact ⟨C,hC,fun q => (h q).2⟩

variable {A : Type*} [CStarAlgebra A] [Nontrivial A] {N Z : A}

def kernel (N Z : A) (q : ℕ) (b : Fin q → A) : A :=
  ∫ t : ℝ, ghat t • term N Z q b t

theorem term_integrable (hN : IsSelfAdjoint N) (hZ : IsSelfAdjoint Z)
    (q : ℕ) (b : Fin q → A) : Integrable (fun t : ℝ => ghat t • term N Z q b t) := by
  refine ((integrable_fourier_moment q).mul_const
    ((∏ i, ‖b i‖) / (q ! : ℝ))).mono'
    (continuous_ghat.smul (term_continuous ..)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t => by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (term_bound hN hZ q b t)
      (norm_nonneg _)).trans_eq (by ring)

private theorem integrate_estimate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℝ → F} (q : ℕ) (b : ℝ)
    (h : ∀ t, ‖f t‖ ≤ |t|^q / (q ! : ℝ) * b) :
    ‖∫ t, ghat t • f t‖ ≤ moment q * b := by
  refine (norm_integral_le_of_norm_le
    ((integrable_fourier_moment q).mul_const (b / (q ! : ℝ))) ?_).trans_eq ?_
  · exact Filter.Eventually.of_forall fun t => by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (h t) (norm_nonneg _)).trans_eq (by ring)
  · rw [integral_mul_const, moment]
    ring

theorem kernel_bound (hN : IsSelfAdjoint N) (hZ : IsSelfAdjoint Z)
    (q : ℕ) (b : Fin q → A) :
    ‖kernel N Z q b‖ ≤ moment q * ∏ i, ‖b i‖ :=
  integrate_estimate q _ (term_bound hN hZ q b)

theorem kernel_ideal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {T : A →L[ℂ] F} (hT : Ideal T) (hN : IsSelfAdjoint N) (hZ : IsSelfAdjoint Z)
    (q : ℕ) (B : A) :
    ‖T (kernel N Z (q+1) (fun _ => B))‖ ≤ moment (q+1) * (‖T B‖ * ‖B‖^q) := by
  rw [kernel, ← T.integral_comp_comm (term_integrable hN hZ _ _)]
  simp only [map_smul]
  exact integrate_estimate (f := fun t => T (term N Z (q+1) (fun _ => B) t))
    (q+1) _ (term_ideal hT hN hZ q B)

theorem kernel_split (hN : IsSelfAdjoint N) (B : A) (hZ : IsSelfAdjoint (N+B))
    (q : ℕ) :
    kernel N (N+B) q (fun _ => B) =
      kernel N N q (fun _ => B) + kernel N (N+B) (q+1) (fun _ => B) := by
  simp only [kernel, term_split N B q, Pi.add_apply, smul_add]
  exact integral_add (term_integrable hN hN _ _) (term_integrable hN hZ _ _)

/-- The continuous multilinear map before removing the all-identity slot. -/
def kernelMap (hN : IsSelfAdjoint N) (hZ : IsSelfAdjoint Z) (q : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin q => A) A :=
  let f : MultilinearMap ℂ (fun _ : Fin q => A) A := {
    toFun := kernel N Z q
    map_update_add' := by
      intro d b i x y
      have hd : d = instDecidableEqFin q := Subsingleton.elim _ _
      subst d
      simp only [kernel, term_add, Pi.add_apply, smul_add]
      exact integral_add (term_integrable hN hZ _ _) (term_integrable hN hZ _ _)
    map_update_smul' := by
      intro d b i c x
      have hd : d = instDecidableEqFin q := Subsingleton.elim _ _
      subst d
      simp only [kernel, term_smul, Pi.smul_apply, smul_comm _ c, integral_smul] }
  f.mkContinuous (moment q) (kernel_bound hN hZ q)

theorem kernelMap_norm (hN : IsSelfAdjoint N) (hZ : IsSelfAdjoint Z) (q : ℕ) :
    ‖kernelMap hN hZ q‖ ≤ moment q :=
  ContinuousMultilinearMap.opNorm_le_bound (moment_nonneg _) (kernel_bound hN hZ q)

omit [Nontrivial A] in
/-- Scalar normalization of the ordered simplex when every slot is identity. -/
theorem term_zero (q : ℕ) (b : Fin q → A) (t : ℝ) :
    term 0 0 q b t = ((Complex.I * t)^q / (q ! : ℂ)) • (List.ofFn b).prod := by
  induction q generalizing t with
  | zero => simp [term, wave]
  | succ q ih =>
    let c : ℂ := (Complex.I * t)^(q+1) / (q ! : ℂ)
    have e (s : ℝ) : wave (0 : A) ((1-s)*t) * (t • (Complex.I • b 0)) *
        term 0 0 q (Fin.tail b) (s*t) = s^q • (c • (List.ofFn b).prod) := by
      rw [ih, show wave (0 : A) ((1-s)*t) = 1 by simp [wave], one_mul,
        ← Complex.coe_smul, ← Complex.coe_smul, List.ofFn_succ, List.prod_cons,
        smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
      congr 1
      unfold c
      push_cast
      ring
    rw [term, insertOp]
    simp_rw [e]
    rw [intervalIntegral.integral_smul_const, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero q), sub_zero, ← Complex.coe_smul, smul_smul]
    congr 1
    unfold c
    rw [Nat.factorial_succ]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

omit [Nontrivial A] in
theorem kernel_zero (q : ℕ) (b : Fin q → A) :
    kernel 0 0 q b = (if q = 1 then (-1 : ℂ) else 0) • (List.ofFn b).prod := by
  unfold kernel
  simp only [term_zero, smul_smul]
  rw [integral_smul_const]
  congr 1
  have h := identity_cancellation q
  have he : (fun t : ℝ => ghat t * ((Complex.I * t)^q / (q ! : ℂ))) =
      fun t : ℝ => (Complex.I * t)^q * ghat t * (q ! : ℂ)⁻¹ := by
    funext t
    ring
  rw [he, integral_mul_const, eq_neg_of_add_eq_zero_left h]
  by_cases hq : q = 1 <;> simp [hq]


/-- Fourier functional calculus for f(x)=x+g(x). -/
def response (N : A) : A := N + ∫ t : ℝ, ghat t • wave N t

/-- The ordered Taylor coefficient, with the identity word removed before
any norm estimate. This works at every order, including zero. -/
def coeff (hN : IsSelfAdjoint N) (q : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin q => A) A :=
  kernelMap hN hN q - kernelMap (N := (0 : A)) (Z := 0) (by simp) (by simp) q

theorem coeff_apply (hN : IsSelfAdjoint N) (q : ℕ) (b : Fin q → A) :
    coeff hN q b = kernel N N q b - kernel 0 0 q b := rfl

theorem coeff_norm (hN : IsSelfAdjoint N) (q : ℕ) : ‖coeff hN q‖ ≤ 2 * moment q := by
  rw [coeff, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (kernelMap_norm ..) (kernelMap_norm ..))

theorem coeff_const (hN : IsSelfAdjoint N) (b : Fin 0 → A) :
    coeff hN 0 b = response N - N := by
  rw [coeff_apply, kernel_zero]
  simp [response, kernel, term]

/-- Exact remainder starting at order q. The linear part is still present
when only the constant term has been subtracted. -/
def residual (N B : A) (q : ℕ) :=
  kernel N (N+B) q (fun _ => B) + if q ≤ 1 then B else 0

omit [Nontrivial A] in
theorem residual_zero (N B : A) :
    response (N+B) - N = residual N B 0 := by
  simp only [response, residual, kernel, term, zero_le_one, if_true]
  abel

theorem residual_split (hN : IsSelfAdjoint N) (B : A) (hZ : IsSelfAdjoint (N+B)) (q : ℕ) :
    residual N B q = coeff hN q (fun _ => B) + residual N B (q+1) := by
  rw [residual, residual, kernel_split hN B hZ, coeff_apply, kernel_zero]
  match q with
  | 0 => simp; abel
  | 1 => simp [List.ofFn_succ]; abel
  | q+2 => simp

/-- Full finite expansion on a self-adjoint line. -/
theorem expansion (hN : IsSelfAdjoint N) (B : A) (hZ : IsSelfAdjoint (N+B)) (m : ℕ) :
    response (N+B) - N - (∑ q ∈ Finset.range m, coeff hN q (fun _ => B)) =
      residual N B m := by
  induction m with
  | zero => simpa using residual_zero N B
  | succ m ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, residual_split hN B hZ m, add_sub_cancel_left]

theorem residual_norm (hN : IsSelfAdjoint N) (B : A) (hZ : IsSelfAdjoint (N+B)) (m : ℕ) :
    ‖residual N B (m+1)‖ ≤ (moment (m+1) + 1) * ‖B‖^(m+1) := by
  rw [residual, add_mul, one_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · simpa using kernel_bound hN hZ (m+1) (fun _ => B)
  · split
    · have : m = 0 := by omega
      simp [this]
    · simp

/-- Dimension- and spectrum-independent bounds with the same scalar
Gevrey exponent as in the Fourier estimate. -/
theorem finite_expansion_of_moment {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ q : ℕ, moment q ≤ C^(q+1) * (q ! : ℝ)^alpha) :
    ∀ (N : A) (hN : IsSelfAdjoint N) (m : ℕ),
      ‖coeff hN m‖ ≤ (2*C)^(m+1) * (m ! : ℝ)^alpha ∧
      ∀ B : A, IsSelfAdjoint (N+B) →
        ‖response (N+B) - N - (∑ q ∈ Finset.range (m+1), coeff hN q (fun _ => B))‖ ≤
          (2*C)^(m+2) * ((m+1)! : ℝ)^alpha * ‖B‖^(m+1) := by
  have base (q : ℕ) : 1 ≤ C^(q+1) * (q ! : ℝ)^alpha :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC)
      (Real.one_le_rpow (by exact_mod_cast Nat.factorial_pos q) alpha_pos.le)
  have more (q : ℕ) : 2 * (C^(q+1) * (q ! : ℝ)^alpha) ≤
      (2*C)^(q+1) * (q ! : ℝ)^alpha := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _)) (zero_le_one.trans (base _))
  intro N hN m
  constructor
  · exact (coeff_norm hN m).trans ((mul_le_mul_of_nonneg_left (h m)
      (by norm_num : 0 ≤ (2 : ℝ))).trans (more m))
  · intro B hZ
    rw [expansion hN B hZ]
    refine (residual_norm hN B hZ m).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine (add_le_add (h _) (base (m+1))).trans ?_
    rw [← two_mul]
    exact more (m+1)

/-- Dimension- and spectrum-independent bounds with the same scalar
Gevrey exponent as in the Fourier estimate. -/
theorem finite_expansion :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : A) (hN : IsSelfAdjoint N) (m : ℕ),
      ‖coeff hN m‖ ≤ C^(m+1) * (m ! : ℝ)^alpha ∧
      ∀ B : A, IsSelfAdjoint (N+B) →
        ‖response (N+B) - N - (∑ q ∈ Finset.range (m+1), coeff hN q (fun _ => B))‖ ≤
          C^(m+2) * ((m+1)! : ℝ)^alpha * ‖B‖^(m+1) := by
  obtain ⟨C,hC,h⟩ := moment_growth
  exact ⟨2*C, one_le_mul_of_one_le_of_one_le (by norm_num) hC,
    finite_expansion_of_moment hC h⟩

end Fast.Duhamel
