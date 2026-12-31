import Fast.DuhamelFourier
import Fast.ComparisonSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Reality and restriction of the ordered coefficients

Conjugation is entrywise, with the order of the factors preserved.
The reflected Fourier integral therefore agrees with the original
integral for each individual ordered tuple of real arguments, even when
the arguments fail to be self-adjoint. No polarization is needed.
-/

noncomputable section
namespace Fast.Duhamel
open MeasureTheory Gevrey NormedSpace
open scoped ComplexConjugate Nat FourierTransform

theorem ghat_neg (t : ℝ) : ghat (-t) = conj (ghat t) := by
  unfold ghat density
  simp only [Complex.real_smul, Real.fourierIntegral_eq', map_mul, Complex.conj_ofReal,
    ← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [G, neg_div, inner_neg_right, mul_neg, Complex.ofReal_neg, smul_eq_mul,
    map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, neg_mul, map_neg]

variable {A : Type*} [CStarAlgebra A] {N Z : A}

/-- Conjugation preserving multiplication in its given order. -/
structure Conjugation (J : A →L[ℝ] A) : Prop where
  one : J 1 = 1
  mul : ∀ X Y, J (X * Y) = J X * J Y
  smul : ∀ c : ℂ, ∀ X, J (c • X) = conj c • J X

variable {J : A →L[ℝ] A} (hJ : Conjugation J)
include hJ

theorem Conjugation.pow (X : A) (n : ℕ) : J (X ^ n) = J X ^ n := by
  induction n with
  | zero => simp [hJ.one]
  | succ n ih => rw [pow_succ, pow_succ, hJ.mul, ih]

theorem Conjugation.exponential (X : A) : J (exp ℝ X) = exp ℝ (J X) := by
  simp only [exp_eq_tsum, J.map_tsum (expSeries_summable' (𝕂 := ℝ) X)]
  apply tsum_congr
  intro n
  rw [map_smul, hJ.pow]

theorem wave_conj (eN : J N = N) (t : ℝ) : J (wave N t) = wave N (-t) := by
  rw [wave, hJ.exponential, map_smul, hJ.smul, eN, Complex.conj_I, neg_smul, smul_neg,
    wave, neg_smul]

theorem term_conj (eN : J N = N) (eZ : J Z = Z) (q : ℕ) (b : Fin q → A)
    (eb : ∀ i, J (b i) = b i) (t : ℝ) :
    J (term N Z q b t) = term N Z q b (-t) := by
  induction q generalizing t with
  | zero => exact wave_conj hJ eZ t
  | succ q ih =>
    rw [term, insertOp, ← J.intervalIntegral_comp_comm
      (insert_integrable N (b 0) (term_continuous N Z q (Fin.tail b)) t), insertOp]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp
    rw [hJ.mul, hJ.mul, wave_conj hJ eN, map_smul, hJ.smul, Complex.conj_I, eb,
      ih (Fin.tail b) (fun i => eb i.succ), mul_neg, mul_neg, neg_smul, smul_neg, neg_smul]

variable [Nontrivial A]

theorem kernel_real (hN : IsSelfAdjoint N) (hZ : IsSelfAdjoint Z)
    (eN : J N = N) (eZ : J Z = Z) (q : ℕ) (b : Fin q → A)
    (eb : ∀ i, J (b i) = b i) : J (kernel N Z q b) = kernel N Z q b := by
  rw [kernel, ← J.integral_comp_comm (term_integrable hN hZ q b),
    ← integral_neg_eq_self (fun t => ghat t • term N Z q b t)]
  apply integral_congr_ae
  filter_upwards with t
  rw [hJ.smul, term_conj hJ eN eZ q b eb, ghat_neg]

theorem coeff_real (hN : IsSelfAdjoint N) (eN : J N = N) (q : ℕ)
    (b : Fin q → A) (eb : ∀ i, J (b i) = b i) : J (coeff hN q b) = coeff hN q b := by
  rw [coeff_apply, map_sub, kernel_real hJ hN hN eN eN q b eb,
    kernel_real hJ (by simp) (by simp) (map_zero J) (map_zero J) q b eb]

theorem response_real (hN : IsSelfAdjoint N) (eN : J N = N) :
    J (response N) = response N := by
  change J (N + kernel N N 0 (fun _ => 0)) = N + kernel N N 0 (fun _ => 0)
  rw [map_add, eN, kernel_real hJ hN hN eN eN _ _ (fun _ => map_zero J)]


omit hJ
variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- A concrete real operator normed space, identified isometrically with
the fixed space of conjugation in the complexified operator algebra. -/
structure RealForm (e : R →ₗᵢ[ℝ] A) : Prop where
  exists_conj : ∃ J : A →L[ℝ] A, Conjugation J ∧ ∀ X, J X = X ↔ ∃ x, e x = X

namespace RealForm
variable [FiniteDimensional ℝ A] {e : R →ₗᵢ[ℝ] A} (r : RealForm e)
    {x : R} (h : IsSelfAdjoint (e x))

omit [Nontrivial A] in
private theorem exists_back (e : R →ₗᵢ[ℝ] A) :
    ∃ P : A →L[ℝ] R, ∀ x, P (e x) = x := by
  obtain ⟨P, hp⟩ := e.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr e.injective)
  exact ⟨P.toContinuousLinearMap, fun x => DFunLike.congr_fun hp x⟩

/-- A left inverse, only used on the isometric range. No bound on
the extension outside that range enters any estimate. -/
def back (e : R →ₗᵢ[ℝ] A) := Classical.choose (exists_back e)

omit [Nontrivial A] in
theorem back_apply (x : R) : back e (e x) = x :=
  Classical.choose_spec (exists_back e) x

/-- The same ordered coefficients as continuous real multilinear maps. -/
def Q (e : R →ₗᵢ[ℝ] A) {x : R} (h : IsSelfAdjoint (e x)) (q : ℕ) :
    R[×q]→L[ℝ] R :=
  (back e).compContinuousMultilinearMap
    (((coeff h q).restrictScalars ℝ).compContinuousLinearMap
      (fun _ => e.toContinuousLinearMap))

def filter (e : R →ₗᵢ[ℝ] A) (x : R) := back e (response (e x))

include r h

theorem map_filter : e (filter e x) = response (e x) := by
  obtain ⟨J, hJ, eq⟩ := r.exists_conj
  obtain ⟨z, hz⟩ := (eq _).mp (response_real hJ h ((eq _).mpr ⟨x, rfl⟩))
  rw [filter, ← hz, back_apply]

theorem map_Q (q : ℕ) (b : Fin q → R) :
    e (Q e h q b) = coeff h q (fun i => e (b i)) := by
  obtain ⟨J, hJ, eq⟩ := r.exists_conj
  obtain ⟨z, hz⟩ := (eq _).mp (coeff_real hJ h ((eq _).mpr ⟨x, rfl⟩) q
    (fun i => e (b i)) (fun i => (eq _).mpr ⟨b i, rfl⟩))
  change e (back e (coeff h q (fun i => e (b i)))) = _
  rw [← hz, back_apply]

theorem Q_norm (q : ℕ) : ‖Q e h q‖ ≤ ‖coeff h q‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro b
  rw [← e.norm_map, r.map_Q]
  simpa only [e.norm_map] using (coeff h q).le_opNorm (fun i => e (b i))

theorem map_full (K : ℕ) (b : R) :
    e (Comparison.full (Q e h) K b) =
      ∑ q ∈ Finset.range (K+1), coeff h q (fun _ => e b) := by
  rw [Comparison.full, map_sum]
  exact Finset.sum_congr rfl (fun q _ => r.map_Q h q _)

omit h
/-- Simultaneous term and tail bounds in the real operator norm. -/
theorem estimates_of_moment {C : ℝ} (hC : 1 ≤ C)
    (hm : ∀ q : ℕ, moment q ≤ C^(q+1) * (q ! : ℝ)^alpha) :
    ∀ (x : R) (h : IsSelfAdjoint (e x)) (K : ℕ),
      Comparison.TermBound K (2*C) alpha (Q e h) ∧
      ∀ b : R, IsSelfAdjoint (e (x+b)) →
        ‖filter e (x+b) - x - Comparison.full (Q e h) K b‖ ≤
          (2*C)^(K+2) * ((K+1)! : ℝ)^alpha * ‖b‖^(K+1) := by
  have hc := finite_expansion_of_moment (A := A) hC hm
  intro x hx K
  refine ⟨fun q _ => (r.Q_norm hx q).trans (hc _ hx q).1, ?_⟩
  intro b hb
  rw [← e.norm_map, map_sub, map_sub, r.map_filter hb, r.map_full, map_add]
  rw [map_add] at hb
  simpa only [e.norm_map] using (hc _ hx K).2 (e b) hb

/-- Simultaneous term and tail bounds in the real operator norm. -/
theorem estimates :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : R) (h : IsSelfAdjoint (e x)) (K : ℕ),
      Comparison.TermBound K C alpha (Q e h) ∧
      ∀ b : R, IsSelfAdjoint (e (x+b)) →
        ‖filter e (x+b) - x - Comparison.full (Q e h) K b‖ ≤
          C^(K+2) * ((K+1)! : ℝ)^alpha * ‖b‖^(K+1) := by
  obtain ⟨C,hC,h⟩ := moment_growth
  exact ⟨2*C, one_le_mul_of_one_le_of_one_le (by norm_num) hC,
    r.estimates_of_moment hC h⟩

end RealForm
end Fast.Duhamel
