import Fast.DuhamelWord
import Fast.DuhamelSpectral

/-!
# Active slots in each ordered integral

Expand a wave as one plus twice a supported contraction. Each new branch
is indexed by a Boolean word of length q+1. We prove the exact sum over
the words with at least one active slot, and bound the full normalization
cost before any cancellation between such words.
-/
noncomputable section
namespace Fast.Duhamel
open Finset MeasureTheory Gevrey
open scoped Nat

variable {A : Type*} [CStarAlgebra A] {N Q : A}

/-- The active slot is normalized by two. -/
def slot (N : A) (i : Bool) (t : ℝ) : A :=
  if i then (2 : ℝ)⁻¹ • (wave N t - 1) else 1

def rate (i : Bool) : ℝ := if i then 2 else 1

theorem active_slot [Nontrivial A] (hN : IsSelfAdjoint N)
    (hl : Q * N = N) (hr : N * Q = N) (t : ℝ) :
    Q * slot N true t * Q = slot N true t ∧ ‖slot N true t‖ ≤ 1 := by
  obtain ⟨D,hd,hbound,he⟩ := wave_slot hN hl hr t
  simp only [slot, if_true, he, add_sub_cancel_left, mul_smul_comm, smul_mul_assoc, hd,
    norm_smul, norm_inv, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact ⟨trivial, by linarith⟩

theorem slot_norm [Nontrivial A] (hN : IsSelfAdjoint N) (i : Bool) (t : ℝ) :
    ‖slot N i t‖ ≤ 1 := by
  cases i with
  | false => simp [slot]
  | true => exact (active_slot hN (one_mul _) (mul_one _) _).2

theorem sum_slot (N : A) (t : ℝ) :
    ∑ i : Bool, rate i • slot N i t = wave N t := by
  simp [rate, slot, smul_inv_smul₀]

theorem slot_continuous (N : A) (i : Bool) : Continuous (slot N i) := by
  cases i with
  | false => exact continuous_const
  | true => exact continuous_const.smul ((wave_continuous N).sub continuous_const)


def active (q : ℕ) : Finset (Tags q) := univ.erase (fun _ => false)

theorem active_hit {q : ℕ} {σ : Tags q} (hσ : σ ∈ active q) : ∃ i, σ i = true := by
  by_contra! h
  exact (mem_erase.mp hσ).1 (funext fun i => Bool.eq_false_iff.mpr (h i))

def mass {q : ℕ} (σ : Tags q) : ℝ := ∏ i, rate (σ i)

theorem mass_nonneg {q : ℕ} (σ : Tags q) : 0 ≤ mass σ :=
  prod_nonneg fun i _ => by unfold rate; split <;> norm_num

private theorem sum_tags {V : Type*} [AddCommMonoid V] {q : ℕ} (F : Tags (q+1) → V) :
    ∑ σ, F σ = ∑ i : Bool, ∑ τ : Tags q, F (Fin.cons i τ) := by
  let e := Fin.consEquiv (fun _ : Fin (q+2) => Bool)
  rw [← e.sum_comp F, Fintype.sum_prod_type]
  rfl

private theorem sum_tags_zero {V : Type*} [AddCommMonoid V] (F : Tags 0 → V) :
    ∑ σ, F σ = ∑ i : Bool, F (fun _ => i) := by
  let e : Bool ≃ Tags 0 :=
    ⟨fun i _ => i, fun σ => σ 0, fun _ => rfl,
      fun σ => funext fun i => congrArg σ (Fin.ext (by omega))⟩
  exact (e.sum_comp F).symm

@[simp] theorem mass_cons {q : ℕ} (i : Bool) (τ : Tags q) :
    mass (q := q+1) (Fin.cons i τ) = rate i * mass τ := by
  simp [mass, Fin.prod_univ_succ]

theorem mass_sum (q : ℕ) : ∑ σ : Tags q, mass σ = 3^(q+1) := by
  induction q with
  | zero =>
    rw [sum_tags_zero]
    norm_num [mass, rate, Fintype.sum_bool]
  | succ q ih =>
    rw [sum_tags]
    simp only [mass_cons, ← mul_sum, ih, Fintype.sum_bool]
    simp [rate]
    ring

/-- One normalized branch of the ordered simplex. -/
def branch (N : A) : (q : ℕ) → (Fin q → A) → Tags q → ℝ → A
  | 0, _, σ => slot N (σ 0)
  | q+1, b, σ => fun t =>
    ∫ s : ℝ in 0..1, slot N (σ 0) ((1-s)*t) * (t • (Complex.I • b 0)) *
      branch N q (Fin.tail b) (Fin.tail σ) (s*t)

theorem branch_continuous (N : A) (q : ℕ) (b : Fin q → A) (σ : Tags q) :
    Continuous (branch N q b σ) := by
  induction q with
  | zero => exact slot_continuous _ _
  | succ q ih =>
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun t s : ℝ => slot N (σ 0) ((1-s)*t) * (t • (Complex.I • b 0)) *
        branch N q (Fin.tail b) (Fin.tail σ) (s*t))
    · have := slot_continuous N (σ 0)
      have := ih (Fin.tail b) (Fin.tail σ)
      unfold Function.uncurry
      fun_prop
    · exact continuous_const

theorem branch_bound [Nontrivial A] (hN : IsSelfAdjoint N) (q : ℕ)
    (b : Fin q → A) (σ : Tags q) (t : ℝ) :
    ‖branch N q b σ t‖ ≤ |t|^q / (q ! : ℝ) * ∏ i, ‖b i‖ := by
  induction q generalizing t with
  | zero => simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      Fintype.prod_empty, mul_one] using slot_norm hN (σ 0) t
  | succ q ih =>
    let c := |t|^(q+1) / (q ! : ℝ) * ∏ i, ‖b i‖
    rw [branch]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s => s^q * c)
      (by norm_num : (0:ℝ) ≤ 1) ?_ ((by fun_prop : Continuous (fun s : ℝ => s^q*c)).intervalIntegrable ..)).trans_eq ?_
    · exact Filter.Eventually.of_forall fun s hs => by
        refine (norm_mul_le ..).trans (mul_le_mul ((norm_mul_le ..).trans
          (mul_le_mul_of_nonneg_right (slot_norm hN _ _) (norm_nonneg _)))
          (ih (Fin.tail b) (Fin.tail σ) (s*t)) (norm_nonneg _) (by positivity)) |>.trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Complex.norm_I,
          abs_mul, abs_of_pos hs.1]
        unfold c
        rw [Fin.prod_univ_succ (fun i => ‖b i‖)]
        simp only [Fin.tail]
        ring
    · rw [intervalIntegral.integral_mul_const, integral_pow, one_pow,
        zero_pow (Nat.succ_ne_zero q), sub_zero, Nat.factorial_succ]
      unfold c
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring


theorem branch_sum (N : A) (q : ℕ) (b : Fin q → A) (t : ℝ) :
    ∑ σ : Tags q, mass σ • branch N q b σ t = term N N q b t := by
  induction q generalizing t with
  | zero =>
    rw [sum_tags_zero]
    simpa [branch, term, mass] using sum_slot N t
  | succ q ih =>
    rw [sum_tags, term, insertOp]
    let J := fun (i : Bool) (τ : Tags q) (s : ℝ) =>
      slot N i ((1-s)*t) * (t • (Complex.I • b 0)) * branch N q (Fin.tail b) τ (s*t)
    let K := fun (i : Bool) (τ : Tags q) (s : ℝ) => (rate i * mass τ) • J i τ s
    have hc (i : Bool) (τ : Tags q) : Continuous (K i τ) := by
      have hi := slot_continuous N i
      have hb := branch_continuous N q (Fin.tail b) τ
      unfold K J
      fun_prop
    have hi (i : Bool) : Continuous (fun s => ∑ τ, K i τ s) :=
      continuous_finset_sum _ fun τ _ => hc i τ
    trans ∑ i : Bool, ∑ τ : Tags q, ∫ s in (0:ℝ)..1, K i τ s
    · refine sum_congr rfl fun i _ => sum_congr rfl fun τ _ => ?_
      simp only [mass_cons, branch, Fin.cons_zero, Fin.tail_cons, K, J,
        intervalIntegral.integral_smul]
    simp_rw [← intervalIntegral.integral_finset_sum (fun τ _ => (hc _ τ).intervalIntegrable 0 1)]
    rw [← intervalIntegral.integral_finset_sum (fun i _ => (hi i).intervalIntegrable 0 1)]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [K, J, mul_smul]
    rw [← sum_slot N ((1-s)*t), sum_mul, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← smul_sum, ← ih, mul_sum]
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [smul_sum]
    apply sum_congr rfl
    intro j _
    rw [smul_comm (rate i) (mass j), smul_comm (rate i) t, smul_comm (rate i) Complex.I]

theorem branch_false (N : A) (q : ℕ) (b : Fin q → A) (t : ℝ) :
    branch N q b (fun _ => false) t = term 0 0 q b t := by
  induction q generalizing t with
  | zero => simp [branch, slot, term]
  | succ q ih =>
    rw [branch, term, insertOp]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [slot, Bool.false_eq_true, if_false, wave_base_zero]
    rw [show Fin.tail (fun _ : Fin (q+2) => false) = (fun _ : Fin (q+1) => false) from rfl, ih]

variable [Nontrivial A]

theorem branch_integrable (hN : IsSelfAdjoint N) (q : ℕ) (b : Fin q → A) (σ : Tags q) :
    Integrable (fun t : ℝ => ghat t • branch N q b σ t) := by
  refine ((integrable_fourier_moment q).mul_const
    ((∏ i, ‖b i‖) / (q ! : ℝ))).mono'
    (continuous_ghat.smul (branch_continuous ..)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t => by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (branch_bound hN q b σ t)
      (norm_nonneg _)).trans_eq (by ring)

/-- Every retained branch has an active slot. The cancellation includes
q=1, where the added identity derivative exactly removes the zero-base word. -/
theorem coeff_slots (hN : IsSelfAdjoint N) (q : ℕ) (b : Fin q → A) :
    coeff hN q b = ∑ σ ∈ active q, mass σ • ∫ t : ℝ, ghat t • branch N q b σ t := by
  unfold active
  rw [coeff_apply, sum_erase_eq_sub (mem_univ _)]
  have e : mass (q := q) (fun _ => false) = 1 := by simp [mass, rate]
  rw [e, one_smul]
  simp_rw [branch_false]
  congr 1
  unfold kernel
  simp_rw [← integral_smul]
  rw [← integral_finset_sum (f := fun σ t => mass σ • ghat t • branch N q b σ t)
    _ (fun σ _ => (branch_integrable hN q b σ).smul (mass σ))]
  simp_rw [smul_comm (mass _) (ghat _), ← smul_sum, branch_sum]

/-- Total absolute weight, accounting for the real-time rescalings
inside the simplex and the factor of two per active wave slot. -/
theorem slot_weight (q : ℕ) :
    (∑ σ ∈ active q, mass σ * moment q) ≤ 3^(q+1) * moment q := by
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((sum_le_univ_sum_of_nonneg mass_nonneg).trans_eq (mass_sum q)) (moment_nonneg q)

end Fast.Duhamel
