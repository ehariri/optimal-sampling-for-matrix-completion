import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.NormedSpace.Multilinear.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A real coefficient majorant for the comparison polynomials

A polynomial with no constant term and degree at most K is stored by
its K coefficients, with index i representing degree i+1. The sum of
their norms weighted by 2 to the degree controls the entire radius-two
disk. It also bounds discarded coefficients directly, so no analytic
continuation of the cutoff or contour integral is necessary.

The multilinear expansion keeps all ordered choices of input degrees.
Neither commutativity nor symmetry of the multilinear maps is assumed.
-/

open Finset
noncomputable section
namespace Fast.Comparison

variable {K q : ℕ} {η C α : ℝ}
    {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Sum of consecutive geometric terms, starting at an arbitrary index.
The bound also includes the empty interval. -/
theorem geom_from {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (j m : ℕ) :
    ∑ i ∈ range m, x^(j+i) ≤ 2*x^j := by
  have h : ∑ i ∈ range m, x^(j+i) ≤ 2*x^j - 2*x^(j+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ← Nat.add_assoc, pow_succ x (j+m)]
      linarith only [ih, mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ x^(j+m))]
  exact h.trans (sub_le_self _ (by positivity))

theorem geom_pos {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (m : ℕ) :
    ∑ i ∈ range m, x^(i+1) ≤ 2*x := by
  simpa only [Nat.add_comm 1, pow_one] using geom_from hx hx' 1 m

/-- The value at 1 of a positive-degree polynomial. -/
def atOne (B : Fin K → A) : A := ∑ i, B i

/-- Weighted coefficient norm. -/
def radius (B : Fin K → A) : ℝ := ∑ i, (2:ℝ)^(i.val+1) * ‖B i‖

omit [NormedSpace ℝ A] in
theorem radius_nonneg (B : Fin K → A) : 0 ≤ radius B := by
  unfold radius
  exact sum_nonneg (fun i _ => by positivity)

omit [NormedSpace ℝ A] in
theorem atOne_le (B : Fin K → A) : ‖atOne B‖ ≤ radius B := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))

/-- The order of the moment used for the coefficient of degree d. -/
def order (K d : ℕ) : ℕ := ⌈(K:ℝ) / d⌉₊

/-- Deterministic consequence of the simultaneous tree moment event. -/
def Coeff (η : ℝ) (B : Fin K → A) : Prop :=
  ∀ i, ‖B i‖ ≤ η^(i.val+1) / (order K (i.val+1) : ℝ)^(1/40 : ℝ)

/-- Coarse per-argument Taylor cost uniform over orders through K+1. -/
def growth (K : ℕ) (α : ℝ) := ((K:ℝ) + 1) ^ α

private theorem order_cost {d : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K)
    (ha : 0 ≤ α) (ha' : α ≤ 1/40) :
    growth K α ≤ 2 * (2:ℝ)^d * (order K d : ℝ)^(1/40 : ℝ) := by
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0:ℝ) < d := by linarith only [hd₁]
  have hK₁ : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hk : (K:ℝ) ≤ order K d * (d:ℝ) := (div_le_iff₀ hd₀).mp (Nat.le_ceil _)
  have hc : (1:ℝ) ≤ order K d := by
    rw [← Nat.cast_one, Nat.cast_le]
    exact Nat.ceil_pos.mpr (by positivity)
  have ht : (d:ℝ) ≤ 2^d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  have hbase : (K:ℝ)+1 ≤ 2*(d:ℝ) * order K d := by linarith only [hk, hK₁]
  calc
    growth K α ≤ (2*(d:ℝ) * order K d) ^ α := Real.rpow_le_rpow (by positivity) hbase ha
    _ = (2*(d:ℝ))^α * (order K d : ℝ)^α := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ 2 * (2:ℝ)^d * (order K d : ℝ)^(1/40 : ℝ) := by
      refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hc ha') (by positivity) (by positivity)
      have h₁ := Real.rpow_le_rpow_of_exponent_le
        (show 1 ≤ 2*(d:ℝ) by linarith only [hd₁]) (show α ≤ 1 by linarith only [ha'])
      rw [Real.rpow_one] at h₁
      linarith only [ht, h₁]

omit [NormedSpace ℝ A] in
/-- The moment saving offsets the growth per Taylor argument. -/
theorem Coeff.shrink {B : Fin K → A} (hb : Coeff η B)
    (he : 0 ≤ η) (he' : η ≤ 1/8) (ha : 0 ≤ α) (ha' : α ≤ 1/40) :
    growth K α * radius B ≤ 16 * η := by
  have h : growth K α * radius B ≤ ∑ i : Fin K, 2 * (4 * η)^(i.val+1) := by
    rw [radius, mul_sum]
    apply sum_le_sum
    intro i _
    let d := i.val+1
    have hK : 1 ≤ K := Nat.zero_lt_of_lt i.isLt
    have hden : 0 < (order K d : ℝ)^(1/40 : ℝ) := by
      have ho : 0 < order K d := Nat.ceil_pos.mpr (by unfold d; positivity)
      positivity
    have hbound := (le_div_iff₀ hden).mp (hb i)
    have hg := order_cost (d := d) (by unfold d; omega) hK ha ha'
    change growth K α * (2^d * ‖B i‖) ≤ 2 * (4*η)^d
    calc
      _ ≤ (2 * 2^d * (order K d : ℝ)^(1/40 : ℝ)) * (2^d * ‖B i‖) :=
        mul_le_mul_of_nonneg_right hg (by positivity)
      _ = (2 * 4^d) * (‖B i‖ * (order K d : ℝ)^(1/40 : ℝ)) := by
        rw [show (4:ℝ) = 2 * 2 by norm_num, mul_pow]; ring
      _ ≤ (2 * 4^d) * η^d := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by rw [mul_pow]; ring
  apply h.trans
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (4*η)^(i+1)), ← mul_sum]
  linarith only [geom_pos (by positivity : 0 ≤ 4*η) (by linarith only [he']) K]

omit [NormedSpace ℝ A] in
theorem Coeff.radius_le {B : Fin K → A} (hb : Coeff η B)
    (he : 0 ≤ η) (he' : η ≤ 1/8) : radius B ≤ 16 * η := by
  simpa [growth] using hb.shrink he he' (le_refl (0:ℝ)) (by norm_num)

/-- Factorial weights are paid for by the uniform cost per argument. -/
theorem factorial_cost (hq : q ≤ K+1) (hC : 0 ≤ C) (ha : 0 ≤ α) :
    C^(q+1) * (q.factorial : ℝ)^α ≤ C * (C * growth K α)^q := by
  have hf : (q.factorial : ℝ) ≤ ((K:ℝ)+1)^q := by
    have h : q.factorial ≤ (K+1)^q :=
      (Nat.factorial_le_pow q).trans (Nat.pow_le_pow_left hq q)
    exact_mod_cast h
  have hg := Real.rpow_le_rpow (Nat.cast_nonneg q.factorial) hf ha
  rw [← Real.rpow_natCast_mul (by positivity), mul_comm (q:ℝ) α,
    Real.rpow_mul_natCast (by positivity)] at hg
  apply (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ C^(q+1))).trans_eq
  unfold growth
  rw [pow_succ, mul_pow]
  ring

section Expansion

/-- A word records the positive degree chosen at each ordered slot. -/
def degree (v : Fin q → Fin K) : ℕ := ∑ i, ((v i).val + 1)

/-- The degree-d coefficient of the homogeneous term in a composition. -/
def coefficient (f : A[×q]→L[ℝ] Y) (B : Fin K → A) (d : ℕ) : Y :=
  ∑ v : Fin q → Fin K with degree v = d, f (fun i => B (v i))

theorem coefficient_zero {d : ℕ} (hd : d < q)
    (f : A[×q]→L[ℝ] Y) (B : Fin K → A) : coefficient f B d = 0 := by
  apply sum_eq_zero
  intro v hv
  have h : q ≤ degree v := by
    simpa [degree] using
      sum_le_sum (s := univ) (fun i _ => (show 1 ≤ ((v i).val + 1) by omega))
  have he := (mem_filter.mp hv).2
  omega

private theorem partial_eq (f : A[×q]→L[ℝ] Y) (B : Fin K → A) (m : ℕ) :
    ∑ d ∈ range m, coefficient f B d =
      ∑ v : Fin q → Fin K with degree v < m, f (fun i => B (v i)) := by
  let s := univ.filter (fun v : Fin q → Fin K => degree v < m)
  have hm : ∀ v ∈ s, degree v ∈ range m := by
    intro v hv
    exact mem_range.mpr (mem_filter.mp hv).2
  rw [← sum_fiberwise_of_maps_to hm (fun v => f (fun i => B (v i)))]
  apply sum_congr rfl
  intro d hd
  unfold coefficient
  apply sum_congr _ (fun _ _ => rfl)
  ext v
  simp only [s, mem_filter, mem_univ, true_and]
  exact ⟨fun hv => ⟨hv.symm ▸ mem_range.mp hd, hv⟩, fun hv => hv.2⟩

/-- A directly summed radius-two majorant. The bound holds for any cutoff
m and the order zero term is included. -/
theorem multilinear_tail (f : A[×q]→L[ℝ] Y) (B : Fin K → A) (m : ℕ) :
    ‖f (fun _ => atOne B) - ∑ d ∈ range m, coefficient f B d‖ ≤
       ‖f‖ * (radius B)^q / 2^m := by
  rw [partial_eq, atOne, f.map_sum (α := fun _ => Fin K) (fun _ => B)]
  let g (v : Fin q → Fin K) := f (fun i => B (v i))
  have he := sum_filter_add_sum_filter_not univ (fun v : Fin q → Fin K => degree v < m) g
  change ‖(∑ v, g v) - ∑ v with degree v < m, g v‖ ≤ _
  rw [← he, add_sub_cancel_left, le_div_iff₀ (by positivity), mul_comm _ ((2:ℝ)^m)]
  have ht (v : Fin q → Fin K) (hv : ¬ degree v < m) :
      2^m * ‖g v‖ ≤ ‖f‖ * ∏ i, ((2:ℝ)^((v i).val+1) * ‖B (v i)‖) := by
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    apply (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_of_not_gt hv))
      (f.le_opNorm (fun i => B (v i))) (norm_nonneg _) (by positivity)).trans_eq
    rw [degree]; ring
  calc
    _ ≤ 2^m * ∑ v : Fin q → Fin K with ¬ degree v < m, ‖g v‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ v : Fin q → Fin K with ¬ degree v < m,
        ‖f‖ * ∏ i, ((2:ℝ)^((v i).val+1) * ‖B (v i)‖) := by
      rw [mul_sum]
      exact sum_le_sum (fun v hv => ht v (mem_filter.mp hv).2)
    _ ≤ ∑ v : Fin q → Fin K, ‖f‖ * ∏ i, ((2:ℝ)^((v i).val+1) * ‖B (v i)‖) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by
      rw [← mul_sum, ← Fintype.prod_sum (κ := fun _ : Fin q => Fin K)
        (fun _ d => (2:ℝ)^(d.val+1) * ‖B d‖), prod_const, card_univ, Fintype.card_fin]
      rfl

/-- Taylor terms through order K evaluated at a single vector. -/
def full (Q : ∀ q : ℕ, A[×q]→L[ℝ] Y) (K : ℕ) (z : A) : Y :=
  ∑ q ∈ range (K+1), Q q (fun _ => z)

/-- Degree-d coefficient after composing the Taylor polynomial with B. -/
def composed (Q : ∀ q : ℕ, A[×q]→L[ℝ] Y) (B : Fin K → A) (d : ℕ) : Y :=
  ∑ q ∈ range (K+1), coefficient (Q q) B d

/-- The outer residual multiplication by x permits precisely the terms
of degree less than K in the Taylor composition. -/
def retained (Q : ∀ q : ℕ, A[×q]→L[ℝ] Y) (B : Fin K → A) : Y :=
  ∑ d ∈ range K, composed Q B d

def TermBound (K : ℕ) (C α : ℝ) (Q : ∀ q : ℕ, A[×q]→L[ℝ] Y) : Prop :=
  ∀ q ≤ K, ‖Q q‖ ≤ C^(q+1) * (q.factorial : ℝ)^α

structure Small (η C α : ℝ) : Prop where
  η_nonneg : 0 ≤ η
  η_le : η ≤ 1/3200
  C_nonneg : 0 ≤ C
  small : 16*C*η ≤ 1/2
  α_nonneg : 0 ≤ α
  α_le : α ≤ 1/40

variable {B : Fin K → A} {Q : ∀ q : ℕ, A[×q]→L[ℝ] Y}

omit [NormedSpace ℝ A] in
theorem Small.cost (h : Small η C α) (hb : Coeff η B) :
    C * growth K α * radius B ≤ 1/2 := by
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left
    (hb.shrink h.η_nonneg (by linarith only [h.η_le]) h.α_nonneg h.α_le) h.C_nonneg).trans
  linarith only [h.small]

/-- The coefficient discarded in each homogeneous order has a geometric
bound in that order in addition to its degree-K saving. -/
theorem truncation_error (h : Small η C α) (hb : Coeff η B) (hq : TermBound K C α Q) :
    ‖full Q K (atOne B) - retained Q B‖ ≤ 2*C / 2^K := by
  have hc := h.C_nonneg
  have hrad := radius_nonneg B
  have hs (q : ℕ) (hmem : q ∈ range (K+1)) :
      ‖Q q (fun _ => atOne B) - ∑ d ∈ range K, coefficient (Q q) B d‖ ≤
      C * (1/2 : ℝ)^q / 2^K := by
    have hq' : q ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hmem)
    refine (multilinear_tail (Q q) B K).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have ht := (hq q hq').trans (factorial_cost (K := K) (by omega) hc h.α_nonneg)
    apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ radius B ^ q)).trans
    rw [mul_assoc C, ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ hc
    have hg : 0 ≤ growth K α := by unfold growth; positivity
    exact pow_le_pow_left₀ (by positivity) (h.cost hb) q
  unfold full retained composed
  rw [sum_comm (s := range K), ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum hs).trans ?_)
  rw [← Finset.sum_div, ← mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht := geom_from (by norm_num : (0:ℝ) ≤ 1/2) (le_refl _) 0 (K+1)
  simp only [zero_add, pow_zero, mul_one] at ht
  linarith only [mul_le_mul_of_nonneg_left ht hc]

/-- The analytic input is one Taylor remainder inequality at a real
perturbation. No analytic continuation of the true response is assumed. -/
theorem response_error (h : Small η C α) (hb : Coeff η B) (hq : TermBound K C α Q)
    {y : Y} (hr : ‖y - full Q K (atOne B)‖ ≤
      C^(K+2) * ((K+1).factorial : ℝ)^α * ‖atOne B‖^(K+1)) :
    ‖y - retained Q B‖ ≤ 3*C / 2^K := by
  have hc := h.C_nonneg
  have hg : 0 ≤ growth K α := by unfold growth; positivity
  have ha := factorial_cost (K := K) (q := K+1) le_rfl hc h.α_nonneg
  have he : ‖y - full Q K (atOne B)‖ ≤ C / 2^K := by
    refine (hr.trans (mul_le_mul ha
      (pow_le_pow_left₀ (norm_nonneg _) (atOne_le B) (K+1)) (by positivity) (by positivity))).trans ?_
    rw [mul_assoc C, ← mul_pow, ← mul_one_div, show (1 / 2^K : ℝ) = (1/2)^K by rw [div_pow, one_pow]]
    apply mul_le_mul_of_nonneg_left _ hc
    exact (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hc hg) (radius_nonneg B))
      (h.cost hb) (K+1)).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have ht := truncation_error h hb hq
  calc
    _ ≤ ‖y - full Q K (atOne B)‖ + ‖full Q K (atOne B) - retained Q B‖ := by
      rw [← sub_add_sub_cancel y (full Q K (atOne B)) (retained Q B)]
      exact norm_add_le _ _
    _ ≤ _ := (add_le_add he ht).trans_eq (by rw [← add_div]; ring)

end Expansion
end Fast.Comparison
