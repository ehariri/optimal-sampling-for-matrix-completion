import Fast.GevreyBump

/-!
# Uniform Gevrey calculus

Every multiplication is estimated with the binomial product bound. To
control the reciprocal at x, write the defect as (d(x) - d) * (1/d).
This kills the term involving the highest derivative of 1/d. A geometric
sum then absorbs the entire recurrence with a fixed change of base.
-/

noncomputable section
open Filter Set
open scoped Topology ContDiff Nat
namespace Fast.Gevrey

theorem nat_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

theorem choose_weight {i n : ℕ} (hi : i ≤ n) :
    (n.choose i : ℝ) * weight i * weight (n-i) ≤ weight n := by
  have hp : (1 : ℝ) ≤ (n.choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos hi
  have he : (n.choose i : ℝ) * i ! * (n-i)! = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hle : (i ! : ℝ) * (n-i)! ≤ n ! := by
    rw [← he, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hp
  unfold weight
  calc
    _ = ((n.choose i : ℝ) * i ! * (n-i)!) *
        ((i ! : ℝ) ^ alpha * ((n-i)! : ℝ) ^ alpha) := by ring
    _ ≤ _ := by
      rw [he, ← Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle alpha_pos.le)
        (by positivity)

theorem step_power (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n) : n.succ ≤ 2 ^ n)

variable {f g : ℝ → ℝ} {x A B : ℝ}

theorem Bound.mono (hf : Bound f A x) (hA : 0 ≤ A) (h : A ≤ B) : Bound f B x :=
  fun n => (hf n).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA h _) (weight_pos n).le)

theorem Controlled.add (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun y => f y + g y) := by
  obtain ⟨hfc, S, hs, hsf⟩ := hf
  obtain ⟨hgc, T, ht, htg⟩ := hg
  let M := max S T
  have hm : 1 ≤ M := hs.trans (le_max_left _ _)
  refine ⟨hfc.add hgc, 2*M, by linarith, ?_⟩
  intro x n
  change ‖iteratedDeriv n (f+g) x‖ ≤ _
  rw [iteratedDeriv_add (hfc.of_le (nat_le_infty n)).contDiffAt
    (hgc.of_le (nat_le_infty n)).contDiffAt]
  refine (norm_add_le _ _).trans ((add_le_add
    ((hsf x).mono (by linarith) (show S ≤ M from le_max_left _ _) n)
    ((htg x).mono (by linarith) (show T ≤ M from le_max_right _ _) n)).trans ?_)
  rw [← two_mul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num) (by omega)) (mul_nonneg (pow_nonneg (by linarith) _)
      (weight_pos n).le)

theorem Controlled.comp_mul (hf : Controlled f) (c : ℝ) :
    Controlled (fun y => f (c * y)) := by
  obtain ⟨hfc, S, hs, hsf⟩ := hf
  have hm : 1 ≤ ‖c‖ + 1 := le_add_of_nonneg_left (norm_nonneg c)
  refine ⟨hfc.comp (contDiff_const.mul contDiff_id),
    (‖c‖ + 1) * S, one_le_mul_of_one_le_of_one_le hm hs, ?_⟩
  intro x n
  rw [iteratedDeriv_comp_const_mul (hfc.of_le (nat_le_infty n)), norm_mul, norm_pow,
    mul_pow, mul_assoc]
  exact mul_le_mul
    ((pow_le_pow_left₀ (norm_nonneg c) (le_add_of_nonneg_right zero_le_one) n).trans
      (pow_le_pow_right₀ hm (by omega)))
    (hsf (c*x) n) (norm_nonneg _) (by positivity)

theorem Controlled.comp_add (hf : Controlled f) (c : ℝ) :
    Controlled (fun y => f (c + y)) := by
  obtain ⟨hfc, S, hs, hsf⟩ := hf
  refine ⟨hfc.comp (contDiff_const.add contDiff_id), S, hs, ?_⟩
  intro x n
  rw [iteratedDeriv_comp_const_add]
  exact hsf _ n

theorem Controlled.affine (hf : Controlled f) (a c : ℝ) :
    Controlled (fun y => f (c + a * y)) :=
  (hf.comp_add c).comp_mul a

theorem leibniz (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : ℝ) (n : ℕ) :
    ‖iteratedDeriv n (fun y => f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
        ‖iteratedDeriv i f x‖ * ‖iteratedDeriv (n-i) g x‖ := by
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    using norm_iteratedFDeriv_mul_le hf hg x (nat_le_infty n)

theorem derivative_term {i n : ℕ} (hi : i ≤ n)
    (hf : ‖iteratedDeriv i f x‖ ≤ A ^ (i+1) * weight i)
    (hg : ‖iteratedDeriv (n-i) g x‖ ≤ B ^ (n-i+1) * weight (n-i)) (hB : 0 ≤ B)
    (hA : 0 ≤ A) :
    (n.choose i : ℝ) * ‖iteratedDeriv i f x‖ * ‖iteratedDeriv (n-i) g x‖ ≤
    A ^ (i+1) * B ^ (n-i+1) * weight n := by
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity)) hg (by positivity)
    (mul_nonneg (by positivity) (mul_nonneg (by positivity) (weight_pos i).le))).trans ?_
  calc
    _ = A ^ (i+1) * B ^ (n-i+1) *
        ((n.choose i : ℝ) * weight i * weight (n-i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (choose_weight hi) (by positivity)

theorem Bound.mul (hf : Bound f A x) (hg : Bound g B x)
    (hfc : ContDiff ℝ ∞ f) (hgc : ContDiff ℝ ∞ g) (ha : 1 ≤ A) (hb : 1 ≤ B) :
    Bound (fun y => f y * g y) (2*(A*B)) x := by
  intro n
  apply (leibniz hfc hgc x n).trans
  have ha' : 0 ≤ A := zero_le_one.trans ha
  have hb' : 0 ≤ B := zero_le_one.trans hb
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), (A*B) ^ (n+1) * weight n := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      apply (derivative_term hi' (hf i) (hg (n-i)) hb' ha').trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_right₀ ha (by omega)) (pow_le_pow_right₀ hb (by omega))
          (by positivity) (by positivity)) (weight_pos n).le
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        mul_pow 2, mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((step_power n).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
        (mul_nonneg (by positivity) (weight_pos n).le)

theorem Controlled.mul (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun y => f y * g y) := by
  obtain ⟨hfc, S, hs, hsf⟩ := hf
  obtain ⟨hgc, T, ht, htg⟩ := hg
  exact ⟨hfc.mul hgc, 2*(S*T),
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_mul_of_one_le_of_one_le hs ht),
    fun x => (hsf x).mul (htg x) hfc hgc hs ht⟩


/-- The positive-order part of Leibniz's formula after evaluating
a reciprocal against the defect in its denominator. -/
theorem reciprocal_recurrence (hf : ContDiff ℝ ∞ f) (hp : ∀ y, 0 < f y)
    (x : ℝ) {n : ℕ} (hn : 0 < n) :
    f x * ‖iteratedDeriv n (fun y => (f y)⁻¹) x‖ ≤
      ∑ i ∈ Finset.range n, (n.choose (i+1) : ℝ) *
        ‖iteratedDeriv (i+1) f x‖ * ‖iteratedDeriv (n-(i+1)) (fun y => (f y)⁻¹) x‖ := by
  let g := fun y => (f y)⁻¹
  have hg : ContDiff ℝ ∞ g := hf.inv (fun y => (hp y).ne')
  have he : (fun y => (f x - f y) * g y) = (fun y => -1 + f x * g y) := by
    funext y
    rw [sub_mul, show f y * g y = 1 from mul_inv_cancel₀ (hp y).ne']
    ring
  have hl := leibniz ((contDiff_const (c := f x)).sub hf) hg x n
  rw [he, iteratedDeriv_const_add hn, iteratedDeriv_const_mul
    (hg.of_le (nat_le_infty n)).contDiffAt, norm_mul, Real.norm_of_nonneg (hp x).le,
    Finset.sum_range_succ'] at hl
  simp only [iteratedDeriv_zero, sub_self, norm_zero, mul_zero, zero_mul, add_zero,
    iteratedDeriv_const_sub (Nat.succ_pos _), iteratedDeriv_neg, norm_neg] at hl
  exact hl

/-- Absorb the geometric convolution with one fixed exponential base. -/
private theorem geometric_bound {d : ℝ} (hd : 0 < d) (ha : 1 ≤ A)
    (hB : B = A + A^2 * d⁻¹) (n : ℕ) :
    (∑ i ∈ Finset.range n, A ^ (i+1+1) * B ^ (n-(i+1)+1) * weight n) ≤
      d * (B ^ (n+1) * weight n) := by
  have ha' : 0 < A := zero_lt_one.trans_le ha
  have hb : 0 < B := hB.symm ▸ by positivity
  have hmul : A ^ 2 = d * (B - A) := by
    rw [hB, add_sub_cancel_left]
    field_simp
  calc
    _ = (∑ i ∈ Finset.range n, A ^ i * B ^ (n-1-i)) * (B - A) *
        (d * B * weight n) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.add_assoc, pow_add, hmul, show n-(i+1) = n-1-i by omega, pow_succ B]
      ring
    _ = (B ^ n - A ^ n) * (d * B * weight n) := by rw [geom_sum₂_comm, geom_sum₂_mul]
    _ ≤ B ^ n * (d * B * weight n) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity))
        (mul_nonneg (by positivity) (weight_pos _).le)
    _ = d * (B ^ (n+1) * weight n) := by rw [pow_succ]; ring

theorem Controlled.inv (hf : Controlled f) {d : ℝ} (hd : 0 < d)
    (hl : ∀ y, d ≤ f y) : Controlled (fun y => (f y)⁻¹) := by
  obtain ⟨hc, S, hs, hsf⟩ := hf
  have hp (y) := hd.trans_le (hl y)
  have hs' := zero_lt_one.trans_le hs
  let T := S + S ^ 2 * d⁻¹
  have ht : 1 ≤ T := hs.trans (le_add_of_nonneg_right (by positivity))
  have ht' := zero_lt_one.trans_le ht
  refine ⟨hc.inv (fun y => (hp y).ne'), T, ht, ?_⟩
  intro x n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [iteratedDeriv_zero, Real.norm_of_nonneg (inv_pos.mpr (hp x)).le, weight_zero,
        mul_one, pow_one]
      exact ((inv_le_inv₀ (hp x) hd).mpr (hl x)).trans
        ((le_mul_of_one_le_left (inv_pos.mpr hd).le (one_le_pow₀ (n := 2) hs)).trans
          (le_add_of_nonneg_left hs'.le))
    · have hn' := Nat.pos_of_ne_zero hn
      apply le_of_mul_le_mul_left _ hd
      refine (mul_le_mul_of_nonneg_right (hl x) (norm_nonneg _)).trans
        ((reciprocal_recurrence hc hp x hn').trans ?_)
      refine le_trans ?_ (geometric_bound (B := T) hd hs rfl n)
      refine Finset.sum_le_sum ?_
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact derivative_term hi' (hsf x (i+1)) (ih (n-(i+1)) (by omega)) ht'.le hs'.le

end Fast.Gevrey
