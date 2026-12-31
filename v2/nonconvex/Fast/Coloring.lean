import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinct labels by random coloring

For a finite class set `I` and a finite label set `X`, the scalar coefficient
of each assignment may have either sign. A coloring `X → I` determines a
signed sum over assignments that use all colors. We count the surviving
colorings exactly and expand each such sum by inclusion-exclusion.

The main result `distinct_restricted_bound` turns a bound for arbitrary
individual domain restrictions into one for injective assignments. Its
hypothesis is where a separate matrix trace contraction enters.
-/

open Finset Function
open scoped Classical
noncomputable section
namespace Fast.Coloring

variable {I X : Type*} [Fintype I] [Fintype X]

/-- Extend a permutation on the used labels by an arbitrary coloring
on the unused labels. -/
def extend (a : I → X) (ha : Injective a) (π : Equiv.Perm I)
    (g : ↥((Set.range a)ᶜ) → I) (x : X) : I :=
  if h : x ∈ Set.range a then π ((Equiv.ofInjective a ha).symm ⟨x,h⟩)
  else g ⟨x,h⟩

omit [Fintype X] in
theorem extend_apply (a : I → X) (ha : Injective a) (π : Equiv.Perm I)
    (g : ↥((Set.range a)ᶜ) → I) (i : I) : extend a ha π g (a i) = π i := by
  rw [extend, dif_pos (Set.mem_range_self i)]
  exact congrArg π ((Equiv.ofInjective a ha).symm_apply_apply i)

/-- A coloring hits every color under an injective assignment precisely
when it restricts to a permutation there. The unused labels are free. -/
def splitColors (a : I → X) (ha : Injective a) :
    {c : X → I // Surjective (c ∘ a)} ≃ Equiv.Perm I × (↥((Set.range a)ᶜ) → I) where
  toFun c :=
    (Equiv.ofBijective (c.1 ∘ a) ⟨Finite.injective_iff_surjective.mpr c.2, c.2⟩,
     fun x => c.1 x)
  invFun p := ⟨extend a ha p.1 p.2, by
    intro i
    obtain ⟨j, hj⟩ := p.1.surjective i
    exact ⟨j, (extend_apply a ha p.1 p.2 j).trans hj⟩⟩
  left_inv c := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ Set.range a
    · obtain ⟨i, rfl⟩ := hx
      exact extend_apply a ha _ _ i
    · simp only [extend, dif_neg hx]
  right_inv p := by
    refine Prod.ext (Equiv.ext fun i => ?_) (funext fun x => ?_)
    · exact extend_apply a ha p.1 p.2 i
    · simp only [extend, dif_neg (show x.val ∉ Set.range a from x.property)]

/-- The exact number of successful colorings of a given assignment. -/
theorem hit_count (a : I → X) :
    (univ.filter fun c : X → I => Surjective (c ∘ a)).card =
      if Injective a then (Fintype.card I).factorial * (Fintype.card I) ^
        (Fintype.card X - Fintype.card I) else 0 := by
  by_cases ha : Injective a
  · rw [if_pos ha, ← Fintype.card_subtype, Fintype.card_congr (splitColors a ha),
      Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_compl_set,
      ← Fintype.card_congr (Equiv.ofInjective a ha)]
  · rw [if_neg ha, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    exact ha (Finite.injective_iff_surjective.mpr (mem_filter.mp hc).2).of_comp

/-- The coloring sum for one coloring, keeping only assignments meeting every color. -/
def hits (f : (I → X) → ℝ) (c : X → I) : ℝ :=
  ∑ a : I → X, if Surjective (c ∘ a) then f a else 0

/-- The target sum, with exact distinctness constraints. -/
def distinctSum (f : (I → X) → ℝ) : ℝ :=
  ∑ a : I → X, if Injective a then f a else 0

/-- Double-counting identity without division, including `card X < card I`. -/
theorem coloring_identity (f : (I → X) → ℝ) :
    ∑ c : X → I, hits f c =
      (Fintype.card I).factorial * (Fintype.card I : ℝ) ^
        (Fintype.card X - Fintype.card I) * distinctSum f := by
  unfold hits distinctSum
  rw [sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← sum_filter (fun c : X → I => Surjective (c ∘ a)) (fun _ => f a),
      sum_const, nsmul_eq_mul, hit_count]
  by_cases ha : Injective a <;> simp [ha]

/-- The set of colors absent from this assignment. -/
def absent (c : X → I) (a : I → X) : Finset I :=
  univ.filter fun i => ∀ j, c (a j) ≠ i

omit [Fintype X] in
theorem absent_empty_iff (c : X → I) (a : I → X) :
    absent c a = ∅ ↔ Surjective (c ∘ a) := by
  rw [eq_empty_iff_forall_notMem]
  simp [absent, Surjective]

omit [Fintype X] in
theorem subset_absent_iff (c : X → I) (a : I → X) (S : Finset I) :
    S ⊆ absent c a ↔ ∀ j, c (a j) ∉ S := by
  constructor
  · intro h j hj
    exact (mem_filter.mp (h hj)).2 j rfl
  · intro h i hi
    exact mem_filter.mpr ⟨mem_univ _, fun j he => h j (he.symm ▸ hi)⟩

omit [Fintype X] in
/-- Pointwise inclusion-exclusion, with real coefficients. -/
theorem ie_indicator (c : X → I) (a : I → X) :
    (∑ S ∈ (univ : Finset I).powerset,
      if ∀ j, c (a j) ∉ S then (-1 : ℝ)^S.card else 0) =
    if Surjective (c ∘ a) then (1 : ℝ) else 0 := by
  have hf : (univ : Finset I).powerset.filter (fun S => ∀ j, c (a j) ∉ S) =
      (absent c a).powerset := by
    ext S
    simp only [mem_filter, mem_powerset, subset_univ, true_and, subset_absent_iff]
  rw [← sum_filter, hf]
  have heq := congrArg (fun z : ℤ => (z : ℝ))
    (Finset.sum_powerset_neg_one_pow_card (x := absent c a))
  by_cases h : Surjective (c ∘ a)
  · simp [h, (absent_empty_iff c a).mpr h]
  · simpa [h, mt (absent_empty_iff c a).mp h] using heq

/-- Sum with arbitrary separate domains for each position. -/
def restricted (f : (I → X) → ℝ) (D : I → Set X) : ℝ :=
  ∑ a : I → X, if ∀ i, a i ∈ D i then f a else 0

/-- Each summand after inclusion-exclusion is only a separate domain
restriction. The color restriction here is the same for every position. -/
theorem inclusion_exclusion (f : (I → X) → ℝ) (c : X → I) :
    hits f c = ∑ S ∈ (univ : Finset I).powerset,
      (-1 : ℝ)^S.card * restricted f (fun _ => {x | c x ∉ S}) := by
  unfold hits restricted
  simp only [Finset.mul_sum, Set.mem_setOf_eq]
  rw [sum_comm (s := (univ : Finset I).powerset)]
  apply sum_congr rfl
  intro a _
  have h := congrArg (fun z => z * f a) (ie_indicator c a)
  simpa [Finset.sum_mul, ite_mul, mul_ite] using h.symm

/-- The single-coloring estimate uses absolute values only after summing
all assignments surviving each separate domain restriction. -/
theorem hits_le {f : (I → X) → ℝ} {B : ℝ}
    (h : ∀ D : I → Set X, |restricted f D| ≤ B) (c : X → I) :
    |hits f c| ≤ 2 ^ Fintype.card I * B := by
  rw [inclusion_exclusion]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _S ∈ (univ : Finset I).powerset, B := by
      apply sum_le_sum
      intro S _
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact h _
    _ = _ := by simp

/-- Numerator and denominator of the survival probability, in a form
that avoids any division by zero. -/
theorem factorial_estimate (n : ℕ) :
    (n : ℝ)^n ≤ Real.exp 1 ^ n * n.factorial := by
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [← Real.exp_nat_mul, mul_one]
  exact (div_le_iff₀ hn).mp (Real.pow_div_factorial_le_exp n (by positivity) n)

/-- Color averaging costs a factor of at most `(2 exp(1))^u` for `u`
free classes. This also covers zero free classes and too few labels. -/
theorem distinct_bound {f : (I → X) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ D : I → Set X, |restricted f D| ≤ B) :
    |distinctSum f| ≤ (2 * Real.exp 1) ^ Fintype.card I * B := by
  cases isEmpty_or_nonempty I with
  | inl hempty =>
    have ht : ∀ a : I → X, Injective a := by intro a i; exact isEmptyElim i
    simpa [distinctSum, restricted, ht] using h (fun _ => Set.univ)
  | inr hne =>
    have hi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    by_cases hsize : Fintype.card I ≤ Fintype.card X
    · have hc : |∑ c : X → I, hits f c| ≤
          (Fintype.card I : ℝ) ^ Fintype.card X * (2 ^ Fintype.card I * B) :=
        calc
          _ ≤ ∑ c : X → I, |hits f c| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _c : X → I, 2 ^ Fintype.card I * B :=
            sum_le_sum fun c _ => hits_le h c
          _ = _ := by simp
      let n := Fintype.card I
      let m := Fintype.card X
      let K := (n.factorial : ℝ) * (n : ℝ) ^ (m - n)
      have hk : 0 < K := by
        have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        exact mul_pos hf (pow_pos hi _)
      rw [coloring_identity, abs_mul, abs_of_pos hk] at hc
      apply (mul_le_mul_iff_right₀ hk).mp
      refine le_trans hc ?_
      have hpow : (n : ℝ)^m = (n : ℝ)^n * (n : ℝ)^(m - n) := by
        rw [← pow_add, Nat.add_sub_of_le hsize]
      change (n : ℝ)^m * (2^n * B) ≤ K * ((2 * Real.exp 1)^n * B)
      rw [hpow]
      calc
        _ ≤ (Real.exp 1 ^ n * n.factorial) * (n : ℝ)^(m - n) * (2^n * B) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (factorial_estimate n) (by positivity))
            (by positivity)
        _ = _ := by unfold K; rw [mul_pow]; ring
    · have hn : ∀ a : I → X, ¬ Injective a :=
        fun a ha => hsize (Fintype.card_le_of_injective a ha)
      simp only [distinctSum, if_neg (hn _), sum_const_zero, abs_zero]
      positivity


/-- Color averaging with the exact survival probability. -/
theorem average_identity [Nonempty I] (f : (I → X) → ℝ) :
    (∑ c : X → I, hits f c) / (Fintype.card (X → I) : ℝ) =
      ((Fintype.card I).factorial / (Fintype.card I : ℝ) ^ Fintype.card I) * distinctSum f := by
  rw [coloring_identity]
  by_cases hsize : Fintype.card I ≤ Fintype.card X
  · let n := Fintype.card I
    let m := Fintype.card X
    have hi : 0 < (n : ℝ) := by exact_mod_cast Fintype.card_pos
    have hpow : (n : ℝ)^m = (n : ℝ)^n * (n : ℝ)^(m - n) := by
      rw [← pow_add, Nat.add_sub_of_le hsize]
    rw [Fintype.card_fun, Nat.cast_pow]
    change (n.factorial : ℝ) * (n : ℝ)^(m - n) * distinctSum f / (n : ℝ)^m =
      (n.factorial / (n : ℝ)^n) * distinctSum f
    rw [hpow]
    field_simp
  · have hn : ∀ a : I → X, ¬ Injective a :=
      fun a ha => hsize (Fintype.card_le_of_injective a ha)
    simp [distinctSum, hn]

/-- The original domains can encode side restrictions and exclusions of
pinned labels. Only bounds for sums over subdomains of these sets are needed. -/
theorem distinct_restricted_bound {f : (I → X) → ℝ} {B : ℝ}
    (D₀ : I → Set X) (hB : 0 ≤ B)
    (h : ∀ D : I → Set X, (∀ i, D i ⊆ D₀ i) → |restricted f D| ≤ B) :
    |∑ a : I → X, if Injective a ∧ ∀ i, a i ∈ D₀ i then f a else 0| ≤
      (2 * Real.exp 1) ^ Fintype.card I * B := by
  let g := fun a : I → X => if ∀ i, a i ∈ D₀ i then f a else 0
  have hg : ∀ D : I → Set X, |restricted g D| ≤ B := by
    intro D
    have heq : restricted g D = restricted f (fun i => D i ∩ D₀ i) := by
      apply sum_congr rfl
      intro a _
      simp only [g, Set.mem_inter_iff, forall_and, ite_and]
    rw [heq]
    exact h _ fun _ => Set.inter_subset_right
  simpa only [distinctSum, g, ite_and] using distinct_bound hB hg

end Fast.Coloring
