import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Setoid.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact equality patterns on a single Bernoulli mask

A word has occurrences `E` and physical labels `I`. All occurrences of a
label use the same Bernoulli draw. The expectation depends only on the
kernel of the labeling map. This lets us sum deterministic coefficients
over a whole pattern before taking norms.
-/

noncomputable section
open Finset
namespace Fast.MaskAverage
open scoped Classical

variable {E I : Type*}

/-- Mass of a specified observation set. -/
def weight [Fintype I] (p : ℝ) (Ω : Finset I) : ℝ :=
  p ^ Ω.card * (1 - p) ^ (Fintype.card I - Ω.card)

/-- The centered observation multiplier. -/
def xi [DecidableEq I] (p : ℝ) (Ω : Finset I) (i : I) : ℝ :=
  (if i ∈ Ω then 1 / p else 0) - 1

def word [Fintype E] [DecidableEq I] (p : ℝ) (f : E → I) (Ω : Finset I) : ℝ :=
  ∏ e, xi p Ω (f e)

def mean [Fintype E] [Fintype I] [DecidableEq I] (p : ℝ) (f : E → I) : ℝ :=
  ∑ Ω, weight p Ω * word p f Ω

/-- Scalar moment for a label used `a` times, including `a = 0`. -/
def moment (p : ℝ) (a : ℕ) : ℝ :=
  p * (1 / p - 1) ^ a + (1 - p) * (-1) ^ a

@[simp] theorem moment_zero (p : ℝ) : moment p 0 = 1 := by
  simp [moment]

theorem moment_one {p : ℝ} (hp : 0 < p) : moment p 1 = 0 := by
  unfold moment
  field_simp
  ring

/-- Two powers give the second moment. Every remaining power costs
at most the inverse observation probability. -/
theorem abs_moment_le {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    {a : ℕ} (ha : 2 ≤ a) : |moment p a| ≤ (1 / p) ^ (a - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  have h1 : 1 ≤ 1 / p := (le_div_iff₀ hp).mpr (by simpa)
  have h0 : 0 ≤ 1 / p - 1 := sub_nonneg.mpr h1
  have h2 : p * (1 / p - 1) ^ 2 + (1 - p) = 1 / p - 1 := by
    field_simp
    ring
  unfold moment
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hp, abs_of_nonneg h0,
    abs_of_nonneg (sub_nonneg.mpr hp'), abs_neg, abs_one, one_pow, mul_one,
    pow_add, show 2 + k - 1 = 1 + k by omega, pow_add, pow_one]
  calc
    _ ≤ p * ((1 / p - 1) ^ 2 * (1 / p) ^ k) + (1 - p) * (1 / p) ^ k := by
      refine add_le_add ?_ (le_mul_of_one_le_right (sub_nonneg.mpr hp') (one_le_pow₀ h1))
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (by linarith) k) (sq_nonneg _)) hp.le
    _ = (p * (1 / p - 1) ^ 2 + (1 - p)) * (1 / p) ^ k := by ring
    _ ≤ _ := by rw [h2]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

section Factorization
variable [Fintype I] [DecidableEq I]

/-- Independence as a finite product identity. The two factors supplied
at each coordinate can differ with that coordinate. -/
theorem factor (p : ℝ) (seen missing : I → ℝ) :
    (∑ Ω : Finset I, weight p Ω *
      ∏ i, if i ∈ Ω then seen i else missing i) =
      ∏ i, (p * seen i + (1 - p) * missing i) := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun Ω _ => ?_
  rw [prod_ite, show (univ.filter fun i => i ∈ Ω) = Ω by ext; simp,
    ← sdiff_eq_filter, prod_mul_distrib, prod_mul_distrib, prod_const, prod_const,
    card_sdiff_of_subset (subset_univ Ω), card_univ, weight]
  ring

omit [DecidableEq I] in
theorem total_mass (p : ℝ) : ∑ Ω : Finset I, weight p Ω = 1 := by
  classical
  simpa using factor p (fun _ : I => 1) (fun _ => 1)

variable [Fintype E]

/-- Fiber of the labeling map. -/
def fiber (f : E → I) (i : I) : Finset E := univ.filter fun e => f e = i

theorem factor_mean_all (p : ℝ) (f : E → I) :
    mean p f = ∏ i, moment p (fiber f i).card := by
  unfold mean moment
  rw [← factor]
  apply sum_congr rfl
  intro Ω _
  congr 1
  rw [word, ← prod_fiberwise' univ f (xi p Ω)]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_const]
  by_cases h : i ∈ Ω <;> simp [fiber, xi, h]

/-- Only labels actually appearing in the word contribute factors. -/
theorem factor_mean (p : ℝ) (f : E → I) :
    mean p f = ∏ i ∈ univ.image f, moment p (fiber f i).card := by
  rw [factor_mean_all]
  symm
  apply prod_subset (subset_univ _)
  intro i _ hi
  have he : fiber f i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    exact hi (mem_image.mpr ⟨e, mem_filter.mp he⟩)
  simp [he]

end Factorization

section Patterns
variable [Fintype E]

/-- The class of a single occurrence in an equality pattern. -/
def cell (r : Setoid E) (e : E) : Finset E := by
  classical
  exact univ.filter fun x => r x e

/-- All nonempty classes of an equality pattern. -/
def classes (r : Setoid E) : Finset (Finset E) := by
  classical
  exact univ.image (cell r)

def patternMean (p : ℝ) (r : Setoid E) : ℝ :=
  ∏ c ∈ classes r, moment p c.card

/-- Every physical entry occurring in the word has a second occurrence. -/
def Repeated (r : Setoid E) : Prop := ∀ e : E, ∃ e' : E, e' ≠ e ∧ r e' e

@[simp] theorem mem_cell {r : Setoid E} {e x : E} :
    x ∈ cell r e ↔ r x e := by
  classical
  simp [cell]

theorem cell_eq_iff {r : Setoid E} {e x : E} :
    cell r x = cell r e ↔ r x e := by
  constructor
  · intro h
    apply mem_cell.mp
    rw [← h]
    exact mem_cell.mpr (r.refl _)
  · intro h
    ext y
    rw [mem_cell, mem_cell]
    exact ⟨fun hy => r.trans hy h, fun hy => r.trans hy (r.symm h)⟩

@[simp] theorem mem_classes {r : Setoid E} {c : Finset E} :
    c ∈ classes r ↔ ∃ e : E, cell r e = c := by
  classical
  simp [classes]

theorem sum_classes_card (r : Setoid E) :
    ∑ c ∈ classes r, c.card = Fintype.card E := by
  classical
  calc
    _ = ∑ c ∈ classes r, (univ.filter fun e => cell r e = c).card := by
      refine sum_congr rfl fun c hc => ?_
      obtain ⟨e, rfl⟩ := mem_classes.mp hc
      congr 1
      ext x
      simp [cell_eq_iff]
    _ = _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      have h : ∀ e : E, cell r e ∈ classes r := fun e => mem_classes.mpr ⟨e, rfl⟩
      simp [h]

theorem repeated_iff (r : Setoid E) :
    Repeated r ↔ ∀ c ∈ classes r, 2 ≤ c.card := by
  constructor
  · intro hr c hc
    obtain ⟨e, rfl⟩ := mem_classes.mp hc
    obtain ⟨e', hn, he⟩ := hr e
    exact one_lt_card.mpr ⟨e', mem_cell.mpr he, e, mem_cell.mpr (r.refl _), hn⟩
  · intro h e
    obtain ⟨x, hx, y, hy, hn⟩ :=
      one_lt_card.mp (h (cell r e) (mem_classes.mpr ⟨e, rfl⟩))
    by_cases hxe : x = e
    · exact ⟨y, by subst x; exact hn.symm, mem_cell.mp hy⟩
    exact ⟨x, hxe, mem_cell.mp hx⟩

theorem card_le_half {r : Setoid E} (hr : Repeated r) :
    (classes r).card ≤ Fintype.card E / 2 := by
  have h := sum_le_sum ((repeated_iff r).mp hr)
  rw [sum_classes_card, sum_const, smul_eq_mul] at h
  omega

theorem patternMean_singleton {p : ℝ} (hp : 0 < p) {r : Setoid E}
    (h : ¬ Repeated r) : patternMean p r = 0 := by
  rw [repeated_iff] at h
  push Not at h
  obtain ⟨c, hc, hlt⟩ := h
  have hpos : 0 < c.card := by
    obtain ⟨e, rfl⟩ := mem_classes.mp hc
    exact card_pos.mpr ⟨e, mem_cell.mpr (r.refl _)⟩
  unfold patternMean
  apply prod_eq_zero hc
  rw [show c.card = 1 by omega, moment_one hp]

theorem patternMean_bound {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (r : Setoid E) :
    |patternMean p r| ≤ (1 / p) ^ (Fintype.card E - (classes r).card) := by
  by_cases hr : Repeated r
  · have h2 := (repeated_iff r).mp hr
    have h1 : ∀ c ∈ classes r, 1 ≤ c.card := fun c hc => le_trans (by decide) (h2 c hc)
    rw [patternMean, abs_prod]
    calc
      _ ≤ ∏ c ∈ classes r, (1 / p) ^ (c.card - 1) :=
        prod_le_prod (fun _ _ => abs_nonneg _) (fun c hc => abs_moment_le hp hp' (h2 c hc))
      _ = _ := by
        rw [prod_pow_eq_pow_sum, sum_tsub_distrib _ h1, sum_classes_card]
        simp
  rw [patternMean_singleton hp hr, abs_zero]
  positivity

variable [DecidableEq I]

theorem classes_ker (f : E → I) :
    classes (Setoid.ker f) = (univ.image f).image (fiber f) := by
  classical
  rw [classes, image_image]
  refine image_congr fun e _ => ?_
  ext x
  simp [fiber, Setoid.ker_def]

theorem fiber_inj (f : E → I) : Set.InjOn (fiber f) ↑(univ.image f) := by
  intro i hi j _ he
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  have h : x ∈ fiber f (f x) := mem_filter.mpr ⟨hx, rfl⟩
  rw [he] at h
  exact (mem_filter.mp h).2

theorem card_classes_ker (f : E → I) :
    (classes (Setoid.ker f)).card = (univ.image f).card := by
  classical
  rw [classes_ker, card_image_of_injOn (fiber_inj f)]

/-- Nonvanishing patterns must have at most half as many distinct edges
as occurrences. -/
theorem card_image_le_half {f : E → I}
    (hr : ∀ e, ∃ e', e' ≠ e ∧ f e' = f e) :
    (univ.image f).card ≤ Fintype.card E / 2 := by
  rw [← card_classes_ker]
  exact card_le_half hr

variable [Fintype I]

theorem mean_eq_patternMean (p : ℝ) (f : E → I) :
    mean p f = patternMean p (Setoid.ker f) := by
  classical
  rw [factor_mean, patternMean, classes_ker, prod_image (fiber_inj f)]

theorem mean_eq_of_ker {J : Type*} [Fintype J] [DecidableEq J] (p : ℝ)
    {f : E → I} {g : E → J} (h : Setoid.ker f = Setoid.ker g) :
    mean p f = mean p g := by
  rw [mean_eq_patternMean, mean_eq_patternMean, h]

theorem mean_eq_zero_of_singleton {p : ℝ} (hp : 0 < p) {f : E → I}
    {e : E} (h : ∀ e', f e' = f e → e' = e) : mean p f = 0 := by
  rw [mean_eq_patternMean]
  apply patternMean_singleton hp
  intro hr
  obtain ⟨e', hn, hr'⟩ := hr e
  exact hn (h e' hr')

theorem mean_bound {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (f : E → I) :
    |mean p f| ≤ (1 / p) ^ (Fintype.card E - (univ.image f).card) := by
  rw [mean_eq_patternMean, ← card_classes_ker]
  exact patternMean_bound hp hp' _

theorem mean_bound_zpow {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (f : E → I) :
    |mean p f| ≤ p ^ (((univ.image f).card : ℤ) - Fintype.card E) := by
  have hc : (univ.image f).card ≤ Fintype.card E :=
    card_image_le.trans_eq card_univ
  refine (mean_bound hp hp' f).trans_eq ?_
  rw [← neg_sub, ← Int.ofNat_sub hc, zpow_neg, zpow_natCast, one_div, inv_pow]

end Patterns

section Regroup
variable {A V : Type*} [Fintype E] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The finite set of kernels realized by the terms in a trace expansion. -/
def patterns (s : Finset A) (f : A → E → I) : Finset (Setoid E) :=
  s.image fun a => Setoid.ker (f a)

/-- Sum of the deterministic coefficients having one specified kernel.
The coefficient type can, for instance, be the complex numbers. -/
def coefficient (s : Finset A) (f : A → E → I) (c : A → V) (r : Setoid E) : V :=
  ∑ a ∈ s with Setoid.ker (f a) = r, c a

/-- Exchange expectation over the mask with the finite trace expansion. -/
theorem exchange (p : ℝ) (s : Finset A) (f : A → E → I) (c : A → V) :
    (∑ Ω, weight p Ω • ∑ a ∈ s, word p (f a) Ω • c a) =
      ∑ a ∈ s, mean p (f a) • c a := by
  simp_rw [Finset.smul_sum, smul_smul, mean, sum_smul]
  rw [sum_comm]

/-- Exact equality patterns can be grouped before taking absolute values.
Only words whose every edge is repeated remain. -/
theorem regroup {p : ℝ} (hp : 0 < p) (s : Finset A) (f : A → E → I) (c : A → V) :
    (∑ Ω, weight p Ω • ∑ a ∈ s, word p (f a) Ω • c a) =
      ∑ r ∈ patterns s f with Repeated r, patternMean p r • coefficient s f c r := by
  rw [exchange]
  have h : ∀ a ∈ s, Setoid.ker (f a) ∈ patterns s f :=
    fun a ha => mem_image.mpr ⟨a, ha, rfl⟩
  rw [← sum_fiberwise_of_maps_to h, sum_filter]
  refine sum_congr rfl fun r _ => ?_
  have hgroup :
      (∑ a ∈ s with Setoid.ker (f a) = r, mean p (f a) • c a) =
        patternMean p r • coefficient s f c r := by
    rw [coefficient, Finset.smul_sum]
    apply sum_congr rfl
    intro a ha
    rw [mean_eq_patternMean, (mem_filter.mp ha).2]
  rw [hgroup]
  split_ifs with hr
  · rfl
  · rw [patternMean_singleton hp hr, zero_smul]

/-- Signed cancellation is preserved inside each exact equality pattern. -/
theorem regroup_bound {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (s : Finset A) (f : A → E → I) (c : A → V) :
    ‖∑ Ω, weight p Ω • ∑ a ∈ s, word p (f a) Ω • c a‖ ≤
      ∑ r ∈ patterns s f with Repeated r,
        (1 / p) ^ (Fintype.card E - (classes r).card) * ‖coefficient s f c r‖ := by
  rw [regroup hp]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (patternMean_bound hp hp' r) (norm_nonneg _)

end Regroup

theorem card_classes_eq_quotient [Fintype E] (r : Setoid E) :
    (classes r).card = Nat.card (Quotient r) := by
  letI : Fintype (Quotient r) := Fintype.ofFinite _
  have himage : (univ.image (Quotient.mk r)) = univ := by
    ext q
    simpa using (Quotient.mk_surjective q)
  have hker : Setoid.ker (Quotient.mk r) = r := Setoid.ker_mk_eq r
  simpa only [hker, himage, card_univ, Nat.card_eq_fintype_card] using
    card_classes_ker (Quotient.mk r)

section Finer
variable {A B V : Type*} [Fintype E] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Sum deterministic coefficients over the terms that have a given tag.
A tag can be finer than the equality pattern on the physical entries. -/
def tagged (s : Finset A) (tag : A → B) (c : A → V) (b : B) : V :=
  ∑ a ∈ s with tag a = b, c a

/-- A finer partition can be used whenever its tag determines the kernel.
Take `B = Setoid Z` to use the equality pattern of all vertex symbols. -/
theorem regroup_fine {p : ℝ} (hp : 0 < p)
    (s : Finset A) (f : A → E → I) (c : A → V) (tag : A → B)
    (kernel : B → Setoid E) (hker : ∀ a ∈ s, Setoid.ker (f a) = kernel (tag a)) :
    (∑ Ω, weight p Ω • ∑ a ∈ s, word p (f a) Ω • c a) =
      ∑ b ∈ s.image tag with Repeated (kernel b),
        patternMean p (kernel b) • tagged s tag c b := by
  rw [exchange]
  have h : ∀ a ∈ s, tag a ∈ s.image tag := fun _ ha => mem_image_of_mem tag ha
  rw [← sum_fiberwise_of_maps_to h, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  have hgroup :
      (∑ a ∈ s with tag a = b, mean p (f a) • c a) =
        patternMean p (kernel b) • tagged s tag c b := by
    rw [tagged, Finset.smul_sum]
    apply sum_congr rfl
    intro a ha
    obtain ⟨ha, hb⟩ := mem_filter.mp ha
    rw [mean_eq_patternMean, hker a ha, hb]
  rw [hgroup]
  split_ifs with hr
  · rfl
  · rw [patternMean_singleton hp hr, zero_smul]

/-- A deterministic trace bound of `C * h^m` for a pattern absorbs its
Bernoulli factor if the graph has enough repeated symbols. -/
theorem per_pattern {p h C : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    {r : Setoid E} {m : ℕ} {z : V}
    (hexcess : Fintype.card E ≤ (classes r).card + m) (hz : ‖z‖ ≤ C * h^m) :
    ‖patternMean p r • z‖ ≤ C * (h / p)^m := by
  have hp1 : 1 ≤ 1 / p := (le_div_iff₀ hp).mpr (by simpa)
  have hm : |patternMean p r| ≤ (1 / p)^m :=
    (patternMean_bound hp hp' r).trans (pow_le_pow_right₀ hp1 (by omega))
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul hm hz (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [div_pow, div_pow, one_pow]
  ring

/-- The grouped estimate including the excess-vertex budget. The
combinatorial count of the surviving tags is separate. -/
theorem grouped_excess {p h C : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (s : Finset A) (f : A → E → I) (c : A → V)
    (tag : A → B) (kernel : B → Setoid E) (budget : B → ℕ)
    (hker : ∀ a ∈ s, Setoid.ker (f a) = kernel (tag a))
    (hexcess : ∀ b ∈ s.image tag, Repeated (kernel b) →
      Fintype.card E ≤ (classes (kernel b)).card + budget b)
    (hcoef : ∀ b ∈ s.image tag, Repeated (kernel b) →
      ‖tagged s tag c b‖ ≤ C * h^(budget b)) :
    ‖∑ Ω, weight p Ω • ∑ a ∈ s, word p (f a) Ω • c a‖ ≤
      ∑ b ∈ s.image tag with Repeated (kernel b), C * (h / p)^(budget b) := by
  rw [regroup_fine hp s f c tag kernel hker]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
  obtain ⟨hb, hr⟩ := mem_filter.mp hb
  exact per_pattern hp hp' (hexcess b hb hr) (hcoef b hb hr)

section Edges
variable {X Y J : Type*}

/-- Exact equality on both endpoints of a bipartite edge. -/
def edgeKernel (u : E → X) (v : E → Y) (r : Setoid (X ⊕ Y)) : Setoid E :=
  Setoid.ker fun e => (Quotient.mk r (.inl (u e)), Quotient.mk r (.inr (v e)))

omit [Fintype E] in
@[simp] theorem edgeKernel_iff {u : E → X} {v : E → Y} {r : Setoid (X ⊕ Y)}
    {i j : E} :
    edgeKernel u v r i j ↔
      r (.inl (u i)) (.inl (u j)) ∧ r (.inr (v i)) (.inr (v j)) := by
  simp [edgeKernel, Setoid.ker_def, Quotient.eq]

omit [Fintype E] in
theorem repeated_edgeKernel_iff (u : E → X) (v : E → Y) (r : Setoid (X ⊕ Y)) :
    Repeated (edgeKernel u v r) ↔
      ∀ i : E, ∃ j, j ≠ i ∧ r (.inl (u j)) (.inl (u i)) ∧ r (.inr (v j)) (.inr (v i)) := by
  simp only [Repeated, edgeKernel_iff]

omit [Fintype E] [Fintype I] [DecidableEq I] in
/-- The tagged row/column partition determines all physical coincidences,
including multiplicities and shared endpoints. -/
theorem edgeKernel_ker (u : E → X) (v : E → Y) (x : X → I) (y : Y → J) :
    Setoid.ker (fun e => (x (u e), y (v e))) =
      edgeKernel u v (Setoid.ker (Sum.map x y)) := by
  apply Setoid.ext
  intro i j
  simp [edgeKernel_iff, Setoid.ker_def]

/-- Apply the regrouping theorem to a sum over labelings of two sides.
The set of labelings can impose arbitrary fixed-coordinate restrictions. -/
theorem regroup_edges [Fintype J] [DecidableEq J]
    {p : ℝ} (hp : 0 < p) (s : Finset A) (u : E → X) (v : E → Y)
    (x : A → X → I) (y : A → Y → J) (c : A → V) :
    (∑ Ω, weight p Ω •
      ∑ a ∈ s, word p (fun e => (x a (u e), y a (v e))) Ω • c a) =
    ∑ r ∈ s.image (fun a => Setoid.ker (Sum.map (x a) (y a)))
      with Repeated (edgeKernel u v r),
      patternMean p (edgeKernel u v r) •
        tagged s (fun a => Setoid.ker (Sum.map (x a) (y a))) c r :=
  regroup_fine hp s _ c _ (edgeKernel u v) (fun a _ => edgeKernel_ker u v (x a) (y a))

end Edges
end Finer

section FixedSize

/-- The probability of count `k` when there are `n` labels. -/
def countMass (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  p ^ k * (1 - p) ^ (n - k) * n.choose k

theorem countMass_sum (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), countMass n p k = 1 := by
  unfold countMass
  rw [← add_pow, add_sub_cancel, one_pow]

/-- Subtract successive count probabilities after clearing the positive
factor `k + 1`. No division by `p` or `1 - p` is needed at the endpoints. -/
theorem countMass_difference {n k : ℕ} (hk : k < n) (p : ℝ) :
    (countMass n p (k + 1) - countMass n p k) * ((k : ℝ) + 1) =
      (p ^ k * (1 - p) ^ (n - (k + 1)) * n.choose k) * (p * n + p - (k + 1)) := by
  have bc : (n.choose (k + 1) : ℝ) * (k + 1) =
      (n.choose k : ℝ) * (n - (k : ℝ)) := by
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast Nat.choose_succ_right_eq n k
  unfold countMass
  rw [sub_mul, mul_assoc (_ * _), bc, pow_succ,
    show n - k = n - (k + 1) + 1 by omega, pow_succ (1 - p)]
  ring

theorem countMass_mode {n m k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : p * (n : ℝ) = m) (hmn : m ≤ n) (hk : k ≤ n) :
    countMass n p k ≤ countMass n p m := by
  have nn (i : ℕ) : 0 ≤ p ^ i * (1 - p) ^ (n - (i + 1)) * n.choose i :=
    mul_nonneg (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))
      (Nat.cast_nonneg _)
  rcases le_total k m with h | h
  · have inc (j : ℕ) (hkj : k ≤ j) (hjm : j ≤ m) :
        countMass n p k ≤ countMass n p j := by
      induction j, hkj using Nat.le_induction with
      | base => exact le_rfl
      | succ i _ ih =>
        apply (ih (by omega)).trans
        apply sub_nonneg.mp
        apply nonneg_of_mul_nonneg_left _ (show 0 < (i : ℝ) + 1 by positivity)
        rw [countMass_difference (show i < n by omega), hm]
        have hi : (i : ℝ) + 1 ≤ m := by exact_mod_cast hjm
        exact mul_nonneg (nn i) (by linarith)
    exact inc m h le_rfl
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hmi ih =>
      apply le_trans _ (ih (by omega))
      apply sub_nonpos.mp
      apply nonpos_of_mul_nonpos_left _ (show 0 < (i : ℝ) + 1 by positivity)
      rw [countMass_difference (show i < n by omega), hm]
      have hi : (m : ℝ) ≤ i := by exact_mod_cast hmi
      exact mul_nonpos_of_nonneg_of_nonpos (nn i) (by linarith)

/-- The probability of the mean count is at least `1 / (n + 1)`. -/
theorem countMass_lower {n m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : p * (n : ℝ) = m) (hmn : m ≤ n) :
    1 ≤ ((n : ℝ) + 1) * countMass n p m := by
  calc
    _ = ∑ k ∈ range (n + 1), countMass n p k := (countMass_sum n p).symm
    _ ≤ ∑ _k ∈ range (n + 1), countMass n p m :=
      sum_le_sum fun k hk => countMass_mode hp hp' hm hmn (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = _ := by simp

variable [Fintype I]

theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (Ω : Finset I) :
    0 ≤ weight p Ω :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

/-- The scalar can itself be the failure probability of a randomized
computation conditional on the observed mask. -/
def bernoulli (p : ℝ) (f : Finset I → ℝ) : ℝ := ∑ Ω, weight p Ω * f Ω

def fixed (m : ℕ) (f : Finset I → ℝ) : ℝ :=
  (∑ Ω ∈ powersetCard m univ, f Ω) / (Fintype.card I).choose m

theorem fixed_nonneg {f : Finset I → ℝ} (hf : ∀ Ω, 0 ≤ f Ω) (m : ℕ) :
    0 ≤ fixed m f :=
  div_nonneg (sum_nonneg fun Ω _ => hf Ω) (Nat.cast_nonneg _)

theorem layer_eq {m : ℕ} (hm : m ≤ Fintype.card I) (p : ℝ) (f : Finset I → ℝ) :
    (∑ Ω ∈ powersetCard m univ, weight p Ω * f Ω) =
      countMass (Fintype.card I) p m * fixed m f := by
  have hc : ((Fintype.card I).choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  calc
    _ = (p ^ m * (1 - p) ^ (Fintype.card I - m)) * ∑ Ω ∈ powersetCard m univ, f Ω := by
      rw [mul_sum]
      refine sum_congr rfl fun Ω hΩ => ?_
      rw [weight, (mem_powersetCard.mp hΩ).2]
    _ = _ := by rw [countMass, fixed]; field_simp

/-- Transfer from independent sampling at the same mean count to sampling
without replacement. No monotonicity of the failure probability is assumed. -/
theorem fixed_le_bernoulli {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : p * (Fintype.card I : ℝ) = m) (hmn : m ≤ Fintype.card I)
    {f : Finset I → ℝ} (hf : ∀ Ω, 0 ≤ f Ω) :
    fixed m f ≤ ((Fintype.card I : ℝ) + 1) * bernoulli p f := by
  have hc := countMass_lower hp hp' hm hmn
  refine (le_mul_of_one_le_left (fixed_nonneg hf m) hc).trans ?_
  rw [mul_assoc, ← layer_eq hmn]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun Ω _ _ => mul_nonneg (weight_nonneg hp hp' Ω) (hf Ω))) (by positivity)

end FixedSize

section Failure
open MeasureTheory

variable [Fintype I] {A : Type*} {p : ℝ}

/-- Probability of a mask event under independent sampling. -/
def probability (p : ℝ) (bad : Finset I → Prop) : ℝ :=
  bernoulli p (fun Ω => if bad Ω then 1 else 0)

theorem bernoulli_mono (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f g : Finset I → ℝ} (h : ∀ Ω, f Ω ≤ g Ω) :
    bernoulli p f ≤ bernoulli p g :=
  sum_le_sum fun Ω _ => mul_le_mul_of_nonneg_left (h Ω) (weight_nonneg hp hp' Ω)

theorem bernoulli_const (p x : ℝ) : bernoulli p (fun _ : Finset I => x) = x := by
  rw [bernoulli, ← sum_mul, total_mass, one_mul]

theorem bernoulli_add (p : ℝ) (f g : Finset I → ℝ) :
    bernoulli p (fun Ω => f Ω + g Ω) = bernoulli p f + bernoulli p g := by
  simp only [bernoulli, mul_add, sum_add_distrib]

theorem bernoulli_sum (p : ℝ) (s : Finset A) (f : A → Finset I → ℝ) :
    bernoulli p (fun Ω => ∑ a ∈ s, f a Ω) = ∑ a ∈ s, bernoulli p (f a) := by
  simp only [bernoulli, mul_sum]
  rw [sum_comm]

/-- A finite Markov bound on any event included in the indicated tail. -/
theorem moment_tail (hp : 0 ≤ p) (hp' : p ≤ 1)
    {x : Finset I → ℝ} (hx : ∀ Ω, 0 ≤ x Ω) {t δ : ℝ} (ht : 0 < t)
    {bad : Finset I → Prop} (hbad : ∀ Ω, bad Ω → t ≤ x Ω) (k : ℕ)
    (hm : bernoulli p (fun Ω => x Ω ^ k) ≤ δ * t ^ k) :
    probability p bad ≤ δ := by
  apply le_of_mul_le_mul_right _ (pow_pos ht k)
  rw [probability, bernoulli, sum_mul]
  refine le_trans (sum_le_sum ?_) hm
  intro Ω _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg hp hp' Ω)
  split_ifs with h
  · rw [one_mul]
    exact pow_le_pow_left₀ ht.le (hbad Ω h) k
  · rw [zero_mul]
    exact pow_nonneg (hx Ω) _

omit [Fintype I] in
private theorem hit_sum (s : Finset A) (bad : A → Finset I → Prop) (Ω : Finset I)
    (h : ∃ a ∈ s, bad a Ω) :
    (1 : ℝ) ≤ ∑ a ∈ s, if bad a Ω then (1 : ℝ) else 0 := by
  obtain ⟨a, ha, hb⟩ := h
  have nn (i : A) (_ : i ∈ s) : (0 : ℝ) ≤ if bad i Ω then 1 else 0 := by
    split_ifs <;> simp
  simpa only [if_pos hb] using single_le_sum nn ha

/-- No independence is assumed between the mask events being combined. -/
theorem failure_union (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : Finset A) (bad : A → Finset I → Prop)
    {failure : Finset I → Prop} (hcover : ∀ Ω, failure Ω → ∃ a ∈ s, bad a Ω) :
    probability p failure ≤ ∑ a ∈ s, probability p (bad a) := by
  unfold probability
  rw [← bernoulli_sum]
  refine bernoulli_mono hp hp' fun Ω => ?_
  split_ifs with h
  · exact hit_sum s bad Ω (hcover Ω h)
  · exact sum_nonneg fun _ _ => by split_ifs <;> simp

variable {Y : Type*} [MeasurableSpace Y]

/-- The seed may encode a whole adaptive run. The step predicates need
not depend on disjoint coordinates of that seed. -/
def firstFailure (ok : ℕ → Y → Prop) (t : ℕ) : Set Y :=
  {y | (∀ i < t, ok i y) ∧ ¬ok t y}

omit [MeasurableSpace Y] in
/-- An infinite run can only fail first on a finite set of vulnerable
steps if every other step is deterministic under preceding success. -/
theorem failure_cover (ok : ℕ → Y → Prop) (steps : Finset ℕ)
    (hsafe : ∀ t ∉ steps, ∀ y, (∀ i < t, ok i y) → ok t y) :
    {y | ¬ ∀ i, ok i y} ⊆ ⋃ t ∈ steps, firstFailure ok t := by
  intro y hy
  have h : ∃ i, ¬ ok i y := not_forall.mp hy
  have hprev : ∀ i < Nat.find h, ok i y :=
    fun _ hi => not_not.mp (Nat.find_min h hi)
  have ht : Nat.find h ∈ steps := by
    by_contra hn
    exact Nat.find_spec h (hsafe _ hn y hprev)
  exact Set.mem_iUnion₂.mpr ⟨_, ht, hprev, Nat.find_spec h⟩

/-- The numerical failure budget is charged only at possible first failures. -/
theorem first_failure_bound (μ : Measure Y) [IsProbabilityMeasure μ]
    (ok : ℕ → Y → Prop) (steps : Finset ℕ)
    (hsafe : ∀ t ∉ steps, ∀ y, (∀ i < t, ok i y) → ok t y)
    (δ : ℕ → ℝ) (htail : ∀ t ∈ steps, μ.real (firstFailure ok t) ≤ δ t) :
    μ.real {y | ¬ ∀ i, ok i y} ≤ ∑ t ∈ steps, δ t :=
  (measureReal_mono (failure_cover ok steps hsafe)).trans
    ((measureReal_biUnion_finset_le steps (firstFailure ok)).trans (sum_le_sum htail))

/-- Conditional numerical error on one specified mask. -/
def runFailure (μ : Measure Y) (ok : Finset I → ℕ → Y → Prop) (Ω : Finset I) : ℝ :=
  μ.real {y | ¬ ∀ i, ok Ω i y}

/-- Integrating the numerical failure budget over good masks loses no
extra factor. On a bad mask its total conditional cost is at most one. -/
theorem failure_budget (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : Finset A) (bad : A → Finset I → Prop)
    (α : A → ℝ) (hmask : ∀ a ∈ s, probability p (bad a) ≤ α a)
    (μ : Measure Y) [IsProbabilityMeasure μ] (ok : Finset I → ℕ → Y → Prop)
    {β : ℝ} (hβ : 0 ≤ β)
    (hnum : ∀ Ω, (∀ a ∈ s, ¬ bad a Ω) → runFailure μ ok Ω ≤ β) :
    bernoulli p (runFailure μ ok) ≤ (∑ a ∈ s, α a) + β := by
  let hit (Ω : Finset I) := ∃ a ∈ s, bad a Ω
  have hpoint : ∀ Ω, runFailure μ ok Ω ≤ (if hit Ω then (1 : ℝ) else 0) + β := by
    intro Ω
    split_ifs with h
    · exact (measureReal_le_one (μ := μ)).trans (le_add_of_nonneg_right hβ)
    · rw [zero_add]
      exact hnum Ω fun a ha hb => h ⟨a, ha, hb⟩
  refine (bernoulli_mono hp hp' hpoint).trans ?_
  rw [bernoulli_add, bernoulli_const]
  have hh := (failure_union hp hp' s bad (failure := hit) fun _ h => h).trans (sum_le_sum hmask)
  refine add_le_add (le_trans (le_of_eq ?_) hh) le_rfl
  unfold probability
  apply congrArg (bernoulli p)
  funext Ω
  split_ifs <;> rfl

/-- The exceptional times may depend on the mask. There is no union over
the total number of iterations, finite or infinite. -/
theorem all_steps_budget (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : Finset A) (bad : A → Finset I → Prop)
    (α : A → ℝ) (hmask : ∀ a ∈ s, probability p (bad a) ≤ α a)
    (μ : Measure Y) [IsProbabilityMeasure μ] (ok : Finset I → ℕ → Y → Prop)
    (steps : Finset I → Finset ℕ) (δ : Finset I → ℕ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β)
    (hnum : ∀ Ω, (∀ a ∈ s, ¬ bad a Ω) →
      (∀ t ∉ steps Ω, ∀ y, (∀ i < t, ok Ω i y) → ok Ω t y) ∧
      (∀ t ∈ steps Ω, μ.real (firstFailure (ok Ω) t) ≤ δ Ω t) ∧
      (∑ t ∈ steps Ω, δ Ω t) ≤ β) :
    bernoulli p (runFailure μ ok) ≤ (∑ a ∈ s, α a) + β := by
  apply failure_budget hp hp' s bad α hmask μ ok hβ
  intro Ω hg
  obtain ⟨hdet, htail, hsum⟩ := hnum Ω hg
  exact (first_failure_bound μ _ _ hdet _ htail).trans hsum


/-- Conditional probability of success of the entire run on one mask. -/
def runSuccess (μ : Measure Y) (ok : Finset I → ℕ → Y → Prop) (Ω : Finset I) : ℝ :=
  μ.real {y | ∀ i, ok Ω i y}

omit [Fintype I] in
theorem run_total (μ : Measure Y) [IsProbabilityMeasure μ]
    (ok : Finset I → ℕ → Y → Prop) (Ω : Finset I)
    (hm : MeasurableSet {y | ∀ i, ok Ω i y}) :
    runSuccess μ ok Ω + runFailure μ ok Ω = 1 := by
  change μ.real {y | ∀ i, ok Ω i y} + μ.real {y | ∀ i, ok Ω i y}ᶜ = 1
  rw [measureReal_compl hm, measureReal_univ_eq_one, add_sub_cancel]

theorem fixed_add (m : ℕ) (f g : Finset I → ℝ) :
    fixed m (fun Ω => f Ω + g Ω) = fixed m f + fixed m g := by
  simp only [fixed, sum_add_distrib, add_div]

theorem fixed_one {m : ℕ} (hm : m ≤ Fintype.card I) :
    fixed m (fun _ : Finset I => 1) = 1 := by
  have hc : ((Fintype.card I).choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  rw [fixed, sum_const, nsmul_eq_mul, mul_one, card_powersetCard, card_univ, div_self hc]

/-- Pass from a bound on the joint failure mass to success bounds for
both sampling laws. The second assertion only applies at an integer mean. -/
theorem success_of_failure (hp : 0 ≤ p) (hp' : p ≤ 1)
    (μ : Measure Y) [IsProbabilityMeasure μ] (ok : Finset I → ℕ → Y → Prop)
    (hmeas : ∀ Ω, MeasurableSet {y | ∀ i, ok Ω i y})
    {δ : ℝ} (hfail : bernoulli p (runFailure μ ok) ≤ δ) :
    1 - δ ≤ bernoulli p (runSuccess μ ok) ∧
    ∀ m : ℕ, m ≤ Fintype.card I → p * (Fintype.card I : ℝ) = m →
      1 - ((Fintype.card I : ℝ) + 1) * δ ≤ fixed m (runSuccess μ ok) := by
  have h : (fun Ω => runSuccess μ ok Ω + runFailure μ ok Ω) = fun _ => 1 :=
    funext fun Ω => run_total μ ok Ω (hmeas Ω)
  constructor
  · have ht := bernoulli_add p (runSuccess μ ok) (runFailure μ ok)
    rw [h, bernoulli_const] at ht
    linarith only [ht, hfail]
  intro m hmn hm
  have ht := fixed_add m (runSuccess μ ok) (runFailure μ ok)
  rw [h, fixed_one hmn] at ht
  have hf := fixed_le_bernoulli hp hp' hm hmn (f := runFailure μ ok)
    (fun _ => measureReal_nonneg)
  linarith only [ht, hf.trans (mul_le_mul_of_nonneg_left hfail (by positivity))]

/-- Slack for conditioning on a fixed count when at most three mask
events and eight times the rank many numerical events cost `n⁻²⁰` each. -/
theorem square_slack {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n) :
    ((n : ℝ)^2 + 1) * ((3 + 8 * (r : ℝ)) * (1 / (n : ℝ)^20)) ≤ 1 / (n : ℝ)^10 := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr' : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hpos : 0 < (n : ℝ) := by linarith
  have hn7 : 20 ≤ (n : ℝ)^7 :=
    le_trans (by norm_num : (20 : ℝ) ≤ 2^7) (pow_le_pow_left₀ (by norm_num) hn' _)
  have ha : (n : ℝ)^2 + 1 ≤ 2 * (n : ℝ)^2 := by nlinarith
  have hb : 3 + 8 * (r : ℝ) ≤ 10 * n := by linarith
  calc
    _ = (((n : ℝ)^2 + 1) * (3 + 8 * r)) / (n : ℝ)^20 := by ring
    _ ≤ (2 * (n : ℝ)^2 * (10 * n)) / (n : ℝ)^20 :=
      div_le_div_of_nonneg_right (mul_le_mul ha hb (by positivity) (by positivity)) (by positivity)
    _ = (20 / (n : ℝ)^7) * (1 / (n : ℝ)^10) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (pow_pos hpos 7)).mpr hn7)

/-- The numerical budget in the paper, with failure at each vulnerable
time bounded on the event of prior success. The seed may encode all draws
and the step predicates may refer to the entire preceding history. -/
theorem square_run_success {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ n)
    (hsize : Fintype.card I = n ^ 2) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : Finset A) (hs : s.card ≤ 3) (bad : A → Finset I → Prop)
    (hmask : ∀ a ∈ s, probability p (bad a) ≤ 1 / (n : ℝ)^20)
    (μ : Measure Y) [IsProbabilityMeasure μ] (ok : Finset I → ℕ → Y → Prop)
    (hmeas : ∀ Ω, MeasurableSet {y | ∀ i, ok Ω i y})
    (steps : Finset I → Finset ℕ)
    (hnum : ∀ Ω, (∀ a ∈ s, ¬ bad a Ω) →
      (steps Ω).card ≤ 8 * r ∧
      (∀ t ∉ steps Ω, ∀ y, (∀ i < t, ok Ω i y) → ok Ω t y) ∧
      (∀ t ∈ steps Ω, μ.real (firstFailure (ok Ω) t) ≤ 1 / (n : ℝ)^20)) :
    1 - 1 / (n : ℝ)^10 ≤ bernoulli p (runSuccess μ ok) ∧
    ∀ m : ℕ, m ≤ n^2 → p * (n : ℝ)^2 = m →
      1 - 1 / (n : ℝ)^10 ≤ fixed m (runSuccess μ ok) := by
  let d : ℝ := 1 / (n : ℝ)^20
  have hd : 0 ≤ d := by unfold d; positivity
  have hfail : bernoulli p (runFailure μ ok) ≤ (3 + 8 * (r : ℝ)) * d := by
    have hβ : 0 ≤ 8 * (r : ℝ) * d := by positivity
    refine (all_steps_budget hp hp' s bad (fun _ => d) hmask μ ok steps
      (fun _ _ => d) hβ ?_).trans ?_
    · intro Ω hg
      obtain ⟨hc, hsaf, hb⟩ := hnum Ω hg
      refine ⟨hsaf, hb, ?_⟩
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hd
    · rw [sum_const, nsmul_eq_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hd) le_rfl
  obtain ⟨hb, hf⟩ := success_of_failure hp hp' μ ok hmeas hfail
  have hx : ((Fintype.card I : ℝ) + 1) * ((3 + 8 * (r : ℝ)) * d) ≤ 1 / (n : ℝ)^10 := by
    rw [hsize, Nat.cast_pow]
    exact square_slack hn hr
  constructor
  · refine (sub_le_sub_left ?_ _).trans hb
    exact (le_mul_of_one_le_left (by positivity) (by simp)).trans hx
  · intro m hm hmean
    refine (sub_le_sub_left hx _).trans (hf m ?_ ?_)
    · simpa only [hsize] using hm
    · simpa only [hsize, Nat.cast_pow] using hmean


/-- Probability generating function of the mask count, at an arbitrary
real argument. In particular `a = 2` gives `(1+p)^N`. -/
theorem count_pgf (p a : ℝ) :
    bernoulli p (fun Ω : Finset I => a ^ Ω.card) =
      (p * a + (1 - p)) ^ Fintype.card I := by
  have term (Ω : Finset I) :
      (∏ i, if i ∈ Ω then a else 1) = a ^ Ω.card := by
    rw [prod_ite_mem, univ_inter, prod_const]
  simpa only [term, mul_one, prod_const, card_univ] using
    factor p (fun _ : I => a) (fun _ => 1)

/-- An upper tail for the realized observation count. -/
theorem count_upper_tail (hp : 0 ≤ p) (hp' : p ≤ 1) :
    probability p (fun Ω : Finset I => 2 * p * Fintype.card I < (Ω.card : ℝ)) ≤
      Real.exp (-(p * Fintype.card I) / 3) := by
  let a : ℝ := p * Fintype.card I
  have ha : 0 ≤ a := by unfold a; positivity
  have hlog : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine moment_tail hp hp' (x := fun Ω : Finset I => 2 ^ Ω.card)
    (fun _ => by positivity) (Real.exp_pos (4 * a / 3)) ?_ 1 ?_
  · intro Ω hΩ
    change Real.exp (4 * a / 3) ≤ 2 ^ Ω.card
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_nat_mul,
      Real.exp_le_exp]
    have hm : 2 * a ≤ (Ω.card : ℝ) := by unfold a; linarith
    linarith only [mul_le_mul hm hlog (by norm_num) (Nat.cast_nonneg _)]
  · simp only [pow_one, count_pgf]
    rw [← Real.exp_add, show -(p * Fintype.card I) / 3 + 4 * a / 3 =
      (Fintype.card I : ℝ) * p by unfold a; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp p]) _

theorem count_failure (hp : 0 ≤ p) (hp' : p ≤ 1)
    {n : ℕ} (hn : 0 < n) (hs : 60 * Real.log n ≤ p * Fintype.card I) :
    probability p (fun Ω : Finset I => 2 * p * Fintype.card I < (Ω.card : ℝ)) ≤
      1 / (n : ℝ)^20 := by
  refine (count_upper_tail hp hp').trans ?_
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ Real.exp (-((20 : ℕ) * Real.log (n : ℝ))) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn', one_div]

end Failure
end Fast.MaskAverage
