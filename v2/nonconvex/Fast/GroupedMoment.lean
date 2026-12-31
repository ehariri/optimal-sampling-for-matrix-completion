import Fast.PatternCount
import Fast.MaskAverage

/-!
# From exact patterns to a moment of the reused observation mask

The mask expectation is over a single finite set of labels. All uses of an
entry, including a sampled diagonal, read that same Bernoulli bit. The proof
keeps the signed sum for each equality pattern and charges it against the
number of relabelings proved in PatternCount.
-/
noncomputable section

namespace Fast.GroupedMoment
open Finset Patterns
open scoped Classical

/-- The pattern with u classes has at least (4s)^u labelings in the palette.
We need only m ≥ g-u, s ≤ 2m; this handles the extra power in a root trace. -/
theorem charge {a z θ : ℝ} {s m g u : ℕ}
    (ha : 1 ≤ a) (hz : 0 ≤ z) (hθ : 0 ≤ θ) (hle : θ ≤ 1)
    (hsmall : a*z ≤ θ^2) (hex : g ≤ u+m) (hsize : s ≤ 2*m) :
    a^g * z^m ≤ a^u * θ^s := by
  have ha' := le_trans zero_le_one ha
  calc
    _ ≤ a^(u+m) * z^m :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hex) (pow_nonneg hz _)
    _ = a^u * (a*z)^m := by rw [pow_add, mul_pow, mul_assoc]
    _ ≤ a^u * (θ^2)^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ha' hz) hsmall m) (pow_nonneg ha' _)
    _ ≤ _ := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ hle hsize) (pow_nonneg ha' _)

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
  {u : E → X} {v : E → Y} {t : Finset E}

theorem real_mass (hu : Set.InjOn u (t : Set E)) (hv : Set.InjOn v (t : Set E))
    (hs : Palette.SimpleOn u v t)
    (hg : Fintype.card (X ⊕ Y) ≤ 4 * Fintype.card E)
    {F : Finset (Setoid (X ⊕ Y))} (hf : paired u v F t) :
    (∑ R ∈ F, (4 * (Fintype.card E : ℝ)) ^ classes R) * (gain t.card : ℝ) ≤
      48 ^ Fintype.card E * (4 * (Fintype.card E : ℝ)) ^ Fintype.card (X ⊕ Y) := by
  have hh := matching_mass hu hv hs hg hf
  have hh' : (8 * Fintype.card E) ^ Fintype.card (X ⊕ Y) ≤
      16 ^ Fintype.card E * (4 * Fintype.card E) ^ Fintype.card (X ⊕ Y) := by
    rw [show 8 * Fintype.card E = 2 * (4 * Fintype.card E) by omega, mul_pow]
    apply Nat.mul_le_mul_right
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hg).trans_eq
    rw [pow_mul]; rfl
  have hh'' := hh.trans (Nat.mul_le_mul_left _ hh')
  rw [← mul_assoc (3 ^ _), ← mul_pow] at hh''
  exact_mod_cast hh''

local notation "g" => Fintype.card (X ⊕ Y)
local notation "s" => Fintype.card E

/-- The pattern sum after canceling the common palette size. -/
theorem sum_bound (hu : Set.InjOn u (t : Set E)) (hv : Set.InjOn v (t : Set E))
    (hs : Palette.SimpleOn u v t) (hs₀ : 0 < s) (hg : g ≤ 4 * s)
    {F : Finset (Setoid (X ⊕ Y))} (hf : paired u v F t)
    {budget : Setoid (X ⊕ Y) → ℕ}
    (hb : ∀ R ∈ F, g ≤ classes R + budget R ∧ s ≤ 2 * budget R)
    {z θ C : ℝ} (hz : 0 ≤ z) (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hle : θ ≤ 1) (hsmall : 4 * (s : ℝ) * z ≤ θ^2) :
    (∑ R ∈ F, C * z ^ budget R) * (gain t.card : ℝ) ≤ C * (48 * θ)^s := by
  let a : ℝ := 4 * (s : ℝ)
  have ha : 1 ≤ a := by unfold a; exact_mod_cast (by omega : 1 ≤ 4 * s)
  have hac : 0 < a := zero_lt_one.trans_le ha
  have hb' : a^g * (∑ R ∈ F, C * z^budget R) ≤
      C * θ^s * (∑ R ∈ F, a^classes R) := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro R hR
    obtain ⟨h₁,h₂⟩ := hb R hR
    have hh := charge ha hz hθ hle hsmall h₁ h₂
    calc
      _ = C * (a^g * z^budget R) := by ring
      _ ≤ C * (a^classes R * θ^s) := mul_le_mul_of_nonneg_left hh hC
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (pow_pos hac g)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc (C * θ^s)]
  have hm := real_mass hu hv hs hg hf
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ C * θ^s)).trans_eq ?_
  change C * θ^s * (48 ^ s * a ^ g) = a ^ g * (C * (48 * θ)^s)
  ring

variable {A I V : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A bound for a full sum over physical assignments, without any
independence assumption on edge occurrences. Both signs and vector
coefficients are allowed. A single pin is counted as a symbol and
as a class. -/
theorem grouped (hu : Set.InjOn u (t : Set E)) (hv : Set.InjOn v (t : Set E))
    (hs : Palette.SimpleOn u v t) (hs₀ : 0 < s) (hg : g ≤ 4 * s)
    (S : Finset A) (f : A → E → I) (c : A → V)
    (tag : A → Setoid (X ⊕ Y))
    (hker : ∀ a ∈ S, Setoid.ker (f a) = MaskAverage.edgeKernel u v (tag a))
    {p h θ C : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hh : 0 ≤ h) (hC : 0 ≤ C)
    (hθ : 0 ≤ θ) (hle : θ ≤ 1) (hsmall : 4 * (s : ℝ) * (h/p) ≤ θ^2)
    (hexcess : ∀ a ∈ S, classes (tag a) + s ≤
      (univ.image (f a)).card + g + 1)
    (hcoef : ∀ R ∈ S.image tag, MaskAverage.Repeated (MaskAverage.edgeKernel u v R) →
      ‖MaskAverage.tagged S tag c R‖ ≤ C * h^(g + 1 - classes R)) :
    ‖∑ Ω, MaskAverage.weight p Ω • ∑ a ∈ S, MaskAverage.word p (f a) Ω • c a‖ *
      (gain t.card : ℝ) ≤ C * (48 * θ)^s := by
  let edge := MaskAverage.edgeKernel u v
  let F := (S.image tag).filter (fun R => MaskAverage.Repeated (edge R))
  let m := fun R : Setoid (X ⊕ Y) => g + 1 - classes R
  have he (R) (hR : R ∈ S.image tag) (_ : MaskAverage.Repeated (edge R)) :
      s ≤ (MaskAverage.classes (edge R)).card + m R := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hR
    rw [show edge (tag a) = Setoid.ker (f a) from (hker a ha).symm,
      MaskAverage.card_classes_ker]
    have := hexcess a ha
    unfold m
    omega
  have hw : paired u v F t := by
    intro R hR i _
    exact (MaskAverage.repeated_edgeKernel_iff u v R).mp (mem_filter.mp hR).2 i
  have hb (R) (hR : R ∈ F) : g ≤ classes R + m R ∧ s ≤ 2 * m R := by
    obtain ⟨hr,hr'⟩ := mem_filter.mp hR
    have h₁ := MaskAverage.card_le_half hr'
    have h₂ := he R hr hr'
    constructor
    · unfold m; omega
    · omega
  have ha := MaskAverage.grouped_excess hp hp' S f c tag edge m hker he hcoef
  exact (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans
    (sum_bound hu hv hs hs₀ hg hw hb (div_nonneg hh hp.le) hC hθ hle hsmall)

end Fast.GroupedMoment
