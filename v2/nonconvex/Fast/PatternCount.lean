import Fast.Patterns
import Mathlib.Algebra.Group.Action.Defs
import Fast.Palette
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Positivity

/-! # Matching count with a weight for every distinct class -/

noncomputable section
namespace Fast.Patterns

open Finset
open scoped Classical

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
  {u : E → X} {v : E → Y} {t : Finset E} {F : Finset (Setoid (X ⊕ Y))}

def gain (q : ℕ) : ℕ := max 1 q ^ ((q+9)/10)

theorem gain_pos (q : ℕ) : 0 < gain q :=
  Nat.pow_pos (by omega)

theorem matching_mass (hu : Set.InjOn u (t : Set E)) (hv : Set.InjOn v (t : Set E))
    (hs : Palette.SimpleOn u v t)
    (hg : Fintype.card (X ⊕ Y) ≤ 4 * Fintype.card E)
    (hf : paired u v F t) :
    (∑ R ∈ F, (4 * Fintype.card E) ^ classes R) * gain t.card ≤
      3 ^ Fintype.card E * (8 * Fintype.card E) ^ Fintype.card (X ⊕ Y) := by
  classical
  have h := Palette.count_ceil hu hv hs (assignments F (Fintype.card E))
    (assignments_repeat hf _)
  rw [assignments_card, ← Fintype.card_sum] at h
  exact (Nat.mul_le_mul_right _ (mass_le F hg)).trans h

/-- Write g = u+e, where e is the number of repeated labels. -/
theorem fixed_excess {a s g e N M : ℕ}
    (hs : 0 < s) (hg : g ≤ 4*s) (he : e ≤ g)
    (h : N * (4*s)^(g-e) * M ≤ a^s * (8*s)^g) :
    N*M ≤ (a*16)^s * (4*s)^e := by
  have h2 : 2^g ≤ 16^s := by
    calc
      2^g ≤ 2^(4*s) := Nat.pow_le_pow_right (by decide) hg
      _ = _ := by rw [pow_mul]; rfl
  apply Nat.le_of_mul_le_mul_right (c := (4*s)^(g-e)) _ (by positivity)
  calc
    _ = N * (4*s)^(g-e) * M := by ring
    _ ≤ a^s * (8*s)^g := h
    _ = a^s * (2^g * (4*s)^g) := by rw [← mul_pow, ← mul_assoc]; rfl
    _ ≤ a^s * (16^s * (4*s)^g) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
    _ = _ := by rw [mul_pow a, mul_assoc (a^s * _), ← pow_add, Nat.add_sub_of_le he, mul_assoc]

/-- Vertex equality patterns including possible hits on one common
pinned symbol. This is the fixed-excess form of Lemma 4.2. -/
theorem matching_count (hu : Set.InjOn u (t : Set E)) (hv : Set.InjOn v (t : Set E))
    (hs : Palette.SimpleOn u v t)
    (hs₀ : 0 < Fintype.card E)
    (hg : Fintype.card (X ⊕ Y) ≤ 4 * Fintype.card E)
    (hf : paired u v F t) {e : ℕ}
    (he : ∀ R ∈ F, classes R + e = Fintype.card (X ⊕ Y)) :
    F.card * gain t.card ≤ 48 ^ Fintype.card E * (4 * Fintype.card E)^e := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨R, hR⟩
  · simp
  refine fixed_excess (a := 3) hs₀ hg (by have := he R hR; omega) ?_
  have eq : (∑ S ∈ F, (4 * Fintype.card E) ^ classes S) =
      F.card * (4 * Fintype.card E) ^ (Fintype.card (X ⊕ Y) - e) := by
    have eh : ∀ i ∈ F, classes i = Fintype.card (X ⊕ Y) - e := by
      intro i hi; have := he i hi; omega
    exact (sum_congr rfl (fun i hi => congrArg (fun k => (4*Fintype.card E)^k) (eh i hi))).trans
      (by rw [sum_const, smul_eq_mul])
  rw [← eq]
  exact matching_mass hu hv hs hg hf

end Fast.Patterns
