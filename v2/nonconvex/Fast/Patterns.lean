import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Setoid.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Fast.Matching
import Fast.Coding

/-!
# Exact equality patterns by relabeling

Each equivalence relation with u classes gives at least (4s)^u
different assignments with labels from Fin (8s), provided there are
at most 4s symbols. This works with a distinguished symbol for the
pin. Only its abstract class matters in this count. The physical
label of that class will be fixed when summing matrix coefficients.
-/

noncomputable section

namespace Fast.Patterns
open Finset
open scoped Classical

variable {Z : Type*} [Fintype Z]

def classes (R : Setoid Z) : ℕ := Nat.card (Quotient R)

theorem classes_le (R : Setoid Z) : classes R ≤ Fintype.card Z := by
  simpa only [classes, Nat.card_eq_fintype_card] using
    Nat.card_le_card_of_surjective (Quotient.mk R) Quotient.mk_surjective

theorem classes_ker {B : Type*} [DecidableEq B] (f : Z → B) :
    classes (Setoid.ker f) = (univ.image f).card := by
  rw [classes, Nat.card_congr (Setoid.quotientKerEquivRange f)]
  simp [Nat.card_eq_fintype_card, ← Set.image_univ]

def lifts (R : Setoid Z) (s : ℕ) : Finset (Z → Fin (8*s)) :=
  univ.filter (fun f => Setoid.ker f = R)

theorem mem_lifts {R : Setoid Z} {s : ℕ} {f : Z → Fin (8*s)} :
    f ∈ lifts R s ↔ Setoid.ker f = R := by simp [lifts]

theorem lift_lower (R : Setoid Z) {s : ℕ} (hg : Fintype.card Z ≤ 4*s) :
    (4*s)^classes R ≤ (lifts R s).card := by
  letI : Fintype (Quotient R) := Fintype.ofFinite _
  let enc : (Quotient R ↪ Fin (8*s)) → Z → Fin (8*s) :=
    fun i z => i (Quotient.mk R z)
  have hinj : Function.Injective enc := by
    intro i j h
    apply Function.Embedding.ext
    intro z
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective z
    exact congrFun h z
  have hn : classes R = Fintype.card (Quotient R) := Nat.card_eq_fintype_card
  calc
    _ ≤ (8*s + 1 - classes R)^classes R := Nat.pow_le_pow_left (by
      have := classes_le R
      omega) _
    _ ≤ (8*s).descFactorial (classes R) := Nat.pow_sub_le_descFactorial _ _
    _ = (univ.image enc).card := by
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, hn]
    _ ≤ _ := by
      apply card_le_card
      intro f hf
      obtain ⟨i, _, rfl⟩ := mem_image.mp hf
      apply mem_lifts.mpr
      apply Setoid.ext
      intro z z'
      rw [Setoid.ker_def]
      exact i.injective.eq_iff.trans Quotient.eq

def palette (S : Finset (Setoid Z)) (s : ℕ) : Finset (Z → Fin (8*s)) :=
  S.biUnion (fun R => lifts R s)

theorem mem_palette {S : Finset (Setoid Z)} {s : ℕ} {f : Z → Fin (8*s)} :
    f ∈ palette S s ↔ Setoid.ker f ∈ S := by
  simp [palette, mem_lifts]

theorem mass_le (S : Finset (Setoid Z)) {s : ℕ} (hg : Fintype.card Z ≤ 4*s) :
    (∑ R ∈ S, (4*s)^classes R) ≤ (palette S s).card := by
  have disj : (S : Set (Setoid Z)).PairwiseDisjoint (fun R => lifts R s) := by
    intro R _ R' _ h
    exact disjoint_left.mpr fun _ hf hg' =>
      h ((mem_lifts.mp hf).symm.trans (mem_lifts.mp hg'))
  rw [palette, card_biUnion disj]
  exact sum_le_sum fun _ _ => lift_lower _ hg

variable {X Y E : Type*} [Fintype X] [Fintype Y]

def repeated (u : E → X) (v : E → Y) (R : Setoid (X ⊕ Y)) (i : E) : Prop :=
  ∃ j, j ≠ i ∧ R (.inl (u j)) (.inl (u i)) ∧ R (.inr (v j)) (.inr (v i))

/-- A family of exact patterns. A pinned symbol can be included among X and Y.
Use a single common symbol for all occurrences of that pin. -/
def paired (u : E → X) (v : E → Y) (F : Finset (Setoid (X ⊕ Y))) (t : Finset E) :=
  ∀ R ∈ F, ∀ i ∈ t, repeated u v R i

def assignments (F : Finset (Setoid (X ⊕ Y))) (s : ℕ) :=
  (palette F s).image (Equiv.sumArrowEquivProdArrow X Y (Fin (8*s)))

theorem assignments_card (F : Finset (Setoid (X ⊕ Y))) (s : ℕ) :
    (assignments F s).card = (palette F s).card :=
  card_image_of_injective _ (Equiv.sumArrowEquivProdArrow X Y (Fin (8*s))).injective

theorem assignments_repeat {F : Finset (Setoid (X ⊕ Y))} {u : E → X} {v : E → Y}
    {t : Finset E} (h : paired u v F t) (s : ℕ) :
    ∀ f ∈ assignments F s, ∀ i ∈ t, ∃ j, j ≠ i ∧
      f.1 (u j) = f.1 (u i) ∧ f.2 (v j) = f.2 (v i) := by
  intro f hf i hi
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
  obtain ⟨j, hji, hu, hv⟩ := h _ (mem_palette.mp hg) i hi
  exact ⟨j, hji, hu, hv⟩

end Fast.Patterns
