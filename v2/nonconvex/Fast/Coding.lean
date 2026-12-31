import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting label pairs on retained edges

The index set of occurrences allows parallel edges. The chosen witness
must differ in at least one endpoint from its retained edge. Each witness
can depend on the assignment being counted. No factor for describing a
particular witness is needed in addition to the three local counts.
-/

open Finset
namespace Fast.Coding

variable {E X Y A B : Type*} [DecidableEq X] [DecidableEq Y]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Fixed labels are `a`, `b`. On the distinguished edge `(x,y)`, replace
these labels by `q` and ask for a nonparallel occurrence with the same pair.
Parallel copies alone impose no constraint and are explicitly excluded. -/
def Witness (S : Finset E) (u : E → X) (v : E → Y)
    (a : X → A) (b : Y → B) (x : X) (y : Y) (q : A × B) : Prop :=
  ∃ e ∈ S, (u e ≠ x ∨ v e ≠ y) ∧
    (if u e = x then q.1 else a (u e)) = q.1 ∧
    (if v e = y then q.2 else b (v e)) = q.2

/-- For disjoint witnesses the two endpoint labels are already specified.
For row-sharing witnesses only the row label is free, and for column-sharing
witnesses only the column label is free. The following union can overcount. -/
def codes (S : Finset E) (u : E → X) (v : E → Y)
    (a : X → A) (b : Y → B) (x : X) (y : Y) : Finset (A × B) :=
  (S.image (fun e => (a (u e), b (v e))) ∪
    (univ ×ˢ ((S.filter fun e => u e = x).image fun e => b (v e)))) ∪
    (((S.filter fun e => v e = y).image fun e => a (u e)) ×ˢ univ)

variable {S : Finset E} {u : E → X} {v : E → Y}
  {a : X → A} {b : Y → B} {x : X} {y : Y} {q : A × B}

theorem mem_codes (hw : Witness S u v a b x y q) :
    q ∈ codes S u v a b x y := by
  obtain ⟨e, he, hn, h₁, h₂⟩ := hw
  by_cases hx : u e = x
  · have hy := hn.resolve_left (not_not.mpr hx)
    rw [if_neg hy] at h₂
    exact mem_union_left _ (mem_union_right _ (mem_product.mpr
      ⟨mem_univ _, mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hx⟩, h₂⟩⟩))
  rw [if_neg hx] at h₁
  by_cases hy : v e = y
  · exact mem_union_right _ (mem_product.mpr
      ⟨mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hy⟩, h₁⟩, mem_univ _⟩)
  rw [if_neg hy] at h₂
  exact mem_union_left _ (mem_union_left _
    (mem_image.mpr ⟨e, he, Prod.ext h₁ h₂⟩))

/-- The local count `s + |A| deg(x) + |B| deg(y)`, with degrees counting
edge occurrences even when the graph is not simple. -/
def budget (S : Finset E) (u : E → X) (v : E → Y) (x : X) (y : Y) (m n : ℕ) : ℕ :=
  S.card + m * (S.filter fun e => u e = x).card + n * (S.filter fun e => v e = y).card

theorem card_codes_le (S : Finset E) (u : E → X) (v : E → Y)
    (a : X → A) (b : Y → B) (x : X) (y : Y) :
    (codes S u v a b x y).card ≤ budget S u v x y (Fintype.card A) (Fintype.card B) := by
  unfold codes budget
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add
  · apply le_trans (card_union_le _ _)
    apply Nat.add_le_add card_image_le
    rw [card_product, card_univ]
    exact Nat.mul_le_mul_left _ card_image_le
  · rw [card_product, card_univ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ card_image_le

theorem local_bound (Q : Finset (A × B)) (hw : ∀ q ∈ Q, Witness S u v a b x y q) :
    Q.card ≤ budget S u v x y (Fintype.card A) (Fintype.card B) :=
  (card_le_card (fun q hq => mem_codes (hw q hq))).trans (card_codes_le S u v a b x y)

omit [DecidableEq X] [DecidableEq Y] [Fintype A] [Fintype B] in
/-- Disjoint case. A witness specifies an ordered pair from the list of
already exposed edges. -/
theorem disjoint_bound (Q : Finset (A × B))
    (hw : ∀ q ∈ Q, ∃ e ∈ S, u e ≠ x ∧ v e ≠ y ∧ (a (u e), b (v e)) = q) :
    Q.card ≤ S.card := by
  have hsub : Q ⊆ S.image (fun e => (a (u e), b (v e))) := by
    intro q hq
    obtain ⟨e, he, _, _, heq⟩ := hw q hq
    exact mem_image.mpr ⟨e, he, heq⟩
  exact (card_le_card hsub).trans card_image_le

omit [DecidableEq Y] [Fintype A] [Fintype B] [DecidableEq A] in
/-- When the row is shared, restrict its first label to an arbitrary
palette. In particular a new class may have a singleton palette. -/
theorem shared_row_bound (Q : Finset (A × B)) (P : Finset A)
    (hw : ∀ q ∈ Q, q.1 ∈ P ∧ ∃ e ∈ S, u e = x ∧ v e ≠ y ∧ b (v e) = q.2) :
    Q.card ≤ P.card * (S.filter fun e => u e = x).card := by
  have hsub : Q ⊆ P ×ˢ ((S.filter fun e => u e = x).image fun e => b (v e)) := by
    intro q hq
    obtain ⟨hp, e, he, hx, _, heq⟩ := hw q hq
    exact mem_product.mpr ⟨hp, mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hx⟩, heq⟩⟩
  apply le_trans (card_le_card hsub)
  rw [card_product]
  exact Nat.mul_le_mul_left _ card_image_le

omit [DecidableEq X] [Fintype A] [Fintype B] [DecidableEq B] in
/-- The column-sharing case with the same convention. -/
theorem shared_col_bound (Q : Finset (A × B)) (P : Finset B)
    (hw : ∀ q ∈ Q, q.2 ∈ P ∧ ∃ e ∈ S, v e = y ∧ u e ≠ x ∧ a (u e) = q.1) :
    Q.card ≤ P.card * (S.filter fun e => v e = y).card := by
  have hsub : Q ⊆ ((S.filter fun e => v e = y).image fun e => a (u e)) ×ˢ P := by
    intro q hq
    obtain ⟨hp, e, he, hy, _, heq⟩ := hw q hq
    exact mem_product.mpr ⟨mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hy⟩, heq⟩, hp⟩
  apply le_trans (card_le_card hsub)
  rw [card_product, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ card_image_le

section SeveralPairs
variable {I : Type*} [Fintype I] [DecidableEq I] {row : I → X} {col : I → Y}

/-- Fixed outside labels and one nonparallel witness per retained pair.
The witness for `i` avoids all other retained pairs. -/
def Admissible (S : Finset E) (u : E → X) (v : E → Y)
    (row : I → X) (col : I → Y) (a : X → A) (b : Y → B) (L : (X → A) × (Y → B)) : Prop :=
  (∀ z, (∀ j, z ≠ row j) → L.1 z = a z) ∧
  (∀ z, (∀ j, z ≠ col j) → L.2 z = b z) ∧
  ∀ i, ∃ e ∈ S, (u e ≠ row i ∨ v e ≠ col i) ∧
    (∀ j, i ≠ j → u e ≠ row j ∧ v e ≠ col j) ∧
    L.1 (u e) = L.1 (row i) ∧ L.2 (v e) = L.2 (col i)

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype I] in
/-- The avoidance property removes all dependence on other retained labels
when producing the local code. -/
theorem witness_of_admissible {L : (X → A) × (Y → B)}
    (h : Admissible S u v row col a b L) (i : I) :
    Witness S u v a b (row i) (col i) (L.1 (row i), L.2 (col i)) := by
  obtain ⟨ha, hb, hw⟩ := h
  obtain ⟨e, he, hn, hother, hx, hy⟩ := hw i
  refine ⟨e, he, hn, ?_, ?_⟩
  · split
    · rfl
    · rename_i hne
      have hfree : ∀ j, u e ≠ row j := fun j =>
        if hij : i = j then hij ▸ hne else (hother j hij).1
      exact (ha _ hfree).symm.trans hx
  · split
    · rfl
    · rename_i hne
      have hfree : ∀ j, v e ≠ col j := fun j =>
        if hij : i = j then hij ▸ hne else (hother j hij).2
      exact (hb _ hfree).symm.trans hy

/-- Count all assignments extending fixed outside labels. The coding map
is injective and the product bound does not require probabilistic independence. -/
theorem fixed_outside_count (F : Finset ((X → A) × (Y → B)))
    (hf : ∀ L ∈ F, Admissible S u v row col a b L) :
    F.card ≤ ∏ i, budget S u v (row i) (col i) (Fintype.card A) (Fintype.card B) := by
  let enc := fun (L : (X → A) × (Y → B)) (i : I) => (L.1 (row i), L.2 (col i))
  let C := fun i => codes S u v a b (row i) (col i)
  have hinj : Set.InjOn enc (F : Set ((X → A) × (Y → B))) := by
    intro L hL K hK heq
    refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
    · by_cases hm : ∃ i, z = row i
      · obtain ⟨i, rfl⟩ := hm
        exact congrArg Prod.fst (congrFun heq i)
      exact ((hf L hL).1 z (not_exists.mp hm)).trans ((hf K hK).1 z (not_exists.mp hm)).symm
    · by_cases hm : ∃ i, z = col i
      · obtain ⟨i, rfl⟩ := hm
        exact congrArg Prod.snd (congrFun heq i)
      exact ((hf L hL).2.1 z (not_exists.mp hm)).trans ((hf K hK).2.1 z (not_exists.mp hm)).symm
  have hsub : F.image enc ⊆ Fintype.piFinset C := by
    intro w hw
    obtain ⟨L, hL, rfl⟩ := mem_image.mp hw
    exact Fintype.mem_piFinset.mpr fun i => mem_codes (witness_of_admissible (hf L hL) i)
  rw [← card_image_of_injOn hinj]
  apply le_trans (card_le_card hsub)
  rw [Fintype.card_piFinset]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => card_codes_le S u v a b (row i) (col i))

end SeveralPairs

section DegreePruning
variable {I Z : Type*} [DecidableEq Z] {t : Finset I}

/-- Distinct endpoints on one side see at most all the edge occurrences. -/
theorem total_degree (S : Finset E) (u : E → Z) {r : I → Z}
    (hr : Set.InjOn r (t : Set I)) :
    ∑ i ∈ t, (S.filter fun e => u e = r i).card ≤ S.card := by
  have h : ∀ e, (t.filter fun i => u e = r i).card ≤ 1 := by
    intro e
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hit, hie⟩ := mem_filter.mp hi
    obtain ⟨hjt, hje⟩ := mem_filter.mp hj
    exact hr hit hjt (hie.symm.trans hje)
  calc
    _ = ∑ e ∈ S, (t.filter fun i => u e = r i).card := by
      simp_rw [card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ ≤ ∑ _e ∈ S, 1 := sum_le_sum fun e _ => h e
    _ = S.card := by simp

/-- At least half a matching survives the threshold `4s/Q` on both
endpoint degrees. The statement uses multiplication to include `Q=0`. -/
theorem prune (S : Finset E) (u : E → X) (v : E → Y) {r : I → X} {c : I → Y}
    (hr : Set.InjOn r (t : Set I)) (hc : Set.InjOn c (t : Set I)) :
    ∃ t' ⊆ t, t.card ≤ 2 * t'.card ∧ ∀ i ∈ t',
      t.card * (S.filter fun e => u e = r i).card ≤ 4 * S.card ∧
      t.card * (S.filter fun e => v e = c i).card ≤ 4 * S.card := by
  classical
  let d := fun i => (S.filter fun e => u e = r i).card + (S.filter fun e => v e = c i).card
  let good := t.filter fun i => t.card * d i ≤ 4 * S.card
  let bad := t \ good
  have hgood : good ⊆ t := filter_subset _ _
  refine ⟨good, hgood, ?_, ?_⟩
  · by_cases hb : bad.Nonempty
    · have hlt : bad.card * (4 * S.card) < t.card * (2 * S.card) := by
        calc
          _ = ∑ _i ∈ bad, 4 * S.card := by simp
          _ < ∑ i ∈ bad, t.card * d i := by
            apply sum_lt_sum_of_nonempty hb
            intro i hi
            obtain ⟨hit, hng⟩ := mem_sdiff.mp hi
            exact lt_of_not_ge fun h => hng (mem_filter.mpr ⟨hit, h⟩)
          _ ≤ ∑ i ∈ t, t.card * d i := sum_le_sum_of_subset_of_nonneg sdiff_subset
            (fun _ _ _ => Nat.zero_le _)
          _ ≤ t.card * (2 * S.card) := by
            rw [← mul_sum, two_mul S.card]
            apply Nat.mul_le_mul_left
            unfold d
            rw [sum_add_distrib]
            exact Nat.add_le_add (total_degree S u hr) (total_degree S v hc)
      have hsmall : 2 * bad.card < t.card := by
        apply Nat.lt_of_mul_lt_mul_right (a := 2 * S.card)
        rw [Nat.mul_comm 2 bad.card, Nat.mul_assoc, ← Nat.mul_assoc 2 2 S.card]
        exact hlt
      have heq : bad.card + good.card = t.card := card_sdiff_add_card_eq_card hgood
      omega
    · have heq : bad.card + good.card = t.card := card_sdiff_add_card_eq_card hgood
      rw [not_nonempty_iff_eq_empty.mp hb, card_empty] at heq
      omega
  · intro i hi
    have h : t.card * d i ≤ 4 * S.card := (mem_filter.mp hi).2
    unfold d at h
    rw [Nat.mul_add] at h
    omega

end DegreePruning

end Fast.Coding
