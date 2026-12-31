import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Selecting matching edges that avoid each other's witnesses

For a directed relation of outdegree at most `d`, double counting finds
an element of indegree at most `d` inside every nonempty induced relation.
Choosing that element and removing all its neighbors deletes at most
`2*d+1` elements. In a matching, a witness consisting of two vertices
can touch at most two matched edges, so one fifth of the edges suffice.
-/

open Finset

namespace Fast.Matching

section Directed

variable {α : Type*} {s : Finset α} {d : ℕ} {D : α → α → Prop} [DecidableRel D]

/-- A nonempty relation with bounded outdegree has a vertex of at most
the same indegree. Loops can be counted in both degrees. -/
theorem small_indegree (hs : s.Nonempty)
    (hout : ∀ i ∈ s, (s.filter (D i)).card ≤ d) :
    ∃ i ∈ s, (s.filter (fun j => D j i)).card ≤ d := by
  have heq : ∑ i ∈ s, (s.filter (fun j => D j i)).card =
      ∑ j ∈ s, (s.filter (D j)).card := by
    simp_rw [card_eq_sum_ones, sum_filter]
    exact sum_comm
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty hs h
  exact (not_lt_of_ge (heq.le.trans (sum_le_sum hout))) hlt

/-- There is an independent subset containing at least a `1/(2*d+1)`
fraction of the vertices. Independence excludes arcs in either direction
between distinct selected vertices. -/
theorem independent (hout : ∀ i ∈ s, (s.filter (D i)).card ≤ d) :
    ∃ t ⊆ s, s.card ≤ (2 * d + 1) * t.card ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ¬ D i j := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, by simp⟩
    obtain ⟨i, hi, hin⟩ := small_indegree hs hout
    let out := s.filter (D i)
    let inc := s.filter (fun j => D j i)
    let closed := insert i (out ∪ inc)
    have hclosed : closed.card ≤ 2 * d + 1 := by
      have h₁ := card_insert_le i (out ∪ inc)
      have h₂ := card_union_le out inc
      have h₃ : out.card ≤ d := hout i hi
      change inc.card ≤ d at hin
      change (insert i (out ∪ inc)).card ≤ 2 * d + 1
      omega
    let rest := s \ closed
    have hir : i ∉ rest := by simp [rest, closed]
    have hrest : rest ⊂ s := ⟨sdiff_subset, fun h => hir (h hi)⟩
    have hout' : ∀ j ∈ rest, (rest.filter (D j)).card ≤ d := by
      intro j hj
      apply le_trans _ (hout j (hrest.1 hj))
      exact card_le_card fun k hk =>
        mem_filter.mpr ⟨hrest.1 (mem_filter.mp hk).1, (mem_filter.mp hk).2⟩
    obtain ⟨t, ht, hsize, hind⟩ := ih rest hrest hout'
    have hts := Subset.trans ht hrest.1
    have havoid (j : α) (hj : j ∈ t) : ¬ D i j ∧ ¬ D j i := by
      have hn := (mem_sdiff.mp (ht hj)).2
      constructor
      · exact fun h => hn (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hts hj, h⟩)))
      · exact fun h => hn (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hts hj, h⟩)))
    refine ⟨insert i t, insert_subset hi hts, ?_, ?_⟩
    · have hcard : s.card ≤ rest.card + closed.card := card_le_card_sdiff_add_card
      rw [card_insert_of_notMem (fun h => hir (ht h)), Nat.mul_succ]
      omega
    · intro j hj k hk hne
      rcases mem_insert.mp hj with rfl | hjt <;> rcases mem_insert.mp hk with rfl | hkt
      · exact (hne rfl).elim
      · exact (havoid _ hkt).1
      · exact (havoid _ hjt).2
      · exact hind _ hjt _ hkt hne

theorem one_fifth (hout : ∀ i ∈ s, (s.filter (D i)).card ≤ 2) :
    ∃ t ⊆ s, s.card ≤ 5 * t.card ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ¬ D i j :=
  independent hout

end Directed

section Witnesses

variable {α V : Type*} {s : Finset α} {incident : V → α → Prop}

/-- In a matching each vertex is incident to at most one edge indexed by `s`.
The model allows arbitrary vertex types, including a disjoint union of rows
and columns. -/
def IsMatching (s : Finset α) (incident : V → α → Prop) : Prop :=
  ∀ z, ∀ i ∈ s, ∀ j ∈ s, incident z i → incident z j → i = j

/-- The two vertices of a witness can touch at most two matched edges. -/
theorem contacts_le_two
    [∀ z, DecidablePred (incident z)] (hm : IsMatching s incident) (x y : V) :
    (s.filter fun j => incident x j ∨ incident y j).card ≤ 2 := by
  classical
  have hsingle (z : V) : (s.filter (incident z)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨his, hiz⟩ := mem_filter.mp hi
    obtain ⟨hjs, hjz⟩ := mem_filter.mp hj
    exact hm z i his j hjs hiz hjz
  let X := s.filter (incident x)
  let Y := s.filter (incident y)
  have hsub : (s.filter fun j => incident x j ∨ incident y j) ⊆ X ∪ Y := by
    intro j hj
    obtain ⟨hjs, hx | hy⟩ := mem_filter.mp hj
    · exact mem_union_left _ (mem_filter.mpr ⟨hjs, hx⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hjs, hy⟩)
  exact (card_le_card hsub).trans
    ((card_union_le X Y).trans (Nat.add_le_add (hsingle x) (hsingle y)))

/-- Given any witness pair for each matched edge, retain at least a fifth
of the edges such that neither vertex of a witness meets a *different*
retained edge. A witness is permitted to meet its own edge. -/
theorem witness_selection (hm : IsMatching s incident) (w : α → V × V) :
    ∃ t ⊆ s, s.card ≤ 5 * t.card ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ¬ incident (w i).1 j ∧ ¬ incident (w i).2 j := by
  classical
  let D (i j : α) := incident (w i).1 j ∨ incident (w i).2 j
  have hout : ∀ i ∈ s, (s.filter (D i)).card ≤ 2 :=
    fun i _ => contacts_le_two hm (w i).1 (w i).2
  obtain ⟨t, ht, hsize, hind⟩ := one_fifth hout
  exact ⟨t, ht, hsize, fun i hi j hj hne => not_or.mp (hind i hi j hj hne)⟩

/-- Bipartite matching edges indexed by `s` have distinct rows and columns.
For any assigned witness entries the selected witnesses avoid every other
selected row and column. -/
theorem entry_witnesses {I J : Type*} {row : α → I} {col : α → J}
    (hr : Set.InjOn row (s : Set α)) (hc : Set.InjOn col (s : Set α))
    (w : α → I × J) :
    ∃ t ⊆ s, s.card ≤ 5 * t.card ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → (w i).1 ≠ row j ∧ (w i).2 ≠ col j := by
  let hits : I ⊕ J → α → Prop
    | .inl x, a => x = row a
    | .inr y, a => y = col a
  have hm : IsMatching s hits := by
    intro z i hi j hj hiz hjz
    cases z with
    | inl x => exact hr hi hj (Eq.trans (Eq.symm hiz) hjz)
    | inr y => exact hc hi hj (Eq.trans (Eq.symm hiz) hjz)
  exact witness_selection hm (fun i => (.inl (w i).1, .inr (w i).2))

end Witnesses

end Fast.Matching
