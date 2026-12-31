import Fast.Coding
import Fast.Matching
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Counting assignments whose matching edges all repeat

The bipartite graph has vertex types `X` and `Y`, edge occurrences `E`,
and endpoint maps `u` and `v`. An assignment gives both types the same
palette of size eight times the number of occurrences. A matched edge
is required to be simple in the original graph and to have another
occurrence with the same pair of labels.

The low-degree submatching is fixed first. For each assignment a further
subset of the matching is selected, using its own witnesses. For a fixed
subset we group assignments by their labels off the selected endpoints
and use `Coding.fixed_outside_count` on every fiber. Summing the resulting
bounds over subsets permits the witnesses to depend on the assignment.
All bounds are over the natural numbers and involve no divisions except
for rounding the number of pairs in the exponent. The stronger ceiling
version is useful for comparison with real-valued powers.
-/

open Finset
open scoped Classical

namespace Fast.Palette

variable {E X Y A : Type*} {u : E → X} {v : E → Y} {t r : Finset E}

/-- The edge `i` has a distinct occurrence with the same pair of labels. -/
def Repeats (u : E → X) (v : E → Y) (L : (X → A) × (Y → A)) (i : E) : Prop :=
  ∃ e, e ≠ i ∧ L.1 (u e) = L.1 (u i) ∧ L.2 (v e) = L.2 (v i)

/-- No edge of `t` has a parallel occurrence, even outside `t`. -/
def SimpleOn (u : E → X) (v : E → Y) (t : Finset E) : Prop :=
  ∀ i ∈ t, ∀ e, u e = u i → v e = v i → e = i

/-- Each selected witness meets no other selected pair of vertices.
The witness may share one of its own edge's endpoints. -/
def Avoids (u : E → X) (v : E → Y) (r : Finset E)
    (L : (X → A) × (Y → A)) : Prop :=
  ∀ i ∈ r, ∃ e, (u e ≠ u i ∨ v e ≠ v i) ∧
    (∀ j ∈ r, i ≠ j → u e ≠ u j ∧ v e ≠ v j) ∧
    L.1 (u e) = L.1 (u i) ∧ L.2 (v e) = L.2 (v i)

/-- Given witnesses on a simple matching, retain at least a fifth
with no conflict between witnesses and other retained endpoints. -/
theorem extract (hu : Set.InjOn u (t : Set E)) (hv : Set.InjOn v (t : Set E))
    (hs : SimpleOn u v t) {L : (X → A) × (Y → A)}
    (hw : ∀ i ∈ t, Repeats u v L i) :
    ∃ r ⊆ t, t.card ≤ 5 * r.card ∧ Avoids u v r L := by
  have hw' : ∀ i : E, ∃ e, i ∈ t →
      e ≠ i ∧ L.1 (u e) = L.1 (u i) ∧ L.2 (v e) = L.2 (v i) := by
    intro i
    by_cases hi : i ∈ t
    · obtain ⟨e, he⟩ := hw i hi
      exact ⟨e, fun _ => he⟩
    · exact ⟨i, fun h => (hi h).elim⟩
  let w := fun i => Classical.choose (hw' i)
  have hwit := fun i => Classical.choose_spec (hw' i)
  obtain ⟨r, hrt, hsize, hconf⟩ :=
    Matching.entry_witnesses hu hv (fun i => (u (w i), v (w i)))
  refine ⟨r, hrt, hsize, ?_⟩
  intro i hi
  obtain ⟨hne, hr, hc⟩ := hwit i (hrt hi)
  refine ⟨w i, ?_, hconf i hi, hr, hc⟩
  by_cases hrow : u (w i) = u i
  · exact Or.inr (fun hcol => hne (hs i (hrt hi) _ hrow hcol))
  · exact Or.inl hrow

section Fibers

variable [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]

/-- Count over the outside-label fibers, for a fixed set of selected
edges and an arbitrary finite common palette. -/
theorem outside_count (hu : Set.InjOn u (r : Set E)) (hv : Set.InjOn v (r : Set E))
    (F : Finset ((X → A) × (Y → A))) (hw : ∀ L ∈ F, Avoids u v r L) :
    F.card ≤ (∏ i : r, Coding.budget univ u v (u i) (v i) (Fintype.card A) (Fintype.card A)) *
      Fintype.card A ^ ((Fintype.card X - r.card) + (Fintype.card Y - r.card)) := by
  let U := (r.image u)ᶜ
  let V := (r.image v)ᶜ
  let out := fun L : (X → A) × (Y → A) =>
    ((fun x : U => L.1 x.val), (fun y : V => L.2 y.val))
  let P := ∏ i : r, Coding.budget univ u v (u i) (v i) (Fintype.card A) (Fintype.card A)
  have hf : ∀ b ∈ F.image out, (F.filter (fun L => out L = b)).card ≤ P := by
    intro b hb
    obtain ⟨K, _, rfl⟩ := mem_image.mp hb
    apply Coding.fixed_outside_count (S := univ) (u := u) (v := v) (I := ↥r)
      (row := fun i => u i) (col := fun i => v i) (a := K.1) (b := K.2)
    intro L hL
    obtain ⟨hLF, heq⟩ := mem_filter.mp hL
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hxu : x ∈ U := mem_compl.mpr (by
        intro h
        obtain ⟨i, hi, he⟩ := mem_image.mp h
        exact hx ⟨i, hi⟩ he.symm)
      exact congrFun (congrArg Prod.fst heq) ⟨x, hxu⟩
    · intro y hy
      have hyv : y ∈ V := mem_compl.mpr (by
        intro h
        obtain ⟨i, hi, he⟩ := mem_image.mp h
        exact hy ⟨i, hi⟩ he.symm)
      exact congrFun (congrArg Prod.snd heq) ⟨y, hyv⟩
    · intro i
      obtain ⟨e, hne, hsep, hrow, hcol⟩ := hw L hLF i.val i.property
      exact ⟨e, mem_univ _, hne, fun j hij =>
        hsep j.val j.property (fun heq => hij (Subtype.ext heq)), hrow, hcol⟩
  apply le_trans (card_le_mul_card_image (f := out) F P hf)
  refine Nat.mul_le_mul_left P ((card_le_univ (F.image out)).trans ?_)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_coe, pow_add]
  simp only [U, V, card_compl, card_image_of_injOn hu, card_image_of_injOn hv, le_refl]

end Fibers

/-- Multiplication by the original matching size consumes just a constant
factor of two beyond the unrestricted number of label pairs. -/
theorem local_charge {q s dx dy : ℕ} (hq : q ≤ s) (hx : q * dx ≤ 4 * s)
    (hy : q * dy ≤ 4 * s) :
    (s + 8 * s * dx + 8 * s * dy) * q ≤ 2 * (8 * s)^2 := by
  calc
    _ = s * q + 8 * s * (q * dx) + 8 * s * (q * dy) := by ring
    _ ≤ s * s + 8 * s * (4 * s) + 8 * s * (4 * s) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hq)
        (Nat.mul_le_mul_left _ hx)) (Nat.mul_le_mul_left _ hy)
    _ = 65 * s^2 := by ring
    _ ≤ 128 * s^2 := Nat.mul_le_mul_right _ (by decide)
    _ = 2 * (8 * s)^2 := by ring

/-- Combine the charges of all selected edges with the count off their
endpoints. No logarithms, fractional powers or rounding of label counts
are used. -/
theorem combine {I : Type*} [Fintype I] {d : I → ℕ} {x y a q N : ℕ}
    (hx : Fintype.card I ≤ x) (hy : Fintype.card I ≤ y)
    (hout : N ≤ (∏ i, d i) * a ^ ((x - Fintype.card I) + (y - Fintype.card I)))
    (hd : ∀ i, d i * q ≤ 2 * a^2) :
    N * q ^ Fintype.card I ≤ 2 ^ Fintype.card I * a ^ (x + y) := by
  let j := Fintype.card I
  let z := (x - j) + (y - j)
  have hprod : (∏ i, d i) * q ^ j ≤ (2 * a^2)^j := by
    have hp : ∏ i, d i * q ≤ ∏ _i : I, 2 * a^2 :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hd i)
    rw [prod_mul_distrib, prod_const, prod_const, card_univ] at hp
    exact hp
  have hbalance : 2 * j + z = x + y := by unfold z j; omega
  calc
    _ ≤ ((∏ i, d i) * a ^ z) * q ^ j := Nat.mul_le_mul_right _ hout
    _ = ((∏ i, d i) * q ^ j) * a ^ z := Nat.mul_right_comm _ _ _
    _ ≤ (2 * a^2)^j * a ^ z := Nat.mul_le_mul_right _ hprod
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_assoc, ← pow_add, hbalance]

section Selected

variable [Fintype E] [DecidableEq X] [DecidableEq Y]

/-- Degree restriction relative to the original matching size `Q`. -/
def Light (u : E → X) (v : E → Y) (Q : ℕ) (r : Finset E) : Prop :=
  ∀ i ∈ r, Q * (univ.filter fun e => u e = u i).card ≤ 4 * Fintype.card E ∧
    Q * (univ.filter fun e => v e = v i).card ≤ 4 * Fintype.card E

variable [DecidableEq E] [Fintype X] [Fintype Y]

/-- A fixed retained set contributes at most two per selected pair,
after multiplying by `Q` per pair. -/
theorem selected_bound (hu : Set.InjOn u (r : Set E)) (hv : Set.InjOn v (r : Set E))
    {Q : ℕ} (hQ : Q ≤ Fintype.card E) (hrQ : r.card ≤ Q)
    (hd : Light u v Q r)
    (F : Finset ((X → Fin (8 * Fintype.card E)) × (Y → Fin (8 * Fintype.card E))))
    (hw : ∀ L ∈ F, Avoids u v r L) :
    F.card * (max 1 Q) ^ r.card ≤
      2 ^ r.card * (8 * Fintype.card E) ^ (Fintype.card X + Fintype.card Y) := by
  let s := Fintype.card E
  let d := fun i : r => Coding.budget univ u v (u i) (v i) (8 * s) (8 * s)
  have hx : r.card ≤ Fintype.card X :=
    (card_image_of_injOn hu).symm.le.trans (card_le_univ _)
  have hy : r.card ≤ Fintype.card Y :=
    (card_image_of_injOn hv).symm.le.trans (card_le_univ _)
  have ho := outside_count hu hv F hw
  rw [Fintype.card_fin] at ho
  have hcharge (i : r) : d i * max 1 Q ≤ 2 * (8 * s)^2 := by
    have hpos : 1 ≤ Q := (card_pos.mpr ⟨i.val, i.property⟩).trans_le hrQ
    obtain ⟨hx', hy'⟩ := hd i.val i.property
    unfold d Coding.budget
    rw [max_eq_right hpos, card_univ]
    exact local_charge hQ hx' hy'
  have hc := combine (d := d) (x := Fintype.card X) (y := Fintype.card Y)
    (a := 8 * s) (N := F.card) (by rwa [Fintype.card_coe])
    (by rwa [Fintype.card_coe]) (by rw [Fintype.card_coe]; exact ho) hcharge
  rwa [Fintype.card_coe] at hc

end Selected

/-- The selected set can depend on the labeling. A finite cover is
enough, even if one assignment belongs to several parts. -/
theorem cover_count {J Z : Type*} (F : Finset Z) (T : Finset J)
    (P : J → Z → Prop) [∀ j, DecidablePred (P j)] (hcover : ∀ z ∈ F, ∃ j ∈ T, P j z) :
    F.card ≤ ∑ j ∈ T, (F.filter (P j)).card := by
  calc
    _ = ∑ _z ∈ F, 1 := card_eq_sum_ones F
    _ ≤ ∑ z ∈ F, (T.filter fun j => P j z).card := by
      apply sum_le_sum
      intro z hz
      obtain ⟨j, hj, hp⟩ := hcover z hz
      exact card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, hp⟩⟩
    _ = _ := by
      simp_rw [card_eq_sum_ones, sum_filter]
      exact sum_comm

/-- The sum over all retained subsets with a cost of two per retained
edge is exactly three to the size of the original matching. -/
theorem subset_weight (t : Finset E) : ∑ r ∈ t.powerset, 2 ^ r.card = 3 ^ t.card := by
  simpa using (prod_add (fun _ : E => (2 : ℕ)) (fun _ => 1) t).symm

section Global

variable [Fintype E] [DecidableEq X] [DecidableEq Y]

/-- The low-degree selection is independent of labels. The next
selection depends on the witnesses of this particular assignment. -/
theorem retained (hu : Set.InjOn u (t : Set E)) (hv : Set.InjOn v (t : Set E))
    (hs : SimpleOn u v t) {L : (X → A) × (Y → A)}
    (hw : ∀ i ∈ t, Repeats u v L i) :
    ∃ r ∈ t.powerset, (t.card + 9) / 10 ≤ r.card ∧ Light u v t.card r ∧ Avoids u v r L := by
  obtain ⟨m, hmt, hm, hd⟩ := Coding.prune univ u v hu hv
  obtain ⟨r, hrm, hr, hsep⟩ := extract (hu.mono (coe_subset.mpr hmt))
    (hv.mono (coe_subset.mpr hmt)) (fun i hi => hs i (hmt hi))
    (L := L) (fun i hi => hw i (hmt hi))
  refine ⟨r, mem_powerset.mpr (hrm.trans hmt), by omega, ?_, hsep⟩
  intro i hi
  simpa only [card_univ] using hd i (hrm hi)

variable [DecidableEq E] [Fintype X] [Fintype Y]

/-- Global count with the sharper prefactor `3^Q`, where `Q` is the
original matching size. No upper bound on the number of symbols is needed. -/
theorem count_by_matching (hu : Set.InjOn u (t : Set E)) (hv : Set.InjOn v (t : Set E))
    (hs : SimpleOn u v t)
    (F : Finset ((X → Fin (8 * Fintype.card E)) × (Y → Fin (8 * Fintype.card E))))
    (hw : ∀ L ∈ F, ∀ i ∈ t, Repeats u v L i) :
    F.card * (max 1 t.card) ^ ((t.card + 9) / 10) ≤
      3 ^ t.card * (8 * Fintype.card E) ^ (Fintype.card X + Fintype.card Y) := by
  let P := fun (r : Finset E)
    (L : (X → Fin (8 * Fintype.card E)) × (Y → Fin (8 * Fintype.card E))) =>
    (t.card + 9) / 10 ≤ r.card ∧ Light u v t.card r ∧ Avoids u v r L
  have hc := cover_count F t.powerset P (fun L hL => retained hu hv hs (hw L hL))
  let M := (8 * Fintype.card E) ^ (Fintype.card X + Fintype.card Y)
  let q := max 1 t.card
  have hfixed (r : Finset E) (hr : r ∈ t.powerset) :
      (F.filter (P r)).card * q ^ ((t.card + 9) / 10) ≤ 2^r.card * M := by
    rcases (F.filter (P r)).eq_empty_or_nonempty with hempty | ⟨L, hL⟩
    · simp [hempty]
    have hrt := mem_powerset.mp hr
    obtain ⟨hsize, hd, _⟩ := (mem_filter.mp hL).2
    have hq : 0 < q := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hsize))
    exact selected_bound (hu.mono (coe_subset.mpr hrt)) (hv.mono (coe_subset.mpr hrt))
      (card_le_univ t) (card_le_card hrt) hd (F.filter (P r))
      (fun _ h => (mem_filter.mp h).2.2.2)
  calc
    _ ≤ (∑ r ∈ t.powerset, (F.filter (P r)).card) * q ^ ((t.card + 9) / 10) :=
      Nat.mul_le_mul_right _ hc
    _ ≤ ∑ r ∈ t.powerset, 2 ^ r.card * M := by
      rw [sum_mul]
      exact sum_le_sum hfixed
    _ = _ := by rw [← sum_mul, subset_weight]

/-- Assignment count with absolute constant `3`. Here `t` is a
matching of simple occurrences and `F` can be any family for which
each matching edge repeats after assignment. -/
theorem count_ceil (hu : Set.InjOn u (t : Set E)) (hv : Set.InjOn v (t : Set E))
    (hs : SimpleOn u v t)
    (F : Finset ((X → Fin (8 * Fintype.card E)) × (Y → Fin (8 * Fintype.card E))))
    (hw : ∀ L ∈ F, ∀ i ∈ t, Repeats u v L i) :
    F.card * (max 1 t.card) ^ ((t.card + 9) / 10) ≤
      3 ^ Fintype.card E * (8 * Fintype.card E) ^ (Fintype.card X + Fintype.card Y) :=
  (count_by_matching hu hv hs F hw).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (card_le_univ t)))

/-- In particular, the same bound holds with the floor in the exponent. -/
theorem count (hu : Set.InjOn u (t : Set E)) (hv : Set.InjOn v (t : Set E))
    (hs : SimpleOn u v t)
    (F : Finset ((X → Fin (8 * Fintype.card E)) × (Y → Fin (8 * Fintype.card E))))
    (hw : ∀ L ∈ F, ∀ i ∈ t, Repeats u v L i) :
    F.card * (max 1 t.card) ^ (t.card / 10) ≤
      3 ^ Fintype.card E * (8 * Fintype.card E) ^ (Fintype.card X + Fintype.card Y) :=
  (Nat.mul_le_mul_left F.card (Nat.pow_le_pow_right
    (show 0 < max 1 t.card from Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    (show t.card / 10 ≤ (t.card + 9) / 10 by omega))).trans (count_ceil hu hv hs F hw)

end Global

end Fast.Palette
