import Fast.ComputePivot

/-!
# Exact scan and row identities for Jacobi search

The biggest row and the biggest entry in it are selected by ordered
scans. A comparison keeps the earlier label on ties. The energy in
every other row is invariant under the successful rotation.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Finset
noncomputable section
namespace Fast.Numerics.Pivot

variable {n : ℕ} {B : Sq n} {A : Finset (Fin n)} {U V : ONB n}

def scan (f : Fin n → ℝ) : Fin n → List (Fin n) → Fin n
  | i, [] => i
  | i, j::t =>
    let k := scan f j t
    if f i < f k then k else i

theorem scan_spec (f : Fin n → ℝ) (i : Fin n) (l : List (Fin n))
    (hs : List.Pairwise (· ≤ ·) (i :: l)) :
    scan f i l ∈ i :: l ∧
      (∀ k ∈ i :: l, f k ≤ f (scan f i l)) ∧
      ∀ k ∈ i :: l, f (scan f i l) ≤ f k → scan f i l ≤ k := by
  induction l generalizing i with
  | nil => simp [scan]
  | cons j t ih =>
    obtain ⟨hi,hs'⟩ := List.pairwise_cons.mp hs
    obtain ⟨hk,hm,hl⟩ := ih j hs'
    rw [scan]
    split
    next he =>
      refine ⟨List.mem_cons_of_mem _ hk,?_,?_⟩
      · intro k h
        rcases List.mem_cons.mp h with rfl | h
        · exact he.le
        · exact hm k h
      · intro k h h'
        rcases List.mem_cons.mp h with rfl | h
        · exact (he.not_ge h').elim
        · exact hl k h h'
    next he =>
      refine ⟨List.mem_cons_self,?_,?_⟩
      · intro k h
        rcases List.mem_cons.mp h with rfl | h
        · exact le_rfl
        · exact (hm k h).trans (le_of_not_gt he)
      · intro k h _
        rcases List.mem_cons.mp h with rfl | h
        · exact le_rfl
        · exact hi k h

theorem best_eq_scan (A : Finset (Fin n)) (f : Fin n → ℝ) (ha : A.Nonempty)
    (i : Fin n) (t : List (Fin n)) (he : A.sort (· ≤ ·) = i :: t) :
    best A f ha = scan f i t := by
  have hs : List.Pairwise (· ≤ ·) (i :: t) := he ▸ A.sort_sorted (· ≤ ·)
  have hmem (k : Fin n) : k ∈ i :: t ↔ k ∈ A := by rw [← he,mem_sort]
  obtain ⟨hk,hm,hl⟩ := scan_spec f i t hs
  obtain ⟨hb,hb'⟩ := best_spec A f ha
  exact le_antisymm
    (best_le A f ha ((hmem _).mp hk) (fun k h => hm k ((hmem k).mpr h)))
    (hl _ ((hmem _).mpr hb) (hb' _ ((hmem _).mp hk)))

theorem energy_iff_max (hs : B† = B) (hp : Padded B A U) (ha : A.Nonempty) :
    0 < offEnergy B U ↔ 0 < rowCost B U A (best A (rowCost B U A) ha) := by
  have hn (k : Fin n) (_ : k ∈ A) : 0 ≤ rowCost B U A k :=
    sum_nonneg fun l _ => cost_nonneg B U k l
  rw [padded_sum hs hp,sum_pos_iff_of_nonneg hn]
  obtain ⟨hk,hm⟩ := best_spec A (rowCost B U A) ha
  exact ⟨fun ⟨i,hi,h⟩ => h.trans_le (hm i hi),fun h => ⟨_,hk,h⟩⟩

theorem row_energy (hb : B† = B) (hp : Padded B A U) (k : Fin n) :
    rowCost B U A k + entry B U k k = ‖B (U k)‖^2 := by
  have he : rowCost B U A k = ∑ j, cost B U k j := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ hj
    unfold cost entry
    rw [hp j hj, orthonormal_iff_ite.mp U.orthonormal]
    split <;> simp [*]
  rw [he, ← U.sum_sq_norm_inner_right]
  have h (j : Fin n) :
      cost B U k j = ‖⟪U j,B (U k)⟫‖^2 - if j = k then entry B U k k else 0 := by
    by_cases h : j = k
    · subst j; simp [cost,entry]
    · rw [cost, if_neg (Ne.symm h), Pivot.symm hb, if_neg h, sub_zero]
      rfl
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), sub_add_cancel]

theorem row_unchanged (hb : B† = B) (hp : Padded B A U) (hv : Padded B A V)
    {k : Fin n} (hk : U k = V k) :
    rowCost B U A k = rowCost B V A k := by
  have h := row_energy hb hp k
  rw [entry, hk, ← row_energy hb hv k, ← entry] at h
  exact add_right_cancel h

end Fast.Numerics.Pivot

