import MatrixCompletion.NASuccBase
import MatrixCompletion.NAHiddenUpper

/-! # Equal weights for successive sampling

The next position has the same weight on every remaining entry.
Consequently the resulting unordered mask is uniform on k-subsets.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage SuccessiveDraw

variable {n m : ℕ}

private theorem uniform_active (hn : 0 < n) (hm : 0 < m) :
    active (uniformLaw hn hm) = univ := by
  ext x
  simp only [active, mem_filter, mem_univ, true_and, iff_true, uniformLaw]
  positivity

/-- Starting from S, all supersets obtained by adding k entries have the
same probability. Its value depends only on the cardinality of S. -/
private theorem uniform_fill (hn : 0 < n) (hm : 0 < m) (k : ℕ) :
    ∃ c : ℕ → ℝ, ∀ S T : Sample n m, S ⊆ T → T.card = S.card + k →
      fill (uniformLaw hn hm) k S T = c S.card := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, fun S T sub sz => ?_⟩
    rw [eq_of_subset_of_card_le sub (by omega)]
    simp [fill, point]
  | succ k ih =>
    obtain ⟨c, law⟩ := ih
    let a := 1 / (↑(n*m) : ℝ)
    refine ⟨fun s => (↑(k+1) * (a * c (s+1))) / (↑(n*m-s) * a),
      fun S T sub sz => ?_⟩
    rw [fill, uniform_active]
    have num : (∑ x ∈ univ \ S, a * fill (uniformLaw hn hm) k (insert x S) T) =
        (↑(k+1) : ℝ) * (a * c (S.card + 1)) := by
      have incl : T \ S ⊆ univ \ S := by
        intro x hx
        exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
      rw [← sum_subset incl]
      · have count : (T \ S).card = k + 1 := by
          rw [card_sdiff_of_subset sub, sz, Nat.add_sub_cancel_left]
        rw [← count, ← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨xt, fresh⟩ := mem_sdiff.mp hx
        have sz' := card_insert_of_notMem fresh
        rw [law _ _ (insert_subset xt sub) (by omega), sz']
      · intro x hx outside
        have absent : x ∉ T := fun h => outside (mem_sdiff.mpr ⟨h, (mem_sdiff.mp hx).2⟩)
        have zero : fill (uniformLaw hn hm) k (insert x S) T = 0 := by
          by_contra ne
          exact absent ((fill_support _ _ _ _ ne).1 (mem_insert_self _ _))
        rw [zero, mul_zero]
    change (∑ x ∈ univ \ S, a * fill (uniformLaw hn hm) k (insert x S) T) /
      (∑ _x ∈ univ \ S, a) = _
    rw [num, sum_const, nsmul_eq_mul, card_sdiff_of_subset (subset_univ S), card_univ]
    simp only [Entry, Fintype.card_prod, Fintype.card_fin]

/-- Uniform weights in the successive model realize the uniform law without
replacement, including the empty and full masks. -/
theorem corollary3_uniform {n m k : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : k ≤ n*m)
    (T : Sample n m) :
    successiveWeight (uniformLaw hn hm) k T =
      if T.card = k then 1 / ((n*m).choose k : ℝ) else 0 := by
  have fit : k ≤ (active (uniformLaw hn hm)).card := by
    simpa [uniform_active, Entry] using hk
  have law := successive_exists (uniformLaw hn hm) k fit
  obtain ⟨c, val⟩ := uniform_fill hn hm k
  have on (S : Sample n m) (hs : S.card = k) :
      successiveWeight (uniformLaw hn hm) k S = c 0 := by
    exact val ∅ S (empty_subset _) (by simpa using hs)
  have off (S : Sample n m) (hs : S.card ≠ k) :
      successiveWeight (uniformLaw hn hm) k S = 0 := by
    by_contra h
    exact hs (law.fixed S h)
  have total : ((n*m).choose k : ℝ) * c 0 = 1 := by
    let V := powersetCard k (univ : Sample n m)
    have inV (S : Sample n m) : S ∈ V ↔ S.card = k := by simp [V]
    have size : V.card = (n*m).choose k := by simp [V, card_powersetCard, Entry]
    rw [← size, ← nsmul_eq_mul, ← sum_const]
    calc
      _ = ∑ S ∈ V, successiveWeight (uniformLaw hn hm) k S :=
        sum_congr rfl fun S hs => (on S ((inV S).mp hs)).symm
      _ = ∑ S, successiveWeight (uniformLaw hn hm) k S :=
        sum_subset (subset_univ _) fun S _ h => off S (mt (inV S).mpr h)
      _ = 1 := law.isLaw.2
  split
  · next h =>
      rw [on T h, eq_div_iff (by exact_mod_cast (Nat.choose_pos hk).ne'), mul_comm]
      exact total
  · next h => exact off T h

end
end MatrixCompletion.Nonadaptive
