import Fast.Lower.PlaneRotate

/-!
Adapted from the local proof project `optimal-sampling-for-matrix-completion-four`,
module `MatrixCompletion.FrameDiagonal`. This copy uses the present project's
definitions of masks, compact singular decompositions and incoherence.
-/

/-! # A real frame with prescribed diagonal

A pair of fractional row energies can be replaced by a pair of the same
sum with one integral member. A plane rotation reverses this replacement.
-/

namespace MatrixCompletion.Minimax
noncomputable section
open Finset Classical

variable {n r : ℕ}

private theorem frame_integral (d : Fin n → ℝ)
    (hd : ∀ i, d i = 0 ∨ d i = 1) (hs : ∑ i, d i = (r : ℝ)) :
    ∃ U : Mat n r, U.transpose * U = 1 ∧ ∀ i, energy U i = d i := by
  classical
  let s := univ.filter (fun i => d i = 1)
  have size : (s.card : ℝ) = r := by
    rw [← hs]
    unfold s
    rw [← sum_boole]
    apply sum_congr rfl
    intro i _
    rcases hd i with h|h <;> simp [h]
  let e : s ≃ Fin r := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]; exact_mod_cast size)
  let idx (j : Fin r) := (e.symm j).val
  have inj : Function.Injective idx := Subtype.val_injective.comp e.symm.injective
  let U : Mat n r := fun i j => if i = idx j then 1 else 0
  refine ⟨U, ?_, ?_⟩
  · ext j k
    simp [Matrix.mul_apply, U, Matrix.one_apply, inj.eq_iff, eq_comm]
  · intro i
    rcases hd i with h|h
    · have miss (j) : i ≠ idx j := by
        have := (mem_filter.mp (e.symm j).property).2
        change d (idx j) = 1 at this
        intro hi
        rw [hi] at h
        linarith
      simp [energy, U, miss, h]
    · have hi : i ∈ s := mem_filter.mpr ⟨mem_univ _,h⟩
      let k := e ⟨i,hi⟩
      have hit : idx k = i := by simp [k,idx]
      have iff (j) : i = idx j ↔ k = j := by rw [← hit, inj.eq_iff]
      simp [energy, U, iff, ite_pow, h]

private def fractional (d : Fin n → ℝ) : Finset (Fin n) :=
  univ.filter (fun i => d i ≠ 0 ∧ d i ≠ 1)

private theorem second_fractional (d : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) (hs : ∑ i, d i = (r : ℝ))
    {i} (hi : i ∈ fractional d) : ∃ j ∈ fractional d, i ≠ j := by
  by_contra! lone
  have val (k) : d k = (if d k = 1 then 1 else 0) + (if i = k then d i else 0) := by
    by_cases h : i = k
    · subst k
      simp [(mem_filter.mp hi).2.2]
    · by_cases hk : d k = 1
      · simp [hk,h]
      · have hz : d k = 0 := by
          by_contra bad
          exact h (lone k (mem_filter.mpr ⟨mem_univ _,bad,hk⟩))
        simp [hz,h]
  let m := (univ.filter (fun k => d k = 1)).card
  have eq : (m : ℝ) + d i = r := by
    rw [← hs]
    conv_rhs => arg 2; ext k; rw [val k]
    rw [sum_add_distrib, sum_boole, sum_ite_eq, if_pos (mem_univ _)]
  have li := lt_of_le_of_ne (hd i).1 (Ne.symm (mem_filter.mp hi).2.1)
  have ui := lt_of_le_of_ne (hd i).2 (mem_filter.mp hi).2.2
  have lt : m < r := by exact_mod_cast (show (m:ℝ) < r by linarith)
  have gt : r < m+1 := by exact_mod_cast (show (r:ℝ) < (m:ℝ)+1 by linarith)
  omega


/-- Prescribed row energies for a real matrix with orthonormal columns.
This includes zero columns, full rank, and nonintegral row energies. -/
theorem frame_diagonal (d : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) (hs : ∑ i, d i = (r : ℝ)) :
    ∃ U : Mat n r, U.transpose * U = 1 ∧ ∀ i, energy U i = d i := by
  by_cases integral : ∀ i, d i = 0 ∨ d i = 1
  · exact frame_integral d integral hs
  push_neg at integral
  obtain ⟨i,hi⟩ := integral
  have fi : i ∈ fractional d := mem_filter.mpr ⟨mem_univ _,hi⟩
  obtain ⟨j,fj,ne⟩ := second_fractional d hd hs fi
  obtain ⟨a,b,ha,hb,total,lo,hi,edge⟩ :
      ∃ a b : ℝ, (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ b ∧ b ≤ 1) ∧
        a + b = d i + d j ∧ a ≤ d i ∧ d i ≤ b ∧ (a = 0 ∨ b = 1) := by
    have := hd i
    have := hd j
    by_cases h : d i + d j ≤ 1
    · exact ⟨0,d i + d j, by constructor <;> linarith, by constructor <;> linarith,
        zero_add _, (hd i).1, by linarith, Or.inl rfl⟩
    · exact ⟨d i + d j - 1,1, by constructor <;> linarith, by constructor <;> linarith,
        by linarith, by linarith, (hd i).2, Or.inr rfl⟩
  let f (k : Fin n) := if k = i then a else if k = j then b else d k
  have left : f i = a := by simp [f]
  have right : f j = b := by simp [f,ne.symm]
  have other (k) (ki : k ≠ i) (kj : k ≠ j) : f k = d k := by simp [f,ki,kj]
  have hf (k) : 0 ≤ f k ∧ f k ≤ 1 := by
    unfold f
    split_ifs <;> first | exact ha | exact hb | exact hd k
  have sum : ∑ k, f k = (r : ℝ) := by
    have val (k) : f k = d k + (if k = i then a - d i else 0) +
        (if k = j then b - d j else 0) := by
      unfold f
      split_ifs <;> subst_vars <;> first | contradiction | ring
    simp_rw [val]
    rw [sum_add_distrib, sum_add_distrib, hs]
    simp only [sum_ite_eq',mem_univ,if_true]
    linarith
  have smaller : (fractional f).card < (fractional d).card := by
    apply card_lt_card
    have sub : fractional f ⊆ fractional d := by
      intro k hk
      by_cases ki : k = i
      · exact ki.symm ▸ fi
      by_cases kj : k = j
      · exact kj.symm ▸ fj
      simpa [fractional,other k ki kj] using hk
    apply (ssubset_iff_of_subset sub).mpr
    rcases edge with h|h
    · exact ⟨i,fi,by simp [fractional,left,h]⟩
    · exact ⟨j,fj,by simp [fractional,right,h]⟩
  obtain ⟨U,gram,hU⟩ := frame_diagonal f hf sum
  obtain ⟨V,hV,vi,vj,rest,_⟩ := rotate_energy U i j ne (d i)
    (by rwa [hU,left]) (by rwa [hU,right])
  refine ⟨V,hV.trans gram,?_⟩
  intro k
  by_cases ki : k = i
  · exact ki.symm ▸ vi
  by_cases kj : k = j
  · subst k
    rw [vj,hU,hU,left,right,total]; ring
  have row : V k = U k := funext (rest k ki kj)
  rw [energy,row,← energy, hU,other k ki kj]
termination_by (fractional d).card

end
end MatrixCompletion.Minimax
