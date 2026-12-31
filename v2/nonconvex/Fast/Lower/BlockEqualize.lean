import Fast.Lower.PlaneRotate

/-!
Adapted from the local proof project `optimal-sampling-for-matrix-completion-four`,
module `MatrixCompletion.BlockEqualize`. This copy uses the present project's
definitions of masks, compact singular decompositions and incoherence.
-/

/-! # Equalizing row energies on disjoint blocks -/

namespace MatrixCompletion.Minimax
noncomputable section
open Finset

private theorem energy_congr {n r : ℕ} {U V : Mat n r} {i : Fin n}
    (h : ∀ l, V i l = U i l) : energy V i = energy U i :=
  sum_congr rfl fun l _ => by rw [h l]

/-- Rotate rows only inside the given block, keeping columns which vanish on
the block zero there. At each step one more row attains its target energy. -/
theorem equalize_block {n r : ℕ} (U : Mat n r) (s : Finset (Fin n)) (a : ℝ)
    (hs : ∑ i ∈ s, energy U i = s.card * a) :
    ∃ V : Mat n r, V.transpose * V = U.transpose * U ∧ (∀ i ∈ s, energy V i = a) ∧
      (∀ i ∉ s, ∀ l, V i l = U i l) ∧ (∀ l, (∀ i ∈ s, U i l = 0) → ∀ i ∈ s, V i l = 0) := by
  induction s using Finset.strongInductionOn generalizing U with
  | _ s ih =>
    by_cases done : ∀ i ∈ s, energy U i = a
    · exact ⟨U, rfl, done, fun _ _ _ => rfl, fun _ h => h⟩
    have total : ∑ i ∈ s, energy U i = ∑ _i ∈ s, a := by simpa using hs
    obtain ⟨i,hi,lo⟩ : ∃ i ∈ s, energy U i < a := by
      by_contra! h
      have eq := (sum_eq_sum_iff_of_le h).mp total.symm
      exact done (fun i hi => (eq i hi).symm)
    obtain ⟨j,hj,hi'⟩ : ∃ j ∈ s, a < energy U j := by
      by_contra! h
      exact done ((sum_eq_sum_iff_of_le h).mp total)
    have ne : i ≠ j := by rintro rfl; exact lt_asymm lo hi'
    obtain ⟨W,g,wi,wj,fix,vanish⟩ := rotate_energy U i j ne a lo.le hi'.le
    have balance : ∑ k ∈ s.erase i, energy W k = (s.erase i).card * a := by
      have diff : ∑ k ∈ s.erase i, (energy W k - energy U k) = energy W j - energy U j := by
        refine sum_eq_single_of_mem j (mem_erase.mpr ⟨ne.symm,hj⟩) ?_
        intro k hk hkj
        exact sub_eq_zero.mpr (energy_congr (fix k (mem_erase.mp hk).1 hkj))
      rw [sum_sub_distrib] at diff
      have c := s.sum_erase_add (fun _ => a) hi
      rw [sum_const,nsmul_eq_mul] at c
      linarith only [diff,wj,s.sum_erase_add (energy U) hi,c,total]
    obtain ⟨V,hg,eq,same,zero⟩ := ih (s.erase i) (erase_ssubset hi) W balance
    refine ⟨V,hg.trans g,?_,?_,?_⟩
    · intro k hk
      by_cases hki : k = i
      · subst k
        exact (energy_congr (same i (notMem_erase _ _))).trans wi
      exact eq k (mem_erase.mpr ⟨hki,hk⟩)
    · intro k hk l
      exact (same k (fun h => hk (mem_erase.mp h).2) l).trans
        (fix k (ne_of_mem_of_not_mem hi hk).symm (ne_of_mem_of_not_mem hj hk).symm l)
    · intro l h
      obtain ⟨zi,zj⟩ := vanish l (h i hi) (h j hj)
      have zw (k) (hk : k ∈ s.erase i) : W k l = 0 := by
        by_cases hkj : k = j
        · exact hkj.symm ▸ zj
        obtain ⟨hki,hks⟩ := mem_erase.mp hk
        exact (fix k hki hkj l).trans (h k hks)
      intro k hk
      by_cases hki : k = i
      · subst k
        exact (same i (notMem_erase _ _) l).trans zi
      exact zero l zw k (mem_erase.mpr ⟨hki,hk⟩)

/-- Each designated column remains supported on its own block while
we equalize all block energies. Rows outside these blocks are untouched. -/
theorem equalize_blocks {n r k : ℕ} (U : Mat n r) (B : Fin k → Finset (Fin n))
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (a : ℝ)
    (hs : ∀ b, ∑ i ∈ B b, energy U i = (B b).card * a)
    (out : ∀ i, (∀ b, i ∉ B b) → energy U i = a) (f : Fin k ↪ Fin r)
    (supp : ∀ b, ∀ i ∉ B b, U i (f b) = 0) :
    ∃ V : Mat n r, V.transpose * V = U.transpose * U ∧ (∀ i, energy V i = a) ∧
      (∀ b, ∀ i ∉ B b, V i (f b) = 0) := by
  have partial_eq (t : Finset (Fin k)) :
      ∃ V : Mat n r, V.transpose * V = U.transpose * U ∧
        (∀ b ∈ t, ∀ i ∈ B b, energy V i = a) ∧
        (∀ i, (∀ b ∈ t, i ∉ B b) → ∀ l, V i l = U i l) ∧
        (∀ b, ∀ i ∉ B b, V i (f b) = 0) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨U,rfl,by simp,fun _ _ _ => rfl,supp⟩
    | @insert b t hb ih =>
      obtain ⟨W,g,eq,same,zero⟩ := ih
      have dis (j) (hj : j ∈ t) : Disjoint (B b) (B j) :=
        disj b j (ne_of_mem_of_not_mem hj hb).symm
      have sumW : ∑ i ∈ B b, energy W i = (B b).card * a := by
        refine Eq.trans (sum_congr rfl ?_) (hs b)
        intro i hi
        exact energy_congr (same i fun j hj => disjoint_left.mp (dis j hj) hi)
      obtain ⟨V,hg,he,hfix,hz⟩ := equalize_block W (B b) a sumW
      refine ⟨V,hg.trans g,?_,?_,?_⟩
      · intro j hj i hi
        rcases mem_insert.mp hj with rfl | hj
        · exact he i hi
        exact (energy_congr (hfix i (disjoint_right.mp (dis j hj) hi))).trans (eq j hj i hi)
      · intro i hi l
        exact (hfix i (hi b (mem_insert_self _ _)) l).trans
          (same i (fun j hj => hi j (mem_insert_of_mem hj)) l)
      · intro j i hi
        by_cases hib : i ∈ B b
        · have hbj : b ≠ j := by rintro rfl; exact hi hib
          exact hz (f j) (fun x hx => zero j x (disjoint_left.mp (disj b j hbj) hx)) i hib
        exact (hfix i hib (f j)).trans (zero j i hi)
  obtain ⟨V,g,eq,same,zero⟩ := partial_eq univ
  refine ⟨V,g,?_,zero⟩
  intro i
  by_cases covered : ∃ b, i ∈ B b
  · obtain ⟨b,hb⟩ := covered
    exact eq b (mem_univ _) i hb
  push_neg at covered
  exact (energy_congr (same i fun b _ => covered b)).trans (out i covered)

end
end MatrixCompletion.Minimax

