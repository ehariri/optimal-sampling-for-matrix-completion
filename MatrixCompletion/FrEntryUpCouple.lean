import MatrixCompletion.CutHall

/-! # Finite monotone couplings from fractional Hall

One private neighbor of capacity 1 − p i turns a nonuniform demand into a
unit demand. After removing these private neighbors, total mass forces
all row and column inequalities to be tight.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical

variable {I J : Type} [Fintype I] [Fintype J]

theorem fr_coupling (N : I → Finset J) (p : I → ℝ) (w : J → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ j, 0 ≤ w j)
    (sp : ∑ i, p i = 1) (sw : ∑ j, w j = 1)
    (cut : ∀ S : Finset I, ∑ i ∈ S, p i ≤ ∑ j ∈ S.biUnion N, w j) :
    ∃ a : I → J → ℝ, (∀ i j, 0 ≤ a i j) ∧
      (∀ i, ∑ j, a i j = p i) ∧ (∀ j, ∑ i, a i j = w j) ∧
      (∀ i j, a i j ≠ 0 → j ∈ N i) := by
  let V (i : I) := insert (Sum.inl i) ((N i).image (Sum.inr : J → I ⊕ J))
  let b : I ⊕ J → ℝ := Sum.elim (fun i => 1-p i) w
  have nb : ∀ j, 0 ≤ b j := by
    rintro (i|j)
    · exact sub_nonneg.mpr ((single_le_sum (fun t _ => hp t) (mem_univ i)).trans sp.le)
    exact hw j
  have cuts (S : Finset I) : 1*(S.card:ℝ) ≤ ∑ j ∈ S.biUnion V, b j := by
    have cover : S.biUnion V =
        (S.image Sum.inl) ∪ ((S.biUnion N).image (Sum.inr : J → I ⊕ J)) := by
      ext j
      cases j <;> simp [V]
    have ds : Disjoint (S.image Sum.inl) ((S.biUnion N).image (Sum.inr : J → I ⊕ J)) := by
      simp [disjoint_left]
    rw [cover,sum_union ds,sum_image Sum.inl_injective.injOn,sum_image Sum.inr_injective.injOn]
    simp only [b,Sum.elim_inl,Sum.elim_inr,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    linarith only [cut S]
  obtain ⟨a,nn,lo,hi⟩ := cut_hall V b 1 nb zero_le_one (by
    intro S
    convert cuts S using 4)
  let g (i : I) (j : J) := if j ∈ N i then a i (.inr j) else 0
  have rows (i : I) : p i ≤ ∑ j, g i j := by
    have lower := lo i
    have mis : (Sum.inl i : I ⊕ J) ∉ (N i).image Sum.inr := by simp
    simp only [V,sum_insert mis,sum_image Sum.inr_injective.injOn] at lower
    have cap : a i (.inl i) ≤ 1-p i :=
      (single_le_sum (fun t _ => nn t (.inl i)) (mem_univ i)).trans (hi _)
    simp only [g,← sum_filter,filter_mem_eq_inter,univ_inter]
    linarith only [cap,lower]
  have cols (j : J) : ∑ i, g i j ≤ w j := by
    refine le_trans ?_ (hi (.inr j))
    refine sum_le_sum fun i _ => ?_
    unfold g
    split
    · exact le_rfl
    · exact nn _ _
  have eq : ∑ i, ∑ j, g i j = 1 := by
    refine le_antisymm ?_ (sp.ge.trans (sum_le_sum fun i _ => rows i))
    rw [sum_comm]
    exact (sum_le_sum fun j _ => cols j).trans sw.le
  refine ⟨g,fun i j => ite_nonneg (nn _ _) le_rfl,?_,?_,?_⟩
  · intro i
    exact ((sum_eq_sum_iff_of_le (s:=univ) (fun t _ => rows t)).mp
      (sp.trans eq.symm) i (mem_univ i)).symm
  · intro j
    rw [sum_comm] at eq
    exact (sum_eq_sum_iff_of_le (s:=univ) (fun t _ => cols t)).mp
      (eq.trans sw.symm) j (mem_univ j)
  · intro i j h
    exact by_contra fun e => h (if_neg e)

end
end MatrixCompletion.Nonadaptive
