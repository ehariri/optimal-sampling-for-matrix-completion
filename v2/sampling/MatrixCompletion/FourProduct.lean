import MatrixCompletion.FourDuplicate

/-! # Balanced mass of an independent entry law

The two pairs contribute the second elementary symmetric functions
of the respective columns. Their product is at most 9/1024 times
the fourth power of the sum of inclusion probabilities.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Finset Leverage Four

private def rowPairs : Finset (Finset (Fin 4)) := univ.powersetCard 2

private def onPairs (r : Finset (Fin 4) × Finset (Fin 4)) : Sample 4 2 :=
  r.1.image (fun i => (i,0)) ∪ r.2.image (fun i => (i,1))

private theorem pair_cover {Ω : Sample 4 2} (b : Balanced Ω) :
    ∃ r ∈ rowPairs ×ˢ rowPairs, onPairs r ⊆ Ω := by
  let s (j : Fin 2) := univ.filter (fun i => (i,j) ∈ Ω)
  have mem (j) : s j ∈ rowPairs := mem_powersetCard.mpr ⟨subset_univ _,b j⟩
  refine ⟨(s 0,s 1),mem_product.mpr ⟨mem _,mem _⟩,?_⟩
  intro e he
  rcases mem_union.mp he with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2

private def eTwo (f : Fin 4 → ℝ) := ∑ s ∈ rowPairs, ∏ i ∈ s, f i

private theorem pair_product (p : Entry 4 2 → ℝ) :
    (∑ r ∈ rowPairs ×ˢ rowPairs, ∏ e ∈ onPairs r, p e) =
      eTwo (fun i => p (i,0)) * eTwo (fun i => p (i,1)) := by
  unfold eTwo
  rw [sum_product,sum_mul_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  have disj : Disjoint (s.image (fun i => (i,(0:Fin 2))))
      (t.image (fun i => (i,(1:Fin 2)))) := by
    rw [disjoint_left]
    intro e h k
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,eq⟩ := mem_image.mp k
    exact one_ne_zero (congrArg Prod.snd eq : (1:Fin 2) = 0)
  have inj (j : Fin 2) : Function.Injective (fun i : Fin 4 => (i,j)) :=
    fun _ _ h => congrArg Prod.fst h
  unfold onPairs
  rw [prod_union disj,prod_image (inj 0).injOn,prod_image (inj 1).injOn]

private theorem eTwo_bound (f : Fin 4 → ℝ) : eTwo f ≤ 3/8 * (∑ i, f i)^2 := by
  have eq : rowPairs = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} := by decide
  unfold eTwo
  rw [eq,Fin.sum_univ_four]
  simp (disch := decide) only [sum_insert,sum_singleton,prod_pair]
  linarith only [sq_nonneg (f 0-f 1),sq_nonneg (f 0-f 2),sq_nonneg (f 0-f 3),
    sq_nonneg (f 1-f 2),sq_nonneg (f 1-f 3),sq_nonneg (f 2-f 3)]

/-- A fourth-order bound for the mass of all 36 balanced masks. -/
theorem four_balanced_product (p : Entry 4 2 → ℝ) (hp : ∀ e, 0 ≤ p e) (hu : ∀ e, p e ≤ 1) :
    fourBalancedMass (bern p) ≤ 9 / 1024 * (∑ e, p e)^4 := by
  have nn := (bern_law p hp hu).1
  let m (j : Fin 2) := ∑ i, p (i,j)
  have mp (j) : 0 ≤ m j := sum_nonneg fun _ _ => hp _
  have totaleq : (∑ e, p e) = m 0 + m 1 := by
    rw [Fintype.sum_prod_type_right,Fin.sum_univ_two]
  calc
    fourBalancedMass (bern p) ≤
        ∑ Ω, ∑ r ∈ rowPairs ×ˢ rowPairs, if onPairs r ⊆ Ω then bern p Ω else 0 := by
      refine sum_le_sum fun Ω _ => ?_
      by_cases b : Balanced Ω
      · obtain ⟨r,hr,sub⟩ := pair_cover b
        rw [if_pos b]
        refine le_trans ?_ (single_le_sum (fun _ _ => ite_nonneg (nn Ω) le_rfl) hr)
        exact (if_pos sub).symm.le
      rw [if_neg b]
      exact sum_nonneg fun _ _ => ite_nonneg (nn Ω) le_rfl
    _ = ∑ r ∈ rowPairs ×ˢ rowPairs, ∏ e ∈ onPairs r, p e := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [← bern_contains,chance]
      exact sum_congr rfl fun Ω _ => by by_cases h : onPairs r ⊆ Ω <;> simp [h]
    _ ≤ (3/8 * (m 0)^2) * (3/8 * (m 1)^2) := by
      rw [pair_product]
      refine mul_le_mul (eTwo_bound _) (eTwo_bound _) ?_ (by positivity)
      exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => hp _
    _ = (3/8)^2 * (m 0*m 1)^2 := by ring
    _ ≤ (3/8)^2 * ((m 0+m 1)^2/4)^2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (mp _) (mp _))
        (by linarith only [sq_nonneg (m 0-m 1)]) _) (sq_nonneg _)
    _ = _ := by rw [totaleq]; ring

end
end MatrixCompletion.Nonadaptive
