import Fast.ComputePivot

/-!
# Independence of the inactive coordinates

The initial orthonormal completion only serves to type active vectors
as part of an ambient basis. The row and column choices, the signed
rotations and the whole active trajectory are independent of it.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Finset
noncomputable section
namespace Fast.Numerics.Pivot

variable {n : ℕ} {B : Sq n} {A : Finset (Fin n)} {U V : ONB n}

/-- Agreement on the active indices determines all maximizing choices,
including their tie-breaking order. -/
theorem best_congr (ha : A.Nonempty) {f g : Fin n → ℝ}
    (h : ∀ k ∈ A, f k = g k) : best A f ha = best A g ha := by
  obtain ⟨i,hi⟩ := best_spec A f ha
  obtain ⟨j,hj⟩ := best_spec A g ha
  apply le_antisymm
  · apply best_le A f ha j
    intro k hk
    rw [h k hk,h _ j]
    exact hj k hk
  · apply best_le A g ha i
    intro k hk
    rw [← h k hk,← h _ i]
    exact hi k hk

theorem update_congr (x : Spot B A U) (y : Spot B A V)
    (hx : x.i = y.i) (hy : x.j = y.j)
    (h : ∀ k ∈ A, U k = V k) : ∀ k ∈ A, x.update k = y.update k := by
  intro k hk
  simp only [Spot.update,rotate_apply,column,makePair,h _ y.left,h _ y.right,h _ hk,hx,hy]

theorem next_congr (hs : B† = B) (hp : Padded B A U) (hq : Padded B A V)
    (h : ∀ k ∈ A, U k = V k) : ∀ k ∈ A, next hs hp k = next hs hq k := by
  have hc (i : Fin n) (hi : i ∈ A) (j : Fin n) (hj : j ∈ A) :
      cost B U i j = cost B V i j := by simp only [cost,entry,h i hi,h j hj]
  have hr (i : Fin n) (hi : i ∈ A) : rowCost B U A i = rowCost B V A i :=
    sum_congr rfl (hc i hi)
  have he : offEnergy B U = offEnergy B V := by
    rw [padded_sum hs hp,padded_sum hs hq]
    exact sum_congr rfl hr
  by_cases hu : 0 < offEnergy B U
  · have hv : 0 < offEnergy B V := he ▸ hu
    let x := chooseSpot hs hp hu
    let y := chooseSpot hs hq hv
    have ha : A.Nonempty := ⟨x.i,x.left⟩
    have hi : x.i = y.i := best_congr ha hr
    have hj : x.j = y.j := by
      change best A (cost B U x.i) ha = best A (cost B V y.i) ha
      rw [← hi]
      exact best_congr ha (hc _ x.left)
    simp only [next,dif_pos hu,dif_pos hv]
    exact update_congr x y hi hj h
  · have hv : ¬ 0 < offEnergy B V := he ▸ hu
    simp only [next,dif_neg hu,dif_neg hv]
    exact h

/-- The arbitrary orthonormal completion on the inactive subspace
does not affect a single active iterate of the pivot trajectory. -/
theorem evolve_congr (hs : B† = B) (hp : Padded B A U) (hq : Padded B A V)
    (h : ∀ k ∈ A, U k = V k) (t : ℕ) :
    ∀ k ∈ A, (evolve hs hp t).val k = (evolve hs hq t).val k := by
  induction t with
  | zero => exact h
  | succ t ih =>
    exact next_congr hs (evolve hs hp t).property (evolve hs hq t).property ih

end Fast.Numerics.Pivot

