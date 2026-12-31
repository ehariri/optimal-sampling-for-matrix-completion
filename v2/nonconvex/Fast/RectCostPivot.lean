import Fast.ComputeTrace

/-!
# Equivalence of ambient and small Jacobi updates

The embedding W acts on a q-dimensional space. Every pivot value and
every tie is determined by the q-by-q compressed inverse Gram. Both
traces start from the same active coordinate columns. This proof also
covers an empty active space and a rank-deficient iterate.
-/

open scoped RealInnerProductSpace InnerProduct
open Fast.Recovery Fast.Numerics Fast.Numerics.Pivot Finset ContinuousLinearMap
noncomputable section
namespace Fast.RectPivot

variable {N q : ℕ} {B : Sq N} {D : Sq q} {W : Block N q} {U : ONB N} {V : ONB q}
  {hq : q ≤ N}

def Aligned (hq : q ≤ N) (W : Block N q) (U : ONB N) (V : ONB q) :=
  ∀ i, U (Fin.castLE hq i) = W (V i)

theorem argMax (ha : (active hq).Nonempty) (hb : (univ : Finset (Fin q)).Nonempty)
    {f : Fin N → ℝ} {g : Fin q → ℝ} (h : ∀ i, f (Fin.castLE hq i) = g i) :
    best (active hq) f ha = Fin.castLE hq (best univ g hb) := by
  obtain ⟨hi,hi'⟩ := best_spec (active hq) f ha
  obtain ⟨hj,hj'⟩ := best_spec univ g hb
  have mem (k : Fin q) : Fin.castLE hq k ∈ active hq :=
    mem_image.mpr ⟨k,mem_univ _,rfl⟩
  apply le_antisymm
  · refine best_le _ _ _ (mem _) ?_
    intro k hk
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
    rw [h,h]
    exact hj' l hl
  · obtain ⟨l,hl,he⟩ := mem_image.mp hi
    rw [← he]
    change best univ g hb ≤ l
    refine best_le _ _ _ hl ?_
    intro k _
    rw [← h,← h,he]
    exact hi' _ (mem k)

variable (hw : Ortho W) (hc : ∀ x, B (W x) = W (D x)) (hv : Aligned hq W U V)
include hw hc hv

theorem cost_eq (i j : Fin q) :
    cost B U (Fin.castLE hq i) (Fin.castLE hq j) = cost D V i j := by
  simp only [cost,entry,hv i,hv j,hc,hw.inner,(Fin.castLE_injective hq).eq_iff]

theorem row_eq (i : Fin q) :
    rowCost B U (active hq) (Fin.castLE hq i) = rowCost D V univ i := by
  rw [rowCost,active,sum_image (Fin.castLE_injective hq).injOn]
  exact sum_congr rfl fun j _ => cost_eq hw hc hv i j

theorem energy_eq (hs : B† = B) (ht : D† = D)
    (hp : Padded B (active hq) U) (hl : Padded D univ V) :
    offEnergy B U = offEnergy D V := by
  rw [padded_sum hs hp,padded_sum ht hl,active,sum_image (Fin.castLE_injective hq).injOn]
  exact sum_congr rfl fun i _ => row_eq hw hc hv i

theorem update_eq (x : Spot B (active hq) U) (y : Spot D univ V)
    (hi : x.i = Fin.castLE hq y.i) (hj : x.j = Fin.castLE hq y.j) :
    Aligned hq W x.update y.update := by
  intro k
  simp only [Spot.update,rotate_apply,column,makePair,hi,hj,hv k,hv y.i,hv y.j,hc,hw.inner,
    (Fin.castLE_injective hq).eq_iff,apply_ite W,map_add,map_smul]

theorem next_eq (hs : B† = B) (ht : D† = D)
    (hp : Padded B (active hq) U) (hl : Padded D univ V) :
    Aligned hq W (Pivot.next hs hp) (Pivot.next ht hl) := by
  have he := energy_eq hw hc hv hs ht hp hl
  by_cases hu : 0 < offEnergy B U
  · have hu' : 0 < offEnergy D V := he ▸ hu
    let x := chooseSpot hs hp hu
    let y := chooseSpot ht hl hu'
    have ha : (active hq).Nonempty := ⟨x.i,x.left⟩
    have hb : (univ : Finset (Fin q)).Nonempty := ⟨y.i,y.left⟩
    have hi : x.i = Fin.castLE hq y.i := argMax ha hb (row_eq hw hc hv)
    have hj : x.j = Fin.castLE hq y.j := by
      change best _ (cost B U x.i) ha = Fin.castLE hq (best _ (cost D V y.i) hb)
      rw [hi]
      exact argMax ha hb (cost_eq hw hc hv y.i)
    simp only [Pivot.next,dif_pos hu,dif_pos hu']
    exact update_eq hw hc hv x y hi hj
  · have hu' : ¬ 0 < offEnergy D V := he ▸ hu
    simp only [Pivot.next,dif_neg hu,dif_neg hu']
    exact hv

theorem evolve_eq (hs : B† = B) (ht : D† = D) (hp : Padded B (active hq) U)
    (hl : Padded D univ V) (t : ℕ) :
    Aligned hq W (evolve hs hp t).val (evolve ht hl t).val := by
  induction t with
  | zero => exact hv
  | succ t ih =>
    exact next_eq hw hc ih hs ht (evolve hs hp t).property (evolve ht hl t).property

end Fast.RectPivot

