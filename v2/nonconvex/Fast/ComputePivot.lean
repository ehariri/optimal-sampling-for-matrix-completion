import Fast.ComputeRotation

/-!
# Choosing the pivots and evolving an orthonormal basis

Only active labels participate in either maximization. Ties use
the least index in the active set. The initial complement is
left fixed for every iteration.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Finset
noncomputable section
namespace Fast.Numerics.Pivot

variable {n : ℕ} {B : Sq n} {A : Finset (Fin n)} {U : ONB n}

def best (A : Finset (Fin n)) (f : Fin n → ℝ) (ha : A.Nonempty) : Fin n :=
  (A.filter (fun i => ∀ j ∈ A, f j ≤ f i)).min' (by
    obtain ⟨i,hi,he⟩ := A.exists_max_image f ha
    exact ⟨i,mem_filter.mpr ⟨hi,he⟩⟩)

theorem best_spec (A : Finset (Fin n)) (f : Fin n → ℝ) (ha : A.Nonempty) :
    best A f ha ∈ A ∧ ∀ j ∈ A, f j ≤ f (best A f ha) := by
  unfold best
  exact mem_filter.mp (min'_mem _ _)

theorem best_le (A : Finset (Fin n)) (f : Fin n → ℝ) (ha : A.Nonempty) {i : Fin n}
    (hi : i ∈ A) (he : ∀ j ∈ A, f j ≤ f i) : best A f ha ≤ i := by
  unfold best
  exact min'_le _ i (mem_filter.mpr ⟨hi,he⟩)

structure Spot (B : Sq n) (A : Finset (Fin n)) (U : ONB n) where
  i : Fin n
  j : Fin n
  left : i ∈ A
  right : j ∈ A
  ne : i ≠ j
  nz : ⟪U i,B (U j)⟫ ≠ 0
  row : ∀ k ∈ A, rowCost B U A k ≤ rowCost B U A i
  col : ∀ k ∈ A, cost B U i k ≤ entry B U i j

def chooseSpot (hs : B† = B) (hp : Padded B A U) (he : 0 < offEnergy B U) : Spot B A U := by
  have hn (k : Fin n) (_ : k ∈ A) : 0 ≤ rowCost B U A k :=
    sum_nonneg fun l _ => cost_nonneg B U k l
  have hr : ∃ k ∈ A, 0 < rowCost B U A k :=
    (sum_pos_iff_of_nonneg hn).mp (by rw [← padded_sum hs hp];exact he)
  have ha : A.Nonempty := by obtain ⟨k,hk,_⟩ := hr; exact ⟨k,hk⟩
  let i := best A (rowCost B U A) ha
  let j := best A (cost B U i) ha
  have hi : i ∈ A ∧ ∀ k ∈ A, rowCost B U A k ≤ rowCost B U A i := best_spec .. 
  have hj : j ∈ A ∧ ∀ k ∈ A, cost B U i k ≤ cost B U i j := best_spec ..
  have h₁ : 0 < rowCost B U A i := by
    obtain ⟨k,hk,hk'⟩ := hr
    exact hk'.trans_le (hi.2 k hk)
  have h₂ : 0 < cost B U i j := by
    obtain ⟨l,hl,hl'⟩ := (sum_pos_iff_of_nonneg
      (s := A) (f := cost B U i) fun k _ => cost_nonneg B U i k).mp h₁
    exact hl'.trans_le (hj.2 l hl)
  have hij : i ≠ j := by
    intro e
    simp [cost,e] at h₂
  have hz : ⟪U i,B (U j)⟫ ≠ 0 := by
    intro e
    simp [cost,entry,e] at h₂
  exact ⟨i,j,hi.1,hj.1,hij,hz,hi.2,by simpa only [cost,if_neg hij] using hj.2⟩

def Spot.update (z : Spot B A U) : ONB n :=
  let p := makePair ⟪U z.i,B (U z.i)⟫ ⟪U z.i,B (U z.j)⟫ ⟪U z.j,B (U z.j)⟫ z.nz
  rotate U z.ne p.c p.s p.norm

theorem Spot.rotation (z : Spot B A U) (hs : B† = B) :
    Rotation B A U z.update := by
  refine Or.inr ⟨z.i,z.left,z.j,z.right,z.ne,z.row,z.col,?_,rotate_zero hs U z.ne _⟩
  intro k hi hj
  simp only [update,rotate_apply,column,if_neg hi,if_neg hj]

def next (hs : B† = B) (hp : Padded B A U) : ONB n :=
  if he : 0 < offEnergy B U then (chooseSpot hs hp he).update else U

theorem next_rotation (hs : B† = B) (hp : Padded B A U) :
    Rotation B A U (next hs hp) := by
  unfold next
  split
  · exact Spot.rotation _ hs
  · exact Or.inl ⟨rfl,le_antisymm (le_of_not_gt ‹_›) (energy_nonneg ..)⟩

theorem rotation_exists (hs : B† = B) (hp : Padded B A U) : ∃ V, Rotation B A U V :=
  ⟨next hs hp,next_rotation hs hp⟩

def evolve (hs : B† = B) (hp : Padded B A U) : ℕ → {V : ONB n // Padded B A V}
  | 0 => ⟨U,hp⟩
  | t+1 =>
    let v := evolve hs hp t
    ⟨next hs v.property,(next_rotation hs v.property).padding v.property⟩

theorem evolve_step (hs : B† = B) (hp : Padded B A U) (t : ℕ) :
    Rotation B A (evolve hs hp t).val (evolve hs hp (t+1)).val :=
  next_rotation hs (evolve hs hp t).property

end Fast.Numerics.Pivot
