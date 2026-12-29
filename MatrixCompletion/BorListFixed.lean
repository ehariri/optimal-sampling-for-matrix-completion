import MatrixCompletion.BorListUpper

/-! # Positive fixed-size success from the list tests -/

namespace MatrixCompletion.Nonadaptive
open Finset Classical Minimax Leverage
variable {n m r D d : ℕ} {C R : ℝ}

open private projection_card_mono from MatrixCompletion.CutLower in
/-- A list can cover at most N targets per projected value. Average this
count over the D draws and pad each realized mask for the size-D test. -/
theorem BorLists.projection (lists : BorLists n m r D R C) (dim : D ≤ n*m) :
    ProjectionBound n m r D (D.factorial / (2*R)^D / Real.exp (C*R)) := by
  intro z G good
  let count (Ω : Sample n m) : ℝ :=
    if Ω.card = D then ((G.image (sampleProj Ω)).card:ℝ) else 0
  let B := ∑ Ω, count Ω
  have nn (Ω) : 0 ≤ count Ω := ite_nonneg (Nat.cast_nonneg _) le_rfl
  have bn : 0 ≤ B := sum_nonneg fun _ _ => nn _
  rcases G.eq_empty_or_nonempty with empty | ⟨X,hX⟩
  · rw [empty,card_empty,Nat.cast_zero,mul_zero]
    exact sum_nonneg fun _ _ => ite_nonneg (Nat.cast_nonneg _) le_rfl
  obtain ⟨π,N,_,cap,L,_,cover⟩ := lists z ⟨X,good X hX⟩
  let wt (x : Fin D → Entry n m) := ∏ j, π.prob (x j)
  let hit (x : Fin D → Entry n m) (Y : Mat n m) :=
    ∃ i, L (univ.image x) i (sampleProj (univ.image x) Y) = Y
  have wc (x : Fin D → Entry n m) :
      ((G.filter (hit x)).card : ℝ) ≤ Real.exp (C*R) * B := by
    let Ω := univ.image x
    let P := G.image (sampleProj Ω)
    have room : D ≤ (univ : Sample n m).card := by simpa [Entry] using dim
    have sz : Ω.card ≤ D := card_image_le.trans (by simp)
    obtain ⟨T,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ Ω) sz room
    have cp : (P.card:ℝ) ≤ B := by
      refine (Nat.cast_le.mpr (projection_card_mono G sub)).trans ?_
      refine le_trans ?_ (single_le_sum (f:=count) (fun _ _ => nn _) (mem_univ T))
      exact (if_pos size).symm.le
    have cover : G.filter (hit x) ⊆
        ((univ : Finset (Fin N)) ×ˢ P).image (fun t => L Ω t.1 t.2) := by
      intro Y hy
      obtain ⟨mem,i,eq⟩ := mem_filter.mp hy
      exact mem_image.mpr ⟨(i, sampleProj Ω Y), mem_product.mpr
        ⟨mem_univ _,mem_image_of_mem _ mem⟩, eq⟩
    have le := (card_le_card cover).trans card_image_le
    rw [card_product,card_univ,Fintype.card_fin] at le
    refine (Nat.cast_le.mpr le).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul cap cp (Nat.cast_nonneg _) (Real.exp_pos _).le
  rw [div_mul_eq_mul_div, div_le_iff₀' (Real.exp_pos _)]
  change _ ≤ Real.exp (C*R) * B
  calc
    _ = ∑ _ ∈ G, (D.factorial:ℝ) / (2*R)^D := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ Y ∈ G, ∑ x, if hit x Y then wt x else 0 := by
      refine sum_le_sum fun Y hY => ?_
      obtain ⟨S,hs⟩ := good Y hY
      exact cover Y S hs
    _ = ∑ x, ∑ Y ∈ G, if hit x Y then wt x else 0 := sum_comm
    _ ≤ ∑ x, (Real.exp (C*R) * B) * wt x := by
      refine sum_le_sum fun x _ => ?_
      rw [← sum_filter, sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (wc x) (prod_nonneg fun _ _ => π.nonneg _)
    _ = _ := by rw [← mul_sum, show ∑ x, wt x = 1 from iid_total D π.prob π.mass, mul_one]

theorem BorLists.fixed (lists : BorLists n m r D R C) (hR : 0 < R) (dim : D ≤ n*m) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ Feasible .fixed n m r δ (D:ℝ) := by
  have fp : 0 < (D.factorial:ℝ) := by exact_mod_cast D.factorial_pos
  exact (fixed_positive_iff dim).mpr ⟨_,by positivity,lists.projection dim⟩

theorem bor_list_degree (hR : 0 < R) (dim : D ≤ n*m) (lists : BorLists n m r D R C)
    (hd : FirstPositive n m r d) : d ≤ D := hd.2 (lists.fixed hR dim)

end MatrixCompletion.Nonadaptive
