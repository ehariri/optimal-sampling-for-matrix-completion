import MatrixCompletion.FixCoverage

/-! # Pairs of observed entries covering active rows and columns -/

namespace MatrixCompletion.Nonadaptive
open Finset Classical

/-- Ordered pairs of active observations that share neither row nor column. -/
def activePairs {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) (Ω : Sample n m) :
    Finset (Entry n m × Entry n m) :=
  (Ω ×ˢ Ω).filter fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
    p.1.1 ∈ S ∧ p.2.1 ∈ S ∧ p.1.2 ∈ T ∧ p.2.2 ∈ T

private theorem activePairs_arithmetic {a b c : ℕ} (h : c + 1 ≤ a + b) :
    (a - 1) * (b - 1) ≤ a * b - c := by
  cases a with
  | zero => simp
  | succ a =>
    cases b with
    | zero => simp
    | succ b =>
      rw [Nat.succ_sub_one, Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]
      omega

/-- Choose one edge per active row and one per active column, sharing an
anchor edge. The two sets of forbidden pairs overlap at the anchor. -/
theorem activePairs_lower {n m : ℕ} {S : Finset (Fin n)} {T : Finset (Fin m)}
    {Ω : Sample n m} (h : CoversActive S T Ω) :
    (S.card - 1) * (T.card - 1) ≤ (activePairs S T Ω).card := by
  obtain hs | ⟨i₀,hi₀⟩ := S.eq_empty_or_nonempty
  · simp [hs]
  obtain ⟨j₀,_,_⟩ := h.1 i₀ hi₀
  letI : Nonempty (Fin n) := ⟨i₀⟩
  letI : Nonempty (Fin m) := ⟨j₀⟩
  choose! f fT fΩ using h.1
  choose! g' gS gΩ using h.2
  let g (j : Fin m) := if j = f i₀ then i₀ else g' j
  have hg (j) (hj : j ∈ T) : g j ∈ S ∧ (g j,j) ∈ Ω := by
    by_cases he : j = f i₀
    · subst j
      simp [g, hi₀, fΩ i₀ hi₀]
    · simpa [g, he] using And.intro (gS j hj) (gΩ j hj)
  let A := S.image fun i => (i,f i)
  let B := T.image fun j => (g j,j)
  have overlap : 0 < (A ∩ B).card := by
    apply card_pos.mpr
    refine ⟨(i₀,f i₀), mem_inter.mpr ⟨mem_image.mpr ⟨i₀,hi₀,rfl⟩, ?_⟩⟩
    exact mem_image.mpr ⟨f i₀, fT i₀ hi₀, by simp [g]⟩
  have loss : (A ∪ B).card + 1 ≤ S.card + T.card := by
    calc
      _ ≤ (A ∪ B).card + (A ∩ B).card := Nat.add_le_add_left overlap _
      _ = A.card + B.card := card_union_add_card_inter A B
      _ ≤ _ := Nat.add_le_add card_image_le card_image_le
  calc
    _ ≤ S.card * T.card - (A ∪ B).card := activePairs_arithmetic loss
    _ ≤ ((S ×ˢ T) \ (A ∪ B)).card := by rw [← card_product]; exact le_card_sdiff _ _
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun p => ((p.1,f p.1),(g p.2,p.2)))
      · rintro ⟨i,j⟩ hp
        obtain ⟨hij,avoid⟩ := mem_sdiff.mp hp
        obtain ⟨hi,hj⟩ := mem_product.mp hij
        have row : i ≠ g j := fun eq =>
          avoid (mem_union_right A (mem_image.mpr ⟨j,hj,Prod.ext eq.symm rfl⟩))
        have col : f i ≠ j := fun eq =>
          avoid (mem_union_left B (mem_image.mpr ⟨i,hi,Prod.ext rfl eq⟩))
        exact mem_filter.mpr ⟨mem_product.mpr ⟨fΩ i hi,(hg j hj).2⟩,
          row,col,hi,(hg j hj).1,fT i hi,hj⟩
      · intro p _ q _ he
        exact congrArg (fun u : Entry n m × Entry n m => (u.1.1,u.2.2)) he

end MatrixCompletion.Nonadaptive
