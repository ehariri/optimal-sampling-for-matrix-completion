import MatrixCompletion.FrProject

/-! # Two observations per column -/
namespace MatrixCompletion.Nonadaptive.Four
open Classical Finset Leverage

/-- A balanced mask uses two distinct entries in each column. -/
def Balanced {n : ℕ} (Ω : Sample n 2) : Prop :=
  ∀ j : Fin 2, (Finset.univ.filter (fun i => (i,j) ∈ Ω)).card = 2

theorem balanced_card {n : ℕ} {Ω : Sample n 2} (b : Balanced Ω) : Ω.card = 4 := by
  rw [card_eq_sum_card_fiberwise (s := Ω) (t := univ) (f := Prod.snd)
    (fun _ _ => mem_univ _)]
  have two (j : Fin 2) : (Ω.filter (fun e => e.2 = j)).card = 2 := by
    refine Eq.trans ?_ (b j)
    apply card_bij' (fun e _ => e.1) (fun i _ => (i,j))
    · intro e he
      exact mem_filter.mpr ⟨mem_univ _,by rw [← (mem_filter.mp he).2]; exact (mem_filter.mp he).1⟩
    · intro e he
      exact Prod.ext rfl (mem_filter.mp he).2.symm
    · intro i _
      rfl
    · intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).2,rfl⟩
  simp [two]

end MatrixCompletion.Nonadaptive.Four
