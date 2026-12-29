import MatrixCompletion.NAEnvelope

namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage Minimax

/-- Counting the observed columns separately in each row counts every entry once. -/
theorem imp_row_sum {n m : ℕ} (Ω : Sample n m) :
    (∑ i : Fin n, ((observed Ω {i}).card : ℝ)) = (Ω.card:ℝ) := by
  rw [← Nat.cast_sum]
  apply congrArg (Nat.cast : ℕ → ℝ)
  rw [card_eq_sum_card_fiberwise (s := Ω) (t := univ) (f := Prod.fst)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  simp only [observed, mem_singleton]
  apply card_image_of_injOn
  intro x hx y hy eq
  exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq

end MatrixCompletion.Nonadaptive
