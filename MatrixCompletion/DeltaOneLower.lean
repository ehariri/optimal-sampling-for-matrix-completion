import MatrixCompletion.DeltaOne

/-! # Fixed counts on the flat rank-one profile -/
namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage Minimax

/-- A feasible fixed, successive, or deterministic rule must distinguish
enough signs at the count used on the flat profile. -/
theorem one_fixed_lower {n m : ℕ} {δ b : ℝ} {d : Model}
    (hm : 0 < m) (hmn : m ≤ n)
    (hd : d = .fixed ∨ d = .successive ∨ d = .deterministic)
    (h : Feasible d n m 1 δ b) :
    ∃ k : ℕ, (k:ℝ) ≤ b ∧ 1-δ ≤ bitSuccess (n+m-1) k := by
  obtain ⟨F⟩ := geometry (by decide : 0 < 1) hm hmn
  obtain ⟨j, plan⟩ := h
  obtain ⟨w, law, allowed, bound, ok⟩ :=
    plan _ (flat_realized (hm.trans_le hmn) hm (F.family (Equiv.refl _)))
  obtain ⟨k,fixed⟩ : ∃ k, Fixed w k := by
    rcases hd with rfl | rfl | rfl
    · exact ⟨j,allowed⟩
    · exact ⟨j,Successive.fixed allowed⟩
    · obtain ⟨T,rfl⟩ := (show ∃ T, w = point T from allowed)
      exact ⟨T.card, point_allowed .fixed (hm.trans_le hmn) hm T⟩
  rw [fixed_cost law fixed] at bound
  refine ⟨k,bound,(one_success_count hm hmn ok).trans_eq ?_⟩
  calc
    _ = ∑ Ω, w Ω * bitSuccess (n+m-1) k := by
      refine sum_congr rfl fun Ω _ => ?_
      by_cases he : w Ω = 0
      · simp [he]
      · rw [fixed Ω he]
    _ = _ := by rw [← sum_mul, law.2, one_mul]

end MatrixCompletion.Nonadaptive
