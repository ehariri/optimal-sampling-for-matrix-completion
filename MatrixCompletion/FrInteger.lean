import MatrixCompletion.FrIntegerBase
import MatrixCompletion.FrFlat
import MatrixCompletion.FrGauss

/-! # The ordinary integer box on the flat four-by-two profile

The Gaussian count is uniform over the 24 choices of ordered row pairs.
No restriction on zero entries or on the two positive singular values
is imposed.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax

/-- Finite-family form, for direct comparison with projection counts. -/
theorem fr_integer_bound (M : ℕ) (F : Finset (Mat 4 2)) (h : InProfile 2 (flat 4 2 2) F)
    (box : ∀ X ∈ F, FrIntegerBox M X) : F.card ≤ 7464960*M^4 := by
  by_cases zero : M = 0
  · subst M
    rw [IntegerBox.zero F h box,card_empty]
    exact Nat.zero_le _
  have rot (X : Mat 4 2) (hx : X ∈ F) :
      ∃ R : IntegerBox.Perm, IntegerBox.chart R X ∧ Nonempty (CompactSVD X 2) := by
    obtain ⟨S,eq⟩ := h X hx
    have flatU (i) : energy S.U i = (1:ℝ)/2 := by
      have row : energy S.U i = (2:ℝ)/4 := by
        simpa only [scores,energy,flat,Nat.cast_ofNat] using
          congrFun (congrArg Prod.fst eq) i
      linarith only [row]
    obtain ⟨R,chart⟩ := fr_flat S flatU
    exact ⟨R,chart,⟨S⟩⟩
  refine (IntegerBox.count (C:=311040*M^4) F box rot ?_).trans_eq ?_
  · exact fun T hv => fr_gauss_bound M (Nat.pos_of_ne_zero zero) T hv
  · rw [← mul_assoc]
    rfl

/-- All integer matrices with absolute entries at most M, rank two,
and the flat profile in the four-by-two experiment. -/
def frIntegerFamily (M : ℕ) : Set (Mat 4 2) :=
  {X | FrIntegerBox M X ∧ ∃ S : CompactSVD X 2, scores S = flat 4 2 2}

theorem fr_integer_box (M : ℕ) :
    (frIntegerFamily M).Finite ∧ (frIntegerFamily M).ncard ≤ 7464960*M^4 := by
  apply IntegerBox.finite_of_uniform
  exact fun F h => fr_integer_bound M F (fun X hx => (h X hx).2) (fun X hx => (h X hx).1)

end
end MatrixCompletion.Nonadaptive
