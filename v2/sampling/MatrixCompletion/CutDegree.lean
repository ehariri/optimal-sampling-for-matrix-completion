import MatrixCompletion.CutBase
import MatrixCompletion.DeltaRisk
import MatrixCompletion.NARows

/-! # Existence of a positive projection degree

The full mask identifies every target. At size zero, arbitrarily many
positive multiples of a fixed nonzero target have identical observations
and identical scores.
-/
namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage

variable {n m r : ℕ}

private theorem full_projection_bound : ProjectionBound n m r (n*m) 1 := by
  intro z G _
  have eq : sampleProj (univ : Sample n m) = id := by
    funext X
    ext i j
    simp [sampleProj]
  let f (Ω : Sample n m) :=
    if Ω.card = n*m then ((G.image (sampleProj Ω)).card : ℝ) else 0
  have bound := single_le_sum (f := f) (s := univ)
    (fun Ω _ => ite_nonneg (Nat.cast_nonneg _) le_rfl) (mem_univ univ)
  have card : (univ : Sample n m).card = n*m := by simp [Entry]
  exact le_trans (by simp [f, card, eq]) bound

open private target_ne_zero changeScale from MatrixCompletion.DeltaRisk in
private theorem no_empty_projection (hr : 0 < r) {X : Mat n m}
    (S : CompactSVD X r) (c : ℝ) (hc : 0 < c) :
    ¬ ProjectionBound n m r 0 c := by
  intro bound
  obtain ⟨K,hK⟩ := exists_nat_gt (1/c)
  let F (i : Fin K) := ((i.val:ℝ) + 1) • X
  let G := univ.image F
  have inj : Function.Injective F := by
    intro i j eq
    have same : (i.val:ℝ) + 1 = (j.val:ℝ) + 1 :=
      smul_left_injective ℝ (target_ne_zero hr S) eq
    exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel same))
  have size : G.card = K := by simp [G, card_image_of_injective _ inj]
  have good : InProfile r (scores S) G := by
    intro Y hY
    obtain ⟨i,_,rfl⟩ := mem_image.mp hY
    exact ⟨changeScale S (show 0 < (i.val:ℝ) + 1 by positivity), rfl⟩
  have obs : G.image (sampleProj ∅) ⊆ ({0} : Finset (Mat n m)) := by
    intro Y hY
    obtain ⟨Z,_,rfl⟩ := mem_image.mp hY
    apply mem_singleton.mpr
    ext i j
    simp [sampleProj]
  have test := bound _ _ good
  rw [size, sum_eq_single (∅ : Sample n m)] at test
  · rw [if_pos card_empty] at test
    have small : c * K ≤ 1 := test.trans (by simpa using card_le_card obs)
    exact not_lt_of_ge small (by simpa only [mul_comm] using (div_lt_iff₀ hc).mp hK)
  · exact fun Ω _ ne => if_neg (mt card_eq_zero.mp ne)
  · simp

/-- The first mask size with a positive uniform projection bound lies
between one and the size of the matrix, inclusive. -/
theorem projection_degree {n m r : ℕ} (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n*m ∧ (∃ c : ℝ, 0 < c ∧ ProjectionBound n m r d c) ∧
      (∀ j, j < d → ∀ c : ℝ, 0 < c → ¬ ProjectionBound n m r j c) := by
  let P (d : ℕ) := ∃ c : ℝ, 0 < c ∧ ProjectionBound n m r d c
  have top : P (n*m) := ⟨1, one_pos, full_projection_bound⟩
  have ex : ∃ d, P d := ⟨_,top⟩
  refine ⟨Nat.find ex, ?_, Nat.find_min' ex top, Nat.find_spec ex, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro eq
    have zero := Nat.find_spec ex
    rw [eq] at zero
    obtain ⟨c,hc,bd⟩ := zero
    obtain ⟨F,_,valid⟩ := row_family hr (hrm.trans hmn) hrm
    obtain ⟨b⟩ := F.inhabited
    obtain ⟨S,_⟩ := valid b
    exact no_empty_projection hr S c hc bd
  · exact fun j hj c hc bd => Nat.find_min ex hj ⟨c,hc,bd⟩

end MatrixCompletion.Nonadaptive
