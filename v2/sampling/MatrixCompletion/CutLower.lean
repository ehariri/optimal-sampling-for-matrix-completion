import MatrixCompletion.CutBase
import MatrixCompletion.CutNecessary
import MatrixCompletion.CutTail

/-! # Power lower bound for the independent inclusion budget

If every positive uniform projection bound fails at size d-1, all smaller
masks can reveal arbitrarily few distinct targets on the same finite test.
The remaining masks are controlled by the factorial tail inequality.
-/

namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage

variable {n m : ℕ}

private theorem projection_card_mono (G : Finset (Mat n m)) {Ω T : Sample n m}
    (sub : Ω ⊆ T) :
    (G.image (sampleProj Ω)).card ≤ (G.image (sampleProj T)).card := by
  apply card_le_card_of_surjOn (sampleProj Ω)
  intro Y hY
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hY
  refine ⟨sampleProj T X, mem_image_of_mem _ hX, ?_⟩
  ext i j
  by_cases h : (i,j) ∈ Ω
  · simp [sampleProj,h,sub h]
  · simp [sampleProj,h]

/-- The size-d tail is the only possible source of a uniform success
guarantee above the contribution of projections of size d-1. -/
theorem bern_power_lower {n m r d : ℕ} {b δ : ℝ} (hd : 0 < d) (hdim : d ≤ n*m)
    (small : ∀ c : ℝ, 0 < c → ¬ ProjectionBound n m r (d-1) c)
    (ok : Feasible .bernoulli n m r δ b) :
    (1-δ) * (d.factorial:ℝ) ≤ b^d := by
  have fac : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  rw [← le_div_iff₀ fac]
  by_contra! lt
  apply small (1-δ-b^d/d.factorial) (sub_pos.mpr lt)
  intro z G good
  let f (Ω : Sample n m) : ℝ := (G.image (sampleProj Ω)).card
  let s (Ω : Sample n m) := if Ω.card = d-1 then f Ω else 0
  let C := ∑ Ω, s Ω
  have snn (Ω) : 0 ≤ s Ω := ite_nonneg (Nat.cast_nonneg _) le_rfl
  have cnn : 0 ≤ C := sum_nonneg fun Ω _ => snn Ω
  change (1-δ-b^d/d.factorial) * G.card ≤ C
  rcases G.eq_empty_or_nonempty with empty|⟨X,hX⟩
  · simpa only [empty, card_empty, Nat.cast_zero, mul_zero] using cnn
  obtain ⟨k,plan⟩ := ok
  obtain ⟨w,hw,allow,bound,solves⟩ := plan z ⟨X,good X hX⟩
  obtain ⟨p,hp,hp',rfl⟩ := independent_iff.mp allow
  rw [bern_cost] at bound
  have tail : chance (bern p) (fun Ω => d ≤ Ω.card) ≤ b^d/d.factorial := by
    exact (le_div_iff₀ fac).mpr ((bern_factorial p hp hp' d).trans
      (pow_le_pow_left₀ (sum_nonneg fun e _ => hp e) bound d))
  have short (Ω : Sample n m) (hΩ : Ω.card < d) : f Ω ≤ C := by
    have room : d-1 < (univ : Sample n m).card := by
      simpa [Entry] using (lt_of_lt_of_le (Nat.sub_lt hd one_pos) hdim)
    obtain ⟨T,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ Ω)
      (show Ω.card ≤ d-1 by omega) room.le
    calc
      f Ω ≤ f T := Nat.cast_le.mpr (projection_card_mono G sub)
      _ = s T := (if_pos sz).symm
      _ ≤ C := single_le_sum (f := s) (fun U _ => snn U) (mem_univ T)
  have total : (1-δ) * G.card ≤ C + b^d/d.factorial * G.card := by
    refine (solves.cut G good).trans ?_
    calc
      _ ≤ ∑ Ω, (bern p Ω * C + (if d ≤ Ω.card then bern p Ω else 0) * G.card) := by
        refine sum_le_sum fun Ω _ => ?_
        by_cases h : d ≤ Ω.card
        · rw [if_pos h]
          exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) (hw.1 Ω)).trans
            (le_add_of_nonneg_left (mul_nonneg (hw.1 Ω) cnn))
        · rw [if_neg h, zero_mul, add_zero]
          exact mul_le_mul_of_nonneg_left (short Ω (lt_of_not_ge h)) (hw.1 Ω)
      _ = C + chance (bern p) (fun Ω => d ≤ Ω.card) * G.card := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, hw.2, one_mul]
        unfold chance
        refine congrArg (fun a : ℝ => C + a * G.card) (sum_congr rfl ?_)
        intro Ω _
        by_cases h : d ≤ Ω.card <;> simp [h]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right tail (Nat.cast_nonneg _))
  rw [sub_mul]
  exact sub_le_iff_le_add.mpr total

end MatrixCompletion.Nonadaptive
