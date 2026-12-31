import MatrixCompletion.CutBase

/-! # Uniform Bernoulli cuts from a projection bound -/

namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage

/-- Retain only masks of size `d`. Each has probability at least
`t^d * (1-t)^(n*m)` under the constant inclusion vector. -/
theorem bern_power_test {n m r d : ℕ} {t c δ : ℝ}
    (lb : ProjectionBound n m r d c) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hq : 1-δ ≤ c*t^d*(1-t)^(n*m)) : BernCuts n m r δ ((n:ℝ)*m*t) := by
  intro z _ F hF
  refine ⟨fun _ => t, fun _ => ht, fun _ => ht', by simp [Entry], ?_⟩
  intro G sub
  have gain := lb z G (fun X hx => hF X (sub hx))
  have miss := sub_nonneg.mpr ht'
  unfold ObservationCut
  refine (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg G.card)).trans ?_
  rw [show c*t^d*(1-t)^(n*m)*G.card = t^d*(1-t)^(n*m)*(c*G.card) by ring]
  refine (mul_le_mul_of_nonneg_left gain (by positivity)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun Ω _ => ?_
  by_cases size : Ω.card = d
  · rw [if_pos size]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    simp only [bern, prod_const, size]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht _)
    exact pow_le_pow_of_le_one miss (sub_le_self _ ht)
      (by simpa [Entry] using card_le_univ Ωᶜ)
  · rw [if_neg size, mul_zero]
    exact mul_nonneg ((bern_law _ (fun _ => ht) (fun _ => ht')).1 Ω) (Nat.cast_nonneg _)

end MatrixCompletion.Nonadaptive
