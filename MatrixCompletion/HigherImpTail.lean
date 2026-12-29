import MatrixCompletion.HigherImpSwap
import MatrixCompletion.DeltaTail

/-! # Decay of the weighted cost of hit rectangles -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical

open private delta_block delta_decay from MatrixCompletion.DeltaTail in
/-- Rescale the dimensions while preserving area. This uses the shorter
support width without changing the rank in the logarithm. -/
private theorem narrow_decay {n m r ρ a : ℝ} {w H : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hr : 2 ≤ r) (hp : 0 < ρ) (ha : 0 ≤ a)
    (width : (w:ℝ) ≤ 2*m/ρ) (many : r ≤ 8*(H:ℝ))
    (small : a ≤ min (n*m) (ρ*n*Real.log (r/(1/10))) / 2^10) :
    (1 - (max 0 (1 - 2*(8*a/n)/m))^w / 2)^H * (80*r^2) ≤ 2^50 := by
  have rp : 0 < r := by linarith only [hr]
  have area : (ρ*n/r) * (m*r/ρ) = n*m := by field_simp
  have scale : r * (ρ*n/r) = ρ*n := by field_simp
  have size : 2*(m*r/ρ)/r = 2*m/ρ := by field_simp
  have x : 2*(8*a/(ρ*n/r))/(m*r/ρ) = 2*(8*a/n)/m := by field_simp
  have miss := delta_block (show 0 < ρ*n/r by positivity)
    (show 0 < m*r/ρ by positivity) rp ha (width.trans_eq size.symm)
    (by rw [area,scale]; exact small)
  rw [x] at miss
  exact delta_decay hr (by positivity)
    (pow_le_one₀ (by positivity) (max_le zero_le_one (sub_le_self _ (by positivity)))) many miss

open private weighted_hits from MatrixCompletion.DeltaPerm in
/-- The total selected weight is small enough to absorb the logarithmic
factor in the benchmark. -/
theorem signWeight_decay {n m r K w : ℕ} {ρ a : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hr : 2 ≤ r) (hp : 0 < ρ) (ha : 0 ≤ a)
    (J : Finset (Fin K)) (B S : Fin K → Finset (Fin m))
    (ds : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j))
    (width : ∀ i, (B i).card ≤ w) (cap : (w:ℝ) ≤ 2*m/ρ)
    (many : r ≤ 8*J.card) (room : 2*(J.card*w) ≤ m+2)
    (cheap : ∀ i ∈ J, ((S i).card:ℝ) ≤ 8*a/n)
    (small : a ≤ min ((n:ℝ)*m) (ρ*n*Real.log ((r:ℝ)/(1/10))) / 2^10) :
    (∑ σ, signWeight J B S σ) / Fintype.card (Equiv.Perm (Fin m)) * (80*(r:ℝ)^2) ≤
      2^50 := by
  let P (σ : Equiv.Perm (Fin m)) (i : Fin K) := ¬ Disjoint ((B i).map σ.toEmbedding) (S i)
  let d := 8*a/(n:ℝ)
  let p := (max 0 (1-2*d/m))^w
  have hit (T : Finset (Fin K)) (sub : T ⊆ J) :
      (∑ σ, if ∀ i ∈ T, P σ i then (1:ℝ) else 0) / Fintype.card (Equiv.Perm (Fin m)) ≤
        (1-p)^T.card := by
    have space := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right w (card_le_card sub))).trans room
    have bound := perm_all_hit hm (by unfold d; positivity : 0 ≤ d)
      T B S (fun i hi j hj => ds i (sub hi) j (sub hj))
      (fun i _ => width i) (fun i hi => cheap i (sub hi)) space
    refine le_trans ?_ bound
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun σ _ => ?_
    unfold P
    split_ifs <;> exact le_rfl
  refine le_trans (mul_le_mul_of_nonneg_right
    (le_trans ?_ (weighted_hits J P p (by
      intro T sub
      refine le_trans ?_ (hit T sub)
      refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)
      split_ifs <;> exact le_rfl))) (by positivity)) ?_
  · refine div_le_div_of_nonneg_right (le_of_eq (sum_congr rfl fun σ _ => ?_)) (by positivity)
    refine prod_congr rfl fun i _ => ?_
    unfold P
    split_ifs <;> norm_num
  · exact narrow_decay (by positivity) (by positivity) (by exact_mod_cast hr)
      hp ha cap (by exact_mod_cast many) small

end
end MatrixCompletion.Nonadaptive
