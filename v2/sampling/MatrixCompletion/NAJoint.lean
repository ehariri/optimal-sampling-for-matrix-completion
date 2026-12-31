import MatrixCompletion.NASelection
import MatrixCompletion.NAPermutation
import MatrixCompletion.NAJointTail

/-! # A fixed mask tested against a random column permutation -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax

variable {n m r : ℕ}

/-- Expose only the selected columns. All rectangles can be hit only if
each of the selected blocks intersects its observed column set. -/
theorem joint_of_selection {k w : ℕ} {ρ δ : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hr : 0 < r) (hρ : 0 < ρ)
    (Ω : Sample n m) (hd : 0 < δ) (hd' : δ ≤ 1/10)
    (small : (Ω.card : ℝ) ≤ min ((n:ℝ)*m) (ρ*n*Real.log ((r:ℝ)/δ)) / 2^10)
    (E : Equiv.Perm (Fin m) → Prop) (J : Finset (Fin k))
    (B S : Fin k → Finset (Fin m))
    (cover : ∀ σ, E σ → ∀ i ∈ J, ¬ Disjoint ((B i).map σ.toEmbedding) (S i))
    (k1 : 1 ≤ J.card) (many : r ≤ 8*J.card) (room : 2*(J.card*w) ≤ m+2)
    (disj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j))
    (width : ∀ i ∈ J, (B i).card ≤ w) (bound : (w:ℝ) ≤ 2*m/ρ)
    (cheap : ∀ i ∈ J, ((S i).card:ℝ) ≤ 8*Ω.card/(n:ℝ)) :
    (∑ σ, if E σ then (1:ℝ) else 0) / Fintype.card (Equiv.Perm (Fin m)) ≤ 1 - 7*δ/2 := by
  have hit := perm_all_hit hm (by positivity : 0 ≤ 8*Ω.card/(n:ℝ))
    J B S disj width cheap room
  have tail := joint_tail (by positivity) (by positivity) (by positivity) hρ
    (by positivity) hd hd' bound k1 (by exact_mod_cast many) small
  refine le_trans ?_ (hit.trans tail)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro σ _
  by_cases h : E σ
  · rw [if_pos h,if_pos (cover σ h)]
  · rw [if_neg h]
    split <;> norm_num

/-- A fixed sufficiently small mask misses a rectangle with probability
at least 7δ/2 over the permutation, even if its entries are coordinated. -/
theorem joint_hit_bound (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (F : Geometry n m r) (Ω : Sample n m) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/10)
    (small : (Ω.card : ℝ) ≤ min (↑(n*m) : ℝ) (↑(r*n) * Real.log ((r:ℝ)/δ)) / 2^10) :
    (∑ σ : Equiv.Perm (Fin m), if hitsAll (F.family σ).cells Ω then (1:ℝ) else 0) /
      Fintype.card (Equiv.Perm (Fin m)) ≤ 1 - 7*δ/2 := by
  obtain ⟨J,k1,many,room,disj,cheap⟩ := F.cheap_signs hr hrm hmn Ω
  have rp : 0 < r := by omega
  rw [Nat.cast_mul,Nat.cast_mul] at small
  refine joint_of_selection (by omega) (by omega) rp (by positivity) Ω hd hd' small
    _ J F.cols (fun i => observed Ω (F.rows i))
    (fun σ h i _ => (F.hit σ Ω).mp h i) k1 many room disj (fun i _ => F.width i) ?_ cheap
  have one : 1 ≤ (m:ℝ)/r := (one_le_div (by positivity)).mpr (by exact_mod_cast hrm)
  rw [mul_div_assoc]
  linarith only [one,Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/r)]

/-- For a deterministic mask, the cheapest row block leaves enough
unobserved columns to move its designated column block entirely off the mask. -/
theorem deterministic_miss (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (F : Geometry n m r) (Ω : Sample n m) (small : 8 * Ω.card ≤ n*m) :
    ∃ σ : Equiv.Perm (Fin m), ¬ hitsAll (F.family σ).cells Ω := by
  have many := F.many
  haveI : NeZero F.k := ⟨by omega⟩
  have avg : (∑ i, 2 * (observed Ω (F.rows i)).card) ≤ ∑ _i : Fin F.k, m := by
    rw [← mul_sum, sum_const, card_univ, Fintype.card_fin,smul_eq_mul]
    nlinarith only [small,F.observed_sum Ω,Nat.mul_le_mul_right m many]
  obtain ⟨i,_,cheap⟩ := exists_le_of_sum_le univ_nonempty avg
  have rp : 0 < r := by omega
  have half : (m:ℝ)/r ≤ (m:ℝ)/2 := div_le_div_of_nonneg_left (by positivity)
    (by norm_num) (by exact_mod_cast hr)
  have width : ⌈(m:ℝ)/r⌉₊ ≤ (m+1)/2 := by
    have ceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/r)
    have bound : 2 * ⌈(m:ℝ)/r⌉₊ < m + 2 := by
      exact_mod_cast (show 2*(⌈(m:ℝ)/r⌉₊:ℝ) < m+2 by linarith only [ceil,half])
    omega
  have room : (F.cols i).card + (observed Ω (F.rows i)).card ≤ m := by
    have := F.width i
    omega
  obtain ⟨σ,miss⟩ := perm_avoid_exists _ _ room
  exact ⟨σ,fun hit => (F.hit σ Ω).mp hit i miss⟩

end
end MatrixCompletion.Nonadaptive
