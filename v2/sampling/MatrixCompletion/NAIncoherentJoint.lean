import MatrixCompletion.NAIncoherentGeometry
import MatrixCompletion.NAJoint

/-! # A fixed mask against an incoherent family with unknown scores -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Minimax

variable {n m r : ℕ} {δ μ : ℝ}

/-- When μr exceeds the short dimension, the area cap already applies.
It is enough to use the capped quantity in the block-width estimate. -/
private theorem cap_rate (hr : 2 ≤ r) (hd : 0 < δ) (hd' : δ ≤ 1/10)
    (n m : ℕ) (μ : ℝ) :
    min (↑(n*m) : ℝ) (μ * ↑(r*n) * Real.log ((r:ℝ)/δ)) ≤
      min ((n:ℝ)*m) (min (μ*r) (m:ℝ)*n*Real.log ((r:ℝ)/δ)) := by
  rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc μ]
  rcases le_total (μ*r) (m:ℝ) with low|high
  · rw [min_eq_left low]
  rw [min_eq_right high]
  have large : (2:ℝ)*2 ≤ r/δ := by
    apply (le_div_iff₀ hd).mpr
    linarith only [hd',show (2:ℝ) ≤ r by exact_mod_cast hr]
  have lg := Real.log_le_log (by norm_num : (0:ℝ) < 2*2) large
  rw [Real.log_mul (by norm_num) (by norm_num)] at lg
  have one : 1 ≤ Real.log ((r:ℝ)/δ) := by linarith only [lg, Real.log_two_gt_d9]
  refine (min_le_left _ _).trans (le_min le_rfl ?_)
  rw [mul_comm (n:ℝ)]
  exact le_mul_of_one_le_right (by positivity) one

/-- The mask is fixed independently of the column permutation. No equality
of score vectors across permutations is needed when scores are withheld. -/
theorem incoherent_joint_hit_bound (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (hμ : 1 ≤ μ)
    (F : IncoherentGeometry n m r μ) (Ω : Sample n m) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/10)
    (small : (Ω.card : ℝ) ≤ min (↑(n*m) : ℝ) (μ * ↑(r*n) * Real.log ((r:ℝ)/δ)) / 2^10) :
    (∑ σ : Equiv.Perm (Fin m), if hitsAll (F.family σ).cells Ω then (1:ℝ) else 0) /
      Fintype.card (Equiv.Perm (Fin m)) ≤ 1 - 7*δ/2 := by
  obtain ⟨J,k1,many,room,disj,cheap⟩ := F.flat.cheap_signs hr hrm hmn Ω
  have rp : 0 < r := by omega
  have mp : 0 < m := by omega
  have up := zero_lt_one.trans_le hμ
  let ρ := min (μ*r) (m:ℝ)
  have hp : 0 < ρ := by unfold ρ; positivity
  have lb : (r:ℝ) ≤ ρ :=
    le_min (le_mul_of_one_le_left (by positivity) hμ) (by exact_mod_cast hrm)
  have narrow : ⌈(m:ℝ)/ρ⌉₊ ≤ ⌈(m:ℝ)/r⌉₊ := Nat.ceil_mono
    (div_le_div_of_nonneg_left (by positivity) (by positivity) lb)
  have space := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left J.card narrow)).trans room
  have rate := small.trans (div_le_div_of_nonneg_right (cap_rate hr hd hd' n m μ) (by positivity))
  refine joint_of_selection (by omega) mp rp hp Ω hd hd' rate
    _ J F.cols (fun i => observed Ω (F.flat.rows i))
    (fun σ h i _ => (F.hit σ Ω).mp h i) k1 many space
    (fun i hi j hj ne => F.disj i j (disj i hi j hj ne)) (fun i _ => F.width i) ?_ cheap
  have one : 1 ≤ (m:ℝ)/ρ := (one_le_div hp).mpr (min_le_right _ _)
  rw [mul_div_assoc]
  linarith only [one,Nat.ceil_lt_add_one (zero_le_one.trans one)]

end
end MatrixCompletion.Nonadaptive
