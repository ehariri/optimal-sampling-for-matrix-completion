import MatrixCompletion.FrExponentScalar
import MatrixCompletion.FrWeights
import MatrixCompletion.FrUnit

/-! # Rank two, comparison of pointwise and Borel exponents -/

namespace MatrixCompletion.Nonadaptive
open Frontier

/-- The two estimates use the same fixed-mask allocation, obtained from
the pointwise projection tests without any Borel hypothesis. -/
theorem fr_exponent (tower : FrUnit.Tower) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {n m d : ℕ}, 2 ≤ m → m ≤ n → FirstPositive n m 2 d →
      0 ≤ (scoreDimension n m 2:ℝ)-d ∧
      (scoreDimension n m 2:ℝ)-d ≤ K * min (m:ℝ) (((n:ℝ)+m)^((1:ℝ)/3)) := by
  obtain ⟨Δ,B,hd,hb,rot⟩ := tower_rotations tower
  obtain ⟨C,hc,smooth⟩ := fr_weights hd
  obtain ⟨b,small⟩ := width hd hb
  let K := max ((b:ℝ)+3) (cubeCost B C)
  have K1 : 1 ≤ K := le_trans (by linarith : (1:ℝ) ≤ b+3) (le_max_left _ _)
  refine ⟨K,K1,?_⟩
  intro n m d hm hmn first
  have hn := hm.trans hmn
  have upper := (pointwise_degree (by decide) hm hmn first).2.1
  have room := upper.trans (scoreDimension_size hm hmn)
  obtain ⟨c,hc',bound⟩ := (fixed_positive_iff room).mp first.1
  obtain ⟨δ,_,hu,w,hw,fixed,ok⟩ := fixed_of_projection room hc' bound
  have rect : n-2 < d+b := by
    by_contra! large
    apply small.not_ge
    apply loss_nonneg (sub_pos.mpr hu)
    intro N
    obtain ⟨f,hf,⟨R⟩⟩ := rot N
    exact ⟨f,hf,rectangular_bound R hn hm hd large hw hu ok fixed⟩

  have tp : 1 ≤ cube n m := cube_one hm
  have sq : 0 ≤ gap n m d B C (C * cube n m) := by
    apply loss_nonneg (sub_pos.mpr hu)
    intro N
    obtain ⟨f,hf,⟨R⟩⟩ := rot N
    exact ⟨f,hf,weighted_bound R hn hm hd hc
      (le_mul_of_one_le_right (zero_le_one.trans hc) tp) smooth hw hu ok fixed⟩
  refine ⟨sub_nonneg.mpr (Nat.cast_le.mpr upper),?_⟩
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans K1)]
  exact le_min ((short_bound hm hmn rect).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
    ((cube_bound hm hmn hb hc sq).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans tp)))

end MatrixCompletion.Nonadaptive
