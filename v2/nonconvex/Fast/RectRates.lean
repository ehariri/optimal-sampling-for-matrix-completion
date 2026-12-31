import Fast.RectEstimate

/-!
# Physical rates and the corresponding sparse parameters
There is a single logarithm of the larger dimension. All additional
size requirements in the proof follow from the unsaturated rate.
-/
noncomputable section
namespace Fast.Rect
open Constants

variable {a b r m : ℕ} {μ C D p : ℝ}

def fraction (a b m : ℕ) := (m:ℝ)/(a*b:ℕ)

theorem product (a b : ℕ) : a*b = max a b * min a b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h,mul_comm]
  · rw [min_eq_right h,max_eq_left h]

theorem phys_card (ha : 1 ≤ a) (hb : 1 ≤ b) : max a b ≤ Fintype.card (Phys a b) := by
  rw [card_phys,product]
  exact Nat.le_mul_of_pos_right _ (lt_min ha hb)

theorem fraction_eq (ha : 1 ≤ a) (hb : 1 ≤ b) (m : ℕ) :
    fraction a b m * (a*b:ℕ) = m := div_mul_cancel₀ _ (by positivity)

theorem fraction_le (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : m ≤ a*b) :
    fraction a b m ≤ 1 :=
  (div_le_one (by positivity : 0 < ((a*b:ℕ):ℝ))).mpr (Nat.cast_le.mpr hm)

theorem count_to_rate (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : m ≤ a*b)
    (hs : min (a*b) ⌈D * μ * (max a b:ℕ) * r * Real.log (2*(max a b:ℕ))⌉₊ ≤ m) :
    min 1 (D * μ * r * Real.log (2*(max a b:ℕ)) / (min a b:ℕ)) ≤ fraction a b m := by
  rcases min_le_iff.mp hs with h|h
  · apply le_trans (min_le_left _ _)
    rw [Nat.le_antisymm hm h,fraction,div_self (by positivity)]
  apply le_trans (min_le_right _ _)
  have hpos : (0:ℝ) < (min a b:ℕ) := by exact_mod_cast lt_min ha hb
  have h' := Nat.ceil_le.mp h
  rw [fraction,le_div_iff₀ (by positivity : 0 < ((a*b:ℕ):ℝ))]
  rw [product, Nat.cast_mul]
  refine le_trans (le_of_eq ?_) h'
  field_simp

theorem setup (hC : 2 ≤ C) (hn : 2 ≤ max a b)
    (hr : 1 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) (hμ : 1 ≤ μ)
    (hp : p < 1)
    (hs : min 1 (sample C * μ * r * Real.log (2*(max a b:ℕ)) / (min a b:ℕ)) ≤ p) :
    Setup (max a b) r (lifted a b (max a b) μ) p C (eta C) delta (theta C) := by
  have hN : 0 < max a b := by omega
  have hN' : (0:ℝ) < (max a b:ℕ) := by exact_mod_cast hN
  have hμ' := lifted_ge ha hb (le_max_left a b) hμ
  have hD := sample_pos C
  refine Constants.setup hC hn hr hμ' hp.le ?_
  rw [show sample C * lifted a b (max a b) μ * r * Real.log (max a b:ℕ) / (max a b:ℕ) =
      sample C * μ * r * Real.log (max a b:ℕ) / (min a b:ℕ) by
        unfold lifted
        field_simp]
  have h := (min_le_iff.mp hs).resolve_left (not_le.mpr hp)
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.log_le_log hN' (by linarith only [hN'])) (by positivity)) (by positivity)) h

end Fast.Rect
