import MatrixCompletion.ImpRate
import MatrixCompletion.ImpLow
import MatrixCompletion.ImpFactor

/-! # The high-confidence converse for arbitrary expected-size masks

Uniformly hiding a minimum-size right support gives a hypergeometric miss
probability in each row. Average first over the supports, then over masks.
All masks, including unusually large ones, are charged at their actual size.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
variable {n m k : ℕ} {δ α b : ℝ} {w : Weight n m}

/-- On rows too short to pay a ninth of the benchmark, twice the
permitted miss probability is a lower bound for the actual miss probability. -/
theorem imp_short_row (hm : 0 < m) (ha : 1 ≤ α) (ham : α ≤ m)
    (hd : 0 < δ) (hu : δ ≤ 1/10) (short : 9*(k:ℝ) < impWidth m α δ) :
    let l := ⌈(m:ℝ)/α⌉₊
    (m.choose l:ℝ) * (2*δ) ≤ ((m-k).choose l:ℝ) := by
  intro l
  have hl : l ≤ m := Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg m) ha)
  have size : 8*(k:ℝ) ≤ m*(1-1/α) := by
    by_cases e : k = 0
    · rw [e,Nat.cast_zero,mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr
        (div_le_self (by norm_num : (0:ℝ) ≤ 1) ha))
    have kp : (1:ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr e)
    linarith only [kp,short,imp_width_cap m α δ]
  obtain ⟨hk,safe⟩ := imp_factor hm ha ham size
  have miss := imp_hyper_lower hl hk (show 0 ≤ (1-1/α)^4 by positivity) safe
  have bound : 2*δ ≤ ((1-1/α)^4)^k :=
    le_of_not_ge (fun h => short.not_ge (imp_width_need m ha hd hu h))
  exact (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)).trans miss

/-- Aggregate the hypergeometric lower bounds without assuming independent rows. -/
theorem imp_hyper_total (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hw : IsLaw w) (ok : HiddenSolves 1 α δ w) :
    let l := ⌈(m:ℝ)/α⌉₊
    (∑ Ω, w Ω * ∑ i : Fin n, ((m-(observed Ω {i}).card).choose l : ℝ)) ≤
      (m.choose l:ℝ) * (δ*n) := by
  intro l
  let sets := (univ : Finset (Fin m)).powersetCard l
  have hl : l ≤ m := Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg m) ha)
  have row (Ω : Sample n m) :
      (∑ i : Fin n, ((m-(observed Ω {i}).card).choose l : ℝ)) =
        ∑ T ∈ sets, ((n:ℝ) - impHits Ω T) := by
    simp_rw [← imp_hyper _ hl]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [eq_sub_iff_add_eq,impHits,← sum_add_distrib]
    trans ∑ _i : Fin n, (1:ℝ)
    · exact sum_congr rfl fun i _ => by split <;> norm_num
    · simp
  simp_rw [row, mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun T h => imp_miss_sharp (hm.trans_le hmn) hm hmn ha hw ok T
    (mem_powersetCard.mp h).2).trans_eq ?_
  simp [l,card_powersetCard]

private theorem high_charge (hm : 0 < m) (ha : 1 ≤ α) (ham : α ≤ m)
    (hd : 0 < δ) (hu : δ ≤ 1/10) (Ω : Sample n m) :
    let l := ⌈(m:ℝ)/α⌉₊
    let W := impWidth m α δ
    let C := (m.choose l:ℝ)
    n*(C*(2*δ)*W) ≤ C*(18*δ)*Ω.card +
      W * ∑ i : Fin n, ((m-(observed Ω {i}).card).choose l : ℝ) := by
  intro l W C
  have wp : 0 < W := imp_width_pos m ha hd hu
  have cp : 0 ≤ C := Nat.cast_nonneg _
  rw [← imp_row_sum Ω,mul_sum,mul_sum,← sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, C*(2*δ)*W := by simp
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      let k := (observed Ω {i}).card
      by_cases short : 9*(k:ℝ) < W
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        rw [mul_comm _ W]
        exact mul_le_mul_of_nonneg_left (imp_short_row hm ha ham hd hu short) wp.le
      · refine le_add_of_le_of_nonneg ?_ (by positivity)
        calc
          _ ≤ C*(2*δ)*(9*(k:ℝ)) :=
            mul_le_mul_of_nonneg_left (le_of_not_gt short) (by positivity)
          _ = _ := by unfold k; ring

private theorem high_small_alpha (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (ham : α ≤ m) (hd : 0 < δ) (hu : δ ≤ 1/10)
    (hw : IsLaw w) (ok : HiddenSolves 1 α δ w) :
    n * impWidth m α δ / 18 ≤ cost w := by
  let l := ⌈(m:ℝ)/α⌉₊
  let W := impWidth m α δ
  let C := (m.choose l:ℝ)
  let D (Ω : Sample n m) := ∑ i : Fin n, ((m-(observed Ω {i}).card).choose l : ℝ)
  have hl : l ≤ m := Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg m) ha)
  have cp : 0 < C := by unfold C; exact_mod_cast (Nat.choose_pos hl)
  have wp : 0 < W := imp_width_pos m ha hd hu
  have paid : n*(C*(2*δ)*W) ≤ C*(18*δ)*cost w + W*(C*(δ*n)) := by
    calc
      _ = ∑ Ω, w Ω * (n*(C*(2*δ)*W)) := by rw [← sum_mul,hw.2,one_mul]
      _ ≤ ∑ Ω, w Ω * (C*(18*δ)*Ω.card + W*D Ω) :=
        sum_le_sum fun Ω _ => mul_le_mul_of_nonneg_left
          (high_charge hm ha ham hd hu Ω) (hw.1 Ω)
      _ = C*(18*δ)*cost w + W*(∑ Ω, w Ω * D Ω) := by
        rw [cost,mul_sum,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun Ω _ => by ring
      _ ≤ _ := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (imp_hyper_total hm hmn ha hw ok) wp.le)
  change n * W / 18 ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < C*δ by positivity)
  linarith only [paid]

/-- All aspect ratios and all incoherence parameters, including α ≥ m. -/
theorem imp_high_lower (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hd : 0 < δ) (hu : δ ≤ 1/10) (f : BlindFeasible .joint n m 1 α δ b) :
    n * impWidth m α δ / 18 ≤ b := by
  rcases le_total α (m:ℝ) with ham | ham
  · obtain ⟨_,w,hw,_,hb,ok⟩ := f
    exact (high_small_alpha hm hmn ha ham hd hu hw ok).trans hb
  have low := imp_low_lower hm hmn ha (by linarith : δ ≤ 1) f
  rw [min_eq_right ham] at low
  have ap := zero_lt_one.trans_le ha
  have mp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have cap : impWidth m α δ ≤ 2*m := by
    refine (imp_width_cap m α δ).trans ?_
    linarith only [mp,show 0 ≤ (m:ℝ)*(1/α) by positivity]
  linarith only [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) n),low,
    mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (n:ℝ)*m),
    show 0 ≤ (n:ℝ)*m by positivity]

end
end MatrixCompletion.Nonadaptive
