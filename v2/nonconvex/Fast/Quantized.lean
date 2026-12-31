import Fast.Gaussian
import Mathlib.MeasureTheory.Function.Floor

/-!
# Finite precision for a Gaussian starting block

Each draw is rounded down on the n⁻⁶¹ grid. Entries outside the retained
range are replaced by zero. The integer grid lies between −n⁸⁰ and n⁸⁰
and can be searched by comparisons. On the stronger starting event
the squared Frobenius perturbation is at most n⁻¹²⁰. The projected lower
bound and norm bound needed by the deterministic sketch thus continue
to hold, with the same per-step failure probability.
-/

open scoped InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Numerics Fast.Gaussian MeasureTheory
noncomputable section
namespace Fast.Quantized

variable {n r : ℕ}

def encode (n : ℕ) (x : ℝ) : ℤ :=
  if |x| ≤ (n : ℝ)^19 then ⌊x * (n : ℝ)^61⌋ else 0

def decode (n : ℕ) (i : ℤ) : ℝ := (i : ℝ) / (n : ℝ)^61

def rounded (g : Draw n r) : Draw n r := fun j i => decode n (encode n (g j i))

theorem code_bound (n : ℕ) (x : ℝ) :
    -(n : ℤ)^80 ≤ encode n x ∧ encode n x ≤ (n : ℤ)^80 := by
  unfold encode
  split_ifs with h
  · have hb : |x * (n:ℝ)^61| ≤ (n:ℝ)^80 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (n:ℝ)^61 by positivity)]
      exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)
    constructor
    · exact Int.le_floor.mpr (by exact_mod_cast (abs_le.mp hb).1)
    · exact_mod_cast (Int.floor_le _).trans (abs_le.mp hb).2
  · exact ⟨neg_nonpos.mpr (by positivity), by positivity⟩

theorem encode_measurable (n : ℕ) : Measurable (encode n) := by
  unfold encode
  exact Measurable.ite (measurableSet_le measurable_id.abs measurable_const)
    ((measurable_id'.mul_const ((n:ℝ)^61)).floor) measurable_const

theorem round_error (hn : 2 ≤ n) {x : ℝ} (hx : |x| ≤ (n : ℝ)^19) :
    |x - decode n (encode n x)| ≤ 1/(n : ℝ)^61 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h : 0 < (n:ℝ)^61 := by positivity
  rw [encode, if_pos hx, decode, abs_of_nonneg (sub_nonneg.mpr
    ((div_le_iff₀ h).mpr (Int.floor_le _))), sub_div' h.ne']
  exact div_le_div_of_nonneg_right (by linarith [Int.lt_floor_add_one (x * (n:ℝ)^61)]) h.le

theorem entry_bound (g : Draw n r) (j : Fin r) (i : Fin n) :
    |g j i| ≤ ‖block g‖ := by
  let x : Row r := EuclideanSpace.single j 1
  have he : block g x = col (g j) := by
    rw [block_apply, Finset.sum_eq_single j]
    · simp [x, EuclideanSpace.single_apply]
    · intro l _ hl
      simp [x, EuclideanSpace.single_apply, hl]
    · simp
  have hx : ‖x‖ = 1 := by simp [x]
  have h := (block g).le_opNorm x
  rw [hx, mul_one, he] at h
  exact (row_value (col (g j)) i).trans h

theorem block_sub (g h : Draw n r) : block (g-h) = block g - block h := by
  apply ContinuousLinearMap.ext
  intro x
  have hcol (j : Fin r) : col ((g-h) j) = col (g j) - col (h j) := rfl
  simp only [sub_apply, block_apply, hcol, smul_sub, Finset.sum_sub_distrib]

theorem squared_error (hn : 2 ≤ n) (hr : r ≤ n) (g : Draw n r)
    (h : ‖block g‖ ≤ (n:ℝ)^19) :
    energy (g - rounded g) ≤ (1/(n:ℝ)^60)^2 := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc
    _ ≤ ∑ _ : Fin r, ∑ _ : Fin n, (1/(n:ℝ)^61)^2 := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
      have he := round_error hn ((entry_bound g j i).trans h)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) he _
    _ = r * ((n:ℝ) * (1/(n:ℝ)^61)^2) := by simp
    _ ≤ n * ((n:ℝ) * (1/(n:ℝ)^61)^2) := by gcongr
    _ = _ := by field_simp

/-- A genuine operator-norm and projected singular-value criterion on
the unrounded matrix. -/
def Strong (V : Block n r) (g : Draw n r) : Prop :=
  ‖block g‖ ≤ (n:ℝ)^19 ∧
    ∀ x : Row r, (1/(n:ℝ)^29) * ‖x‖ ≤ ‖((V†).comp (block g)) x‖

theorem Strong.good {V : Block n r} {g : Draw n r}
    (h : Strong V g) (hn : 2 ≤ n) (hr : r ≤ n) (hV : Ortho V) : Good V (rounded g) := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n:ℝ) := by linarith
  have h0 : 0 < (n:ℝ) := by linarith
  have herr : ‖block g - block (rounded g)‖ ≤ 1/(n:ℝ)^60 := by
    rw [← block_sub]
    exact block_norm_le _ (by positivity) (squared_error hn hr g h.1)
  have he : 1/(n:ℝ)^60 ≤ 1/(n:ℝ)^30 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide))
  constructor
  · refine (norm_le_norm_add_norm_sub _ _).trans ((add_le_add h.1 herr).trans ?_)
    have hi : 1/(n:ℝ)^60 ≤ (n:ℝ)^19 :=
      (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ h1)).trans
        ((by norm_num : (1:ℝ)/1 ≤ 1).trans (one_le_pow₀ h1))
    rw [show (n:ℝ)^20 = n * (n:ℝ)^19 by ring]
    linarith only [hi,mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ (n:ℝ)^19)]
  · intro x
    let A := (V†).comp (block g)
    let B := (V†).comp (block (rounded g))
    have hAB : ‖A-B‖ ≤ 1/(n:ℝ)^30 := by
      unfold A B
      rw [← comp_sub]
      exact (left_bound hV.dual _).trans (herr.trans he)
    have hb := (A-B).le_of_opNorm_le hAB x
    rw [sub_apply] at hb
    have hs : 2 * (1/(n:ℝ)^30) ≤ 1/(n:ℝ)^29 := by
      field_simp
      exact hn'
    have hx : (1/(n:ℝ)^29) * ‖x‖ ≤ ‖A x‖ := h.2 x
    change _ ≤ ‖B x‖
    linarith only [hx,hb,norm_le_norm_sub_add (A x) (B x),
      mul_le_mul_of_nonneg_right hs (norm_nonneg x)]

theorem block_bound (hn : 2 ≤ n) (hr : r ≤ n) :
    (law n r).real {g | (n:ℝ)^19 < ‖block g‖} ≤ 1/(n:ℝ)^36 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun g => show 0 ≤ energy g from
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (energy_integrable (n := n) (r := r)) ((n:ℝ)^38)
  rw [expected_energy] at he
  refine (measureReal_mono (s₂ := {g | (n:ℝ)^38 ≤ energy g}) ?_).trans ?_
  · intro g hg
    change (n : ℝ)^38 ≤ energy g
    exact le_of_not_gt fun h => not_le_of_gt hg
      (block_norm_le _ (by positivity) (h.le.trans_eq (by ring)))
  apply le_of_mul_le_mul_left _ (pow_pos hn' 38)
  exact he.trans ((mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ n by exact_mod_cast hr)
    hn'.le).trans_eq (by field_simp))

theorem budget (hn : 2 ≤ n) (hr : r ≤ n) :
    1 / (n:ℝ)^36 + r * (2 * (Real.sqrt r * (1 / (n:ℝ)^29))) ≤ 1 / (n:ℝ)^20 := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n:ℝ) := by linarith
  have h0 : 0 < (n:ℝ) := by linarith
  have hr' : (r:ℝ) ≤ n := by exact_mod_cast hr
  have hs : Real.sqrt r ≤ n := Real.sqrt_le_iff.mpr ⟨h0.le, hr'.trans (by nlinarith)⟩
  have h36 : 1 / (n:ℝ)^36 ≤ 1 / (n:ℝ)^27 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide))
  have h7 : (3 : ℝ) ≤ (n:ℝ)^7 :=
    (show (3:ℝ) ≤ (2:ℝ)^7 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hn' _)
  calc
    _ ≤ 1 / (n:ℝ)^27 + n * (2 * ((n:ℝ) * (1 / (n:ℝ)^29))) := by gcongr
    _ = 3 / (n:ℝ)^27 := by field_simp; ring
    _ ≤ (n:ℝ)^7 / (n:ℝ)^27 := by gcongr
    _ = _ := by field_simp

theorem stronger_failure (hn : 2 ≤ n) (hr : r ≤ n) (V : Block n r) (hV : Ortho V) :
    (law n r).real {g | ¬Strong V g} ≤ 1/(n:ℝ)^20 := by
  simp only [Strong, not_and_or, not_forall, not_le, Set.setOf_or]
  exact (measureReal_union_le _ _).trans ((add_le_add (block_bound hn hr)
    (minimum_tail V hV (by positivity))).trans (budget hn hr))

theorem rounded_failure (hn : 2 ≤ n) (hr : r ≤ n) (V : Block n r) (hV : Ortho V) :
    (law n r).real {g | ¬Good V (rounded g)} ≤ 1/(n:ℝ)^20 := by
  refine (measureReal_mono ?_).trans (stronger_failure hn hr V hV)
  exact fun _ hg hs => hg (hs.good hn hr hV)

end Fast.Quantized
