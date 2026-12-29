import MatrixCompletion.HigherEntryTall
import MatrixCompletion.GridFloor

/-! # Higher-rank converses for entrywise designs

The sign family and the positive projection floor give a bound for all
success probabilities. When the squared negative log-success is at most
the longer dimension, or the negative log-success exceeds nr, this implies
the full entrywise lower bound with nr inside the logarithm. A separate
symmetric-core argument gives the full rate whenever n ≤ 2r. The tall grid
covers the remaining range, yielding the unrestricted theorem at the end.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section

variable {n m r : ℕ} {δ : ℝ}

theorem higher_entry_floor (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) :
    EntryFloor n m r := fun _ _ hc bd => projection_floor_eight hr hrm hmn hc bd

/-- Dimension-logarithm bounds from the first family of disjoint supports.
The iid draw count includes repetitions. The two other budgets count entries. -/
theorem higher_entry_sign_lower (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ < 1) :
    higherSignRate n r δ / 2^30 ≤ iidMinimax n m r δ ∧
    min ((n:ℝ)*m) (higherSignRate n r δ) / 2^30 ≤ budget .successive n m r δ ∧
    (-Real.log (1-δ) ≤ (r:ℝ)*n →
      min ((n:ℝ)*m) (higherSignRate n r δ) / 2^30 ≤ budget .bernoulli n m r δ) :=
  entry_budgets_of_floor (higher_entry_floor hr hrm hmn) hr hrm hmn hd hu

/-- In these ranges the same proof gives the full entrywise scale. -/
theorem higher_entry_lower (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ < 1)
    (range : (-Real.log (1-δ))^2 ≤ n ∨ (r:ℝ)*n ≤ -Real.log (1-δ)) :
    higherEntryRate n r δ / (3*2^30) ≤ iidMinimax n m r δ ∧
    min ((n:ℝ)*m) (higherEntryRate n r δ) / (3*2^30) ≤ budget .successive n m r δ ∧
    (-Real.log (1-δ) ≤ (r:ℝ)*n →
      min ((n:ℝ)*m) (higherEntryRate n r δ) / (3*2^30) ≤ budget .bernoulli n m r δ) := by
  have cmp := higher_rate_compare (by omega : 0 < r) (hrm.trans hmn) hd hu range
  have cap : min ((n:ℝ)*m) (higherEntryRate n r δ) ≤ 3 * min ((n:ℝ)*m) (higherSignRate n r δ) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
    exact min_le_min (le_mul_of_one_le_left (by positivity) (by norm_num)) cmp
  obtain ⟨iid,succ,bern⟩ := higher_entry_sign_lower hr hrm hmn hd hu
  exact ⟨by linarith only [cmp,iid],by linarith only [cap,succ],
    fun h => by linarith only [cap,bern h]⟩
/-- A binary symmetric core supplies the full iid logarithm in the dense-rank
regime. The cost of a distinct-entry design is already capped at twice nr. -/
theorem higher_entry_dense (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ < 1) (dense : n ≤ 2*r) :
    higherEntryRate n r δ / (3*2^30) ≤ iidMinimax n m r δ ∧
    min ((n:ℝ)*m) (higherEntryRate n r δ) / (3*2^30) ≤ budget .successive n m r δ ∧
    (-Real.log (1-δ) ≤ (r:ℝ)*n →
      min ((n:ℝ)*m) (higherEntryRate n r δ) / (3*2^30) ≤ budget .bernoulli n m r δ) := by
  have cmp : (n:ℝ)*m ≤ 3 * higherSignRate n r δ := by
    have le : (m:ℝ) ≤ 2*r := by exact_mod_cast hmn.trans dense
    have sign : (r:ℝ)*n ≤ higherSignRate n r δ :=
      le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (le_max_left _ _))
    linarith only [sign,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n),
      show 0 ≤ (r:ℝ)*n by positivity]
  have cap : min ((n:ℝ)*m) (higherEntryRate n r δ) ≤ 3 * min ((n:ℝ)*m) (higherSignRate n r δ) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
    exact (min_le_left _ _).trans (le_min (le_mul_of_one_le_left (by positivity) (by norm_num)) cmp)
  have iid := higher_iid_core_budget (higher_entry_floor hr hrm hmn) hr hrm hmn hd hu dense
  have nn : 0 ≤ higherEntryRate n r δ := by unfold higherEntryRate; positivity
  obtain ⟨_,succ,bern⟩ := higher_entry_sign_lower hr hrm hmn hd hu
  exact ⟨by linarith only [nn,iid],by linarith only [cap,succ],
    fun h => by linarith only [cap,bern h]⟩
/-- Lower bounds for all success probabilities for both fixed-count
entry experiments. For independent inclusions the same capped rate is
necessary throughout the range where the negative log-success is at most nr. -/
theorem higher_entry_all (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ < 1) :
    higherEntryRate n r δ / 2^40 ≤ iidMinimax n m r δ ∧
    min ((n:ℝ)*m) (higherEntryRate n r δ) / 2^40 ≤ budget .successive n m r δ ∧
    (-Real.log (1-δ) ≤ (r:ℝ)*n →
      min ((n:ℝ)*m) (higherEntryRate n r δ) / 2^40 ≤ budget .bernoulli n m r δ) := by
  by_cases range : n ≤ 2*r ∨ (-Real.log (1-δ))^2 ≤ n ∨ (r:ℝ)*n ≤ -Real.log (1-δ)
  · have earlier := range.elim (higher_entry_dense hr hrm hmn hd hu)
      (higher_entry_lower hr hrm hmn hd hu)
    have nn : 0 ≤ higherEntryRate n r δ := by unfold higherEntryRate; positivity
    have cap : 0 ≤ min ((n:ℝ)*m) (higherEntryRate n r δ) := le_min (by positivity) nn
    have cmp : (3*2^30:ℝ) ≤ 2^40 := by norm_num
    exact ⟨(div_le_div_of_nonneg_left nn (by positivity) cmp).trans earlier.1,
      (div_le_div_of_nonneg_left cap (by positivity) cmp).trans earlier.2.1,
      fun h => (div_le_div_of_nonneg_left cap (by positivity) cmp).trans (earlier.2.2 h)⟩
  push_neg at range
  obtain ⟨tall,mid,cap⟩ := range
  have low : 1/10 ≤ δ := by
    by_contra! small
    have bound : (1-δ)⁻¹ ≤ 2 := (inv_le_comm₀ (sub_pos.mpr hu) (by norm_num)).mpr
      (by norm_num; linarith only [small])
    have le : -Real.log (1-δ) ≤ 1 := by
      linarith only [bound,Real.one_sub_inv_le_log_of_pos (sub_pos.mpr hu)]
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith only [mid,n1,pow_le_pow_left₀ (higher_loss_pos hd hu).le le 2]
  obtain ⟨iid,succ,bern⟩ := Tall.budgets (higher_entry_floor hr hrm hmn)
    hr hrm hmn tall.le low hu cap.le
  exact ⟨iid,succ,fun _ => bern⟩

end
end MatrixCompletion.Nonadaptive
