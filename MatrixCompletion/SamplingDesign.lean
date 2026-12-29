import MatrixCompletion.SamplingOmission
import MatrixCompletion.SamplingFixed

/-! # The probability that a specified entry is unobserved -/

namespace MatrixCompletion.Sampling
noncomputable section
open Finset Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

open private bern_subset from MatrixCompletion.SamplingIID in
theorem bern_miss_one (p : ℝ) (x : α) :
    bernSuccess p (fun s => x ∉ s) = 1-p := by
  have aux (E : Finset α → Prop) : bernSuccess p E =
      ∑ s ∈ univ.filter E, p ^ s.card * (1-p)^(Fintype.card α - s.card) := by
    rw [bernSuccess, sum_filter]
  rw [aux]
  trans ∑ s ∈ (univ.erase x).powerset, p ^ s.card * (1-p)^(Fintype.card α - s.card)
  · apply sum_congr _ (fun _ _ => rfl)
    ext s
    simp [subset_erase]
  rw [bern_subset, card_erase_of_mem (mem_univ x), card_univ,
    Nat.sub_sub_self Fintype.card_pos, pow_one]

theorem fixed_miss_one {m : ℕ} (hm : m ≤ Fintype.card α) (x : α) :
    fixedSuccess m (fun s => x ∉ s) = 1 - (m:ℝ)/Fintype.card α := by
  trans ((powersetCard m (univ.erase x)).card:ℝ) / (Fintype.card α).choose m
  · unfold fixedSuccess
    congr 3
    ext s
    simp [mem_powersetCard, subset_erase, and_comm]
  rw [card_powersetCard, card_erase_of_mem (mem_univ x), card_univ]
  have hN : 0 < Fintype.card α := Fintype.card_pos
  have hn : (0:ℝ) < Fintype.card α := by exact_mod_cast hN
  have hc : (0:ℝ) < (Fintype.card α).choose m := by exact_mod_cast Nat.choose_pos hm
  have he := Nat.choose_mul_succ_eq (Fintype.card α - 1) m
  rw [Nat.sub_add_cancel hN] at he
  have eq := congrArg (Nat.cast : ℕ → ℝ) he
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm] at eq
  field_simp
  linarith

/-- Exactly the three designs under consideration. The iid parameter counts
all draws, including repeated observations of the same position. -/
inductive Design where
  | bernoulli (p : ℝ)
  | fixed (m : ℕ)
  | iid (m : ℕ)

namespace Design

def valid (N : ℕ) : Design → Prop
  | bernoulli p => 0 ≤ p ∧ p ≤ 1
  | fixed m => m ≤ N
  | iid _ => True

def omission (N : ℕ) : Design → ℝ
  | bernoulli p => 1 - p
  | fixed m => 1 - (m : ℝ)/N
  | iid m => (1 - 1/(N:ℝ))^m

def probability (d : Design) (E : Finset α → Prop) : ℝ :=
  match d with
  | bernoulli p => bernSuccess p E
  | fixed m => fixedSuccess m E
  | iid m => iidSuccess m E

/-- The parameter in the unified bounds is a marginal probability, computed
from each design's law. The theorems do not concern arbitrary dependent masks. -/
theorem probability_missing (d : Design) (hd : d.valid (Fintype.card α)) (x : α) :
    d.probability (fun s => x ∉ s) = d.omission (Fintype.card α) := by
  cases d with
  | bernoulli p => exact bern_miss_one p x
  | fixed m => exact fixed_miss_one hd x
  | iid m => exact iid_miss_one m x

end Design
end
end MatrixCompletion.Sampling
