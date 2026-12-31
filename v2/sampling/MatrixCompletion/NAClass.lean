import MatrixCompletion.NAProfile
import MatrixCompletion.NASuccBase
import MatrixCompletion.NAPivot

/-! # Leverage-only nonadaptive sampling experiments

A budget must work for every realizable pair of scores. The number of draws
in a successive or fixed-size experiment is common to all profiles. For
a random mask the cost bound holds in expectation separately at each profile.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax

inductive Model
  | bernoulli
  | successive
  | joint
  | fixed
  | deterministic
  deriving DecidableEq, Repr

variable {n m r k : ℕ} {δ b : ℝ} {w : Weight n m}

/-- Structural restrictions on the mask. The law is chosen before seeing data. -/
def Allowed (d : Model) (k : ℕ) (w : Weight n m) : Prop :=
  match d with
  | .bernoulli => Independent w
  | .successive => Successive w k
  | .joint => True
  | .fixed => Fixed w k
  | .deterministic => ∃ T, w = point T

/-- Quantifying over profiles and then choosing a law and decision rule is
equivalent to choosing a function of the profile. Only the input matrix
and its SVD are quantified after the choice in Solves. -/
def Feasible (d : Model) (n m r : ℕ) (δ b : ℝ) : Prop :=
  ∃ k : ℕ, ∀ z : Scores n m, Realized r z →
    ∃ w : Weight n m, IsLaw w ∧ Allowed d k w ∧ cost w ≤ b ∧ Solves r δ z w

def budget (d : Model) (n m r : ℕ) (δ : ℝ) : ℝ :=
  sInf {b | Feasible d n m r δ b}

/-- All five mask models. Independent draws with replacement, which charge
repetitions even at full rank, are treated in NAConfidence. -/
def rate (d : Model) (n m r : ℕ) (δ : ℝ) : ℝ :=
  if r = 1 then n else
    match d with
    | .bernoulli | .successive => entryRate n m r δ
    | .joint | .fixed => jointRate n m r δ
    | .deterministic => ↑(n*m)

theorem point_allowed (d : Model) (hn : 0 < n) (hm : 0 < m)
    (T : Sample n m) : Allowed d T.card (point T) := by
  cases d with
  | bernoulli => exact point_independent T
  | successive => exact point_successive hn hm T
  | joint => trivial
  | fixed =>
    intro Ω h
    by_cases e : Ω = T
    · rw [e]
    · simp [point,e] at h
  | deterministic => exact ⟨T,rfl⟩

theorem full_feasible (d : Model) (hn : 0 < n) (hm : 0 < m) (r : ℕ)
    (hd : 0 ≤ δ) : Feasible d n m r δ ↑(n*m) := by
  let T := (univ : Sample n m)
  refine ⟨T.card,fun z _ => ⟨point T,point_law _,point_allowed d hn hm T,
    ?_,full_solves r hd z⟩⟩
  simp [T,point_cost,Entry]

/-- At rank one a cross has a profile-independent size, even when some
leverage scores vanish. -/
theorem one_feasible (d : Model) (hm : 0 < m) (hmn : m ≤ n)
    (hd : 0 ≤ δ) : Feasible d n m 1 δ (2*n) := by
  refine ⟨n+m-1,?_⟩
  intro z hz
  obtain ⟨T,card,ok⟩ := pivot_mask z hz
  have he : T.card = n+m-1 := by omega
  refine ⟨point T,point_law _,he ▸ point_allowed d (hm.trans_le hmn) hm T,?_,
    rank_solves (point_law _) ?_⟩
  · rw [point_cost]
    exact_mod_cast (show T.card ≤ 2*n by omega)
  · intro X S hs
    rw [chance_point,if_pos (ok X S hs)]
    exact sub_le_self _ hd

theorem dimRate_one (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ ≤ 1/10) : 1 ≤ dimRate n m r δ := by
  have h : (2:ℝ) ≤ (n:ℝ)+m := by exact_mod_cast (show 2 ≤ n+m by omega)
  have h' : (4:ℝ) ≤ ((n:ℝ)+m)/δ := (le_div_iff₀ hd).mpr (by linarith)
  have l := Real.log_le_log (by norm_num : (0:ℝ)<4) h'
  rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at l
  exact one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ r*n from Nat.mul_pos hr (by omega)))
    (by linarith [Real.log_two_gt_d9])

theorem jointRate_one (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ ≤ 1/10) : 1 ≤ jointRate n m r δ := by
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h' : (4:ℝ) ≤ (r:ℝ)/δ := (le_div_iff₀ hd).mpr (by linarith)
  have l := Real.log_le_log (by norm_num : (0:ℝ)<4) h'
  rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at l
  exact le_min (by exact_mod_cast (show 1 ≤ n*m from Nat.mul_pos (by omega) (by omega)))
    (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast (show 1 ≤ r*n from Nat.mul_pos hr (by omega)))
      (by linarith [Real.log_two_gt_d9]))

end
end MatrixCompletion.Nonadaptive
