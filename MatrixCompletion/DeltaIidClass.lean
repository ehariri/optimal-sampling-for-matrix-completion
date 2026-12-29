import MatrixCompletion.DeltaCouponRate
import MatrixCompletion.DeltaOneIidUpper
import MatrixCompletion.DeltaOneIidLower

/-! # Rank-one minimax complexity under iid sampling at every success level -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage

variable {n m : ℕ} {δ : ℝ}

/-- At rank one, the optimal iid budget tracks the missing-sign rate
throughout the open confidence range. -/
theorem one_iid_all (hm : 0 < m) (hmn : m ≤ n) (hn : 1 < n)
    (hd : 0 < δ) (hu : δ < 1) :
    oneDrawRate (n+m-1) δ / 16 ≤ iidMinimax n m 1 δ ∧
    iidMinimax n m 1 δ ≤ 2 * oneDrawRate (n+m-1) δ := by
  let R := oneDrawRate (n+m-1) δ
  let k := ⌈R⌉₊
  have one : 1 ≤ R := le_max_left _ _
  obtain ⟨kp,hq⟩ := oneDrawRate_upper (show 0 < n+m-1 by omega) hd hu
    (k:=k) (Nat.le_ceil _)
  have good : (k:ℝ) ∈ iidBudgets n m 1 δ := one_iid_plan hm hmn kp hq
  have low : ∀ b ∈ iidBudgets n m 1 δ, R/16 ≤ b := by
    rintro _ ⟨j,rfl,P,A,h⟩
    obtain ⟨bits,miss⟩ := one_iid_lower hm hmn (k:=j) (δ:=δ) ⟨j,rfl,P,A,h⟩
    have bound : R ≤ 16*(j:ℝ) := oneDrawRate_lower hm hmn hn hd hu bits miss
    linarith only [bound]
  have ub : (k:ℝ) ≤ 2*R :=
    (Nat.ceil_lt_add_one (zero_le_one.trans one)).le.trans (by linarith only [one])
  exact ⟨le_csInf ⟨_,good⟩ low, (csInf_le ⟨_,fun _ hb => low _ hb⟩ good).trans ub⟩

/-- For one entry, one draw identifies the scale exactly. Without any draw
no positive success probability can be guaranteed uniformly in the scale. -/
theorem one_iid_singleton (hd : 0 < δ) (hu : δ < 1) : iidMinimax 1 1 1 δ = 1 := by
  have low : ∀ b ∈ iidBudgets 1 1 1 δ, 1 ≤ b := by
    rintro _ ⟨k,rfl,P,A,h⟩
    have pos : k ≠ 0 := by
      intro hk
      have bound := one_iid_count one_pos le_rfl P A h
      rw [bitSuccess,if_pos hk] at bound
      exact (sub_pos.mpr hu).not_ge bound
    exact_mod_cast (show 1 ≤ k by omega)
  have good : (1:ℝ) ∈ iidBudgets 1 1 1 δ := by
    let P := productPlan (n:=1) (m:=1) one_pos one_pos 1
    refine ⟨1,by norm_num,P,nuclearDecoder 1 1 1,fun X S => (error_le _ _).trans ?_⟩
    have full (x : Fin 1 → Entry 1 1) : univ.image x = univ := by
      apply eq_univ_of_forall
      exact fun e => mem_image.mpr ⟨0,mem_univ _,Subsingleton.elim _ e⟩
    simp only [full, if_pos (uniqueRecovery_univ X), iid_total 1 _ (P (scores S)).mass,
      sub_self]
    exact hd.le
  exact le_antisymm (csInf_le ⟨1,low⟩ good) (le_csInf ⟨1,good⟩ low)

end
end MatrixCompletion.Nonadaptive
