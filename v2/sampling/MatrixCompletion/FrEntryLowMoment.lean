import MatrixCompletion.NACharacterization
import MatrixCompletion.NASuccBase

/-! # Exponential bounds for independent and successive observations

A successive sample may contain all of its k heaviest positions. Charge
these positions in full and bound each remaining draw by its conditional
density relative to the tail. The bound also permits a zero tail.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage SuccessiveDraw
variable {n m k : ℕ} {v : Weight n m} {b : ℝ}

def FrMoment (v : Weight n m) (b : ℝ) : Prop :=
  ∃ a : Entry n m → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) ≤ 2*b ∧
    ∀ f : Entry n m → ℝ, (∀ i, 0 ≤ f i) →
      (∑ T, v T * Real.exp (∑ i ∈ T, f i)) ≤ Real.exp (∑ i, a i * (Real.exp (f i) - 1))

theorem independent_moment (hi : Independent v) (costv : cost v ≤ b) : FrMoment v b := by
  obtain ⟨p,lo,upper,rfl⟩ := independent_iff.mp hi
  rw [bern_cost] at costv
  refine ⟨p,lo,by linarith only [costv,sum_nonneg (s:=univ) fun i _ => lo i],fun f _ => ?_⟩
  have eq : (∑ Ω, bern p Ω * Real.exp (∑ i ∈ Ω, f i)) =
      ∏ i, (p i * Real.exp (f i) + (1-p i)) := by
    rw [Fintype.prod_add (fun i => p i * Real.exp (f i)) (fun i => 1-p i)]
    refine sum_congr rfl fun Ω _ => ?_
    rw [bern,prod_mul_distrib,Real.exp_sum]
    ring
  rw [eq,Real.exp_sum]
  refine prod_le_prod (fun i _ => add_nonneg (mul_nonneg (lo i) (Real.exp_pos _).le)
    (sub_nonneg.mpr (upper i))) fun i _ => ?_
  linarith only [Real.add_one_le_exp (p i * (Real.exp (f i)-1))]

namespace FrTail

private theorem heavy (p : Law n m) (hk : k ≤ (active p).card) :
    ∃ J : Sample n m, J.card = k ∧ ∀ S : Sample n m, S.card ≤ k →
      ∑ i ∈ Jᶜ, p.prob i ≤ ∑ i ∈ active p \ S, p.prob i := by
  have broad := hk.trans (card_le_univ (active p))
  have avail : k ≤ (univ : Sample n m).card := by rwa [card_univ]
  obtain ⟨K,_,_,size⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) avail
  obtain ⟨J,hJ,top⟩ := exists_max_image (univ.powersetCard k)
    (fun U => ∑ i ∈ U, p.prob i) ⟨K,mem_powersetCard.mpr ⟨subset_univ _,size⟩⟩
  refine ⟨J,(mem_powersetCard.mp hJ).2,fun S hs => ?_⟩
  obtain ⟨U,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ S) hs avail
  have cmp : ∑ i ∈ S, p.prob i ≤ ∑ i ∈ J, p.prob i :=
    (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => p.nonneg i)).trans
      (top U (mem_powersetCard.mpr ⟨subset_univ _,sz⟩))
  have z : (∑ i ∈ Sᶜ, p.prob i) = ∑ i ∈ active p \ S, p.prob i := by
    symm
    refine sum_subset (fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2) (fun i hi out => ?_)
    exact le_antisymm (le_of_not_gt fun a => out (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,a⟩,mem_compl.mp hi⟩)) (p.nonneg i)
  rw [← z]
  linarith only [cmp,sum_add_sum_compl J p.prob,sum_add_sum_compl S p.prob]

private theorem one_step (p : Law n m) (T J : Sample n m)
    (W : ℝ) (den : ∑ i ∈ Jᶜ, p.prob i = W) (le : W ≤ ∑ i ∈ T, p.prob i)
    (g : Entry n m → ℝ) (ng : ∀ i, 0 ≤ g i) (zero : ∀ i ∈ J, g i = 0) :
    ∑ i ∈ T, p.prob i * Real.exp (g i) ≤
      (∑ i ∈ T, p.prob i) * Real.exp (∑ i ∈ Jᶜ, p.prob i / W * (Real.exp (g i)-1)) := by
  let L := ∑ i ∈ Jᶜ, p.prob i / W * (Real.exp (g i)-1)
  have wp : 0 ≤ W := den ▸ sum_nonneg fun _ _ => p.nonneg _
  have lp : 0 ≤ L := sum_nonneg fun i _ => mul_nonneg (div_nonneg (p.nonneg i) wp)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (ng i)))
  have eq : ∑ i, p.prob i * (Real.exp (g i)-1) = W * L := by
    rw [← sum_add_sum_compl J,sum_eq_zero (s:=J) (fun i hi => by simp [zero i hi]),
      zero_add,show L = _ from rfl,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    by_cases h : W = 0
    · have small : p.prob i ≤ W :=
        (single_le_sum (fun j _ => p.nonneg j) hi).trans_eq den
      rw [show p.prob i = 0 by linarith [p.nonneg i],h,zero_mul,zero_mul]
    rw [← mul_assoc,mul_div_cancel₀ _ h]
  have sum := sum_le_sum_of_subset_of_nonneg (f:=fun i => p.prob i * (Real.exp (g i)-1))
    (subset_univ T) (fun i _ _ => mul_nonneg (p.nonneg i)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (ng i))))
  rw [eq] at sum
  simp only [mul_sub,mul_one,sum_sub_distrib] at sum
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp L)
    (sum_nonneg (s:=T) fun i _ => p.nonneg i)
  linarith only [e,sum,mul_le_mul_of_nonneg_right le lp]

private theorem iterate_bound (p : Law n m) (hk : k ≤ (active p).card)
    (g : Entry n m → ℝ) (L : ℝ)
    (step : ∀ S : Sample n m, S.card ≤ k →
      ∑ i ∈ active p \ S, p.prob i * Real.exp (g i) ≤
        (∑ i ∈ active p \ S, p.prob i) * Real.exp L)
    (j : ℕ) (S : Sample n m) (hs : S.card + j ≤ k) :
    ∑ T, fill p j S T * Real.exp (∑ i ∈ T, g i) ≤
      Real.exp (j*L + ∑ i ∈ S, g i) := by
  induction j generalizing S with
  | zero => simp [fill,point]
  | succ j ih =>
    have positive := remaining_pos p S (by omega)
    simp only [fill,div_mul_eq_mul_div,← sum_div]
    rw [div_le_iff₀ positive]
    simp_rw [sum_mul]
    rw [sum_comm]
    have next (i) (hi : i ∈ active p \ S) :
        ∑ T, p.prob i * fill p j (insert i S) T * Real.exp (∑ a ∈ T, g a) ≤
        p.prob i * Real.exp (g i) * Real.exp (j*L + ∑ a ∈ S, g a) := by
      have fresh := (mem_sdiff.mp hi).2
      have lower := ih (insert i S) (by rw [card_insert_of_notMem fresh]; omega)
      simp only [mul_assoc,← mul_sum]
      rw [← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (p.nonneg i)
      rwa [sum_insert fresh,add_left_comm] at lower
    refine (sum_le_sum next).trans ?_
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (step S (by omega)) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← Real.exp_add,mul_comm,Nat.cast_succ]
    congr 2
    ring

end FrTail

/-- Domination by unit mass at the k heaviest entries plus k times the
tail distribution. A zero tail contributes zero to the bound. -/
theorem successive_moment (hs : Successive v k) (kb : (k:ℝ) ≤ b) : FrMoment v b := by
  obtain ⟨p,hk,rfl⟩ := hs
  obtain ⟨J,sz,cap⟩ := FrTail.heavy p hk
  let W := ∑ i ∈ Jᶜ, p.prob i
  let a (i) := if i ∈ J then (1:ℝ) else k*(p.prob i / W)
  have wp : 0 ≤ W := sum_nonneg fun _ _ => p.nonneg _
  have jp (i) (hi : i ∈ J) : a i = 1 := if_pos hi
  have tp (i) (hi : i ∈ Jᶜ) : a i = k*(p.prob i / W) := if_neg (mem_compl.mp hi)
  refine ⟨a,fun i => ite_nonneg zero_le_one
    (mul_nonneg (Nat.cast_nonneg k) (div_nonneg (p.nonneg _) wp)),?_,fun f hf => ?_⟩
  · rw [← sum_add_sum_compl J,sum_congr rfl jp,sum_const,sz,nsmul_eq_mul,mul_one,
      sum_congr rfl tp,← mul_sum,← sum_div]
    change (k:ℝ) + k*(W/W) ≤ _
    have one : W/W ≤ 1 := by
      rcases wp.eq_or_lt with h|h
      · simp [← h]
      exact (div_self h.ne').le
    linarith only [kb,mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) k) one]
  let g (i) := if i ∈ J then (0:ℝ) else f i
  let L := ∑ i ∈ Jᶜ, p.prob i / W * (Real.exp (g i)-1)
  have nn (i) : 0 ≤ g i := ite_nonneg le_rfl (hf i)
  have z (i) (hi : i ∈ J) : g i = 0 := if_pos hi
  have bound := FrTail.iterate_bound p hk g L (fun S small =>
    FrTail.one_step p _ J W rfl (cap S small) g nn z) k ∅ (by simp)
  rw [sum_empty,add_zero] at bound
  have law := fill_law p k ∅ (by simpa [active] using hk)
  have major (T : Sample n m) : ∑ i ∈ T, f i ≤ (∑ i ∈ J, f i) + ∑ i ∈ T, g i := by
    have small : ∑ i ∈ T, (f i - g i) ≤ ∑ i, (f i - g i) := by
      exact sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _ => by
        unfold g
        split <;> simp [hf])
    rw [sum_sub_distrib,← sum_add_sum_compl J] at small
    have c : (∑ i ∈ Jᶜ, (f i - g i)) = 0 :=
      sum_eq_zero fun i hi => by simp [g,mem_compl.mp hi]
    rw [c,add_zero,sum_congr (s₂:=J) rfl (fun i hi => show f i - g i = f i by
      rw [z i hi,sub_zero])] at small
    exact sub_le_iff_le_add.mp small

  calc
    _ ≤ Real.exp (∑ i ∈ J, f i) *
        ∑ T, fill p k ∅ T * Real.exp (∑ i ∈ T, g i) := by
      rw [mul_sum]
      refine sum_le_sum fun T _ => ?_
      rw [mul_left_comm,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (major T)) (law.1 T)
    _ ≤ Real.exp (∑ i ∈ J, f i) * Real.exp (k*L) :=
      mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add,Real.exp_le_exp,← sum_add_sum_compl J (fun i => a i * _)]
      apply add_le_add
      · refine sum_le_sum fun i hi => ?_
        rw [jp i hi,one_mul]
        exact le_sub_iff_add_le.mpr (Real.add_one_le_exp _)
      · unfold L
        rw [mul_sum]
        refine sum_le_sum fun i hi => le_of_eq ?_
        rw [tp i hi,mul_assoc,show g i = f i from if_neg (mem_compl.mp hi)]

end
end MatrixCompletion.Nonadaptive

