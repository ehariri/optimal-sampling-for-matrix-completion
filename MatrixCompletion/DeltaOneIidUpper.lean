import MatrixCompletion.DeltaList
import MatrixCompletion.DeltaCoupon
import MatrixCompletion.DeltaOneUpper
import MatrixCompletion.NAConfidence

/-! # Rank-one recovery from independent draws on a positive cross

A nonempty sample from the cross determines the scale. The decoder
guesses uniformly from a list indexed by signs at the missed positions.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax MeasureTheory
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m k : ℕ} {δ : ℝ} {z : Scores n m}

private theorem fewer_coupons {a h : ℕ} (pos : 0 < a) (le : a ≤ h) (k : ℕ) :
    Real.exp (-(Real.log 2) * h * Real.exp (-(k:ℝ)/h)) ≤
    Real.exp (-(Real.log 2) * a * Real.exp (-(k:ℝ)/a)) := by
  have size : (a:ℝ) ≤ h := by exact_mod_cast le
  rw [Real.exp_le_exp, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr (Real.log_nonneg (by norm_num)))
  refine mul_le_mul size (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  rw [neg_div,neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) size)

open private listLaw listLaw_mass from MatrixCompletion.DeltaList in
private theorem iid_cross_lists (hk : 0 < k)
    (hq : 1-δ ≤ Real.exp (-(Real.log 2) * (↑(n+m-1 : ℕ):ℝ) *
      Real.exp (-(k:ℝ)/(↑(n+m-1 : ℕ):ℝ))))
    (T : Sample n m) (pos : 0 < T.card) (size : T.card ≤ n+m-1)
    (lists : ∀ Ω : Sample n m, Ω ⊆ T → Ω ≠ ∅ → ∀ Y : Mat n m,
      ∃ L : Finset (Mat n m), L.card ≤ 2^(T \ Ω).card ∧
        ∀ X : Mat n m, ∀ S : CompactSVD X 1, scores S = z → sampleProj Ω X = Y → X ∈ L) :
    ∃ (p : Law n m) (A : RectDecoder (Fin k → Entry n m) n m),
      ∀ X : Mat n m, ∀ S : CompactSVD X 1, scores S = z →
        rectRecordRisk univ (fun x => univ.image x) (fun x => ∏ t, p.prob (x t)) A X ≤ δ := by
  let p : Law n m :=
    { prob := fun e => if e ∈ T then 1 / (T.card : ℝ) else 0
      nonneg := fun e => by split <;> positivity
      mass := by
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
        field_simp }
  have gain := coupon_gain T p pos (fun e he => by simp [p,he]) k
  let w (x : Fin k → Entry n m) := ∏ t, p.prob (x t)
  have lists' (x : Fin k → Entry n m) (Y : Mat n m) :
      ∃ L : Finset (Mat n m), L.card ≤ 2^(T \ univ.image x).card ∧
        (w x ≠ 0 → ∀ X : Mat n m, ∀ S : CompactSVD X 1,
          scores S = z → sampleProj (univ.image x) X = Y → X ∈ L) := by
    by_cases he : w x = 0
    · exact ⟨∅,Nat.zero_le _,fun ne => (ne he).elim⟩
    have sub : univ.image x ⊆ T := by
      intro e h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      by_contra bad
      exact he (prod_eq_zero hi (by simp [p,bad]))
    have ne : univ.image x ≠ ∅ := nonempty_iff_ne_empty.mp
      ⟨x ⟨0,hk⟩,mem_image_of_mem _ (mem_univ _)⟩
    obtain ⟨L,card,ok⟩ := lists _ sub ne Y
    exact ⟨L,card,fun _ => ok⟩
  choose L card mem using lists'
  refine ⟨p,fun x Y => listLaw (L x Y),?_⟩
  intro X S hz
  have success := hq.trans ((fewer_coupons pos size k).trans gain)
  have total : ∑ x, w x = 1 := iid_total k p.prob p.mass
  refine le_trans ?_ (sub_le_comm.mp success)
  conv_rhs => lhs; rw [← total]
  rw [← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  change w x * (1 - (listLaw (L x (sampleProj (univ.image x) X)) :
    Measure (Mat n m)).real {X}) ≤ w x - w x * _
  by_cases he : w x = 0
  · simp [he]
  let Y := sampleProj (univ.image x) X
  have hx : X ∈ L x Y := mem x Y he X S hz rfl
  have lp : (0:ℝ) < (L x Y).card := by
    exact_mod_cast card_pos.mpr (show (L x Y).Nonempty from ⟨X,hx⟩)
  rw [listLaw_mass hx, mul_sub, mul_one]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ w x from prod_nonneg fun _ _ => p.nonneg _)
  apply div_le_div_of_nonneg_left zero_le_one lp
  exact_mod_cast card x Y

/-- One common iid law for each pair of scores achieves the coupon bound
at every positive number of draws. -/
theorem one_iid_plan (hm : 0 < m) (hmn : m ≤ n) (hk : 0 < k)
    (hq : 1-δ ≤ Real.exp (-(Real.log 2) * (↑(n+m-1 : ℕ):ℝ) *
      Real.exp (-(k:ℝ)/(↑(n+m-1 : ℕ):ℝ)))) :
    (k:ℝ) ∈ iidBudgets n m 1 δ := by
  have profile (z : Scores n m) :
      ∃ (p : Law n m) (A : RectDecoder (Fin k → Entry n m) n m),
        ∀ X : Mat n m, ∀ S : CompactSVD X 1, scores S = z →
          rectRecordRisk univ (fun x => univ.image x) (fun x => ∏ t, p.prob (x t)) A X ≤ δ := by
    by_cases hz : Realized 1 z
    · obtain ⟨T,pos,size,lists⟩ := one_positive_list hz
      exact iid_cross_lists hk hq T pos size lists
    · exact ⟨productPlan (hm.trans_le hmn) hm 1 z,nuclearDecoder n m k z,
        fun X S eq => (hz ⟨X,S,eq⟩).elim⟩
  choose P A ok using profile
  exact ⟨k,rfl,P,A,fun X S => ok _ X S rfl⟩

end
end MatrixCompletion.Nonadaptive
