import MatrixCompletion.DeltaBase
import MatrixCompletion.NAClassification

/-! # Thinning joint sampling laws

With probability q run the original experiment, retaining its full record.
Otherwise observe nothing and use an arbitrary decoder. This scales the
expected cost by q and preserves at least q times the original success.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax MeasureTheory
variable {n m r : ℕ} {δ b : ℝ}

private theorem joint_mix {ε q : ℝ} (h : Feasible .joint n m r ε b)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (eq : 1-q+q*ε = δ) :
    Feasible .joint n m r δ (q*b) := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,fun z hz => ?_⟩
  obtain ⟨w,hw,_,costw,β,fin,f,p,hp,mass,law,A,ok⟩ := h z hz
  let v : Weight n m := fun Ω => (1-q) * point ∅ Ω + q * w Ω
  have hq0 : 0 ≤ 1-q := sub_nonneg.mpr hq'
  have hv : IsLaw v := by
    refine ⟨fun Ω => add_nonneg (mul_nonneg hq0 ((point_law _).1 Ω))
      (mul_nonneg hq (hw.1 Ω)),?_⟩
    unfold v
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, (point_law _).2, hw.2]
    ring
  refine ⟨v,hv,trivial,?_,?_⟩
  · have costv : cost v = (1-q)*cost (point (∅ : Sample n m)) + q*cost w := by
      simp only [cost,v,add_mul,mul_assoc,sum_add_distrib,mul_sum]
    rw [costv,point_cost,card_empty,Nat.cast_zero,mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_left costw hq
  let f' : Option β → Sample n m := fun t => t.elim ∅ f
  let p' : Option β → ℝ := fun t => t.elim (1-q) (fun s => q*p s)
  let A' : RectDecoder (Option β) n m := fun t => t.elim (rankDecoder n m r ∅) A
  refine ⟨Option β,inferInstance,f',p',?_,?_,?_,A',?_⟩
  · rintro (_|s)
    · exact hq0
    · exact mul_nonneg hq (hp s)
  · simp only [Fintype.sum_option,p',Option.elim_none,Option.elim_some,← mul_sum,mass]
    ring
  · intro E
    have mix : chance v E =
        (1-q)*chance (point ∅) E + q*chance w E := by
      unfold chance
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun Ω _ => ?_
      by_cases he : E Ω <;> simp only [v,he,if_true,if_false,mul_zero,add_zero]
    rw [mix,chance_point,law,Fintype.sum_option,mul_sum]
    simp only [f',p',Option.elim_none,Option.elim_some,mul_ite,mul_zero,mul_one]
  · intro X S hs
    unfold rectRecordRisk
    rw [Fintype.sum_option, ← eq]
    apply add_le_add
    · exact mul_le_of_le_one_right hq0 (sub_le_self _ measureReal_nonneg)
    · have bound := mul_le_mul_of_nonneg_left (ok X S hs) hq
      simpa only [rectRecordRisk,f',p',A',Option.elim_some,mul_assoc,mul_sum] using bound

/-- A constant-error joint design yields every weaker confidence guarantee. -/
theorem joint_thin (h : Feasible .joint n m r (1/10) b)
    (hd : 1/10 ≤ δ) (hd' : δ < 1) :
    Feasible .joint n m r δ ((1-δ)/(9/10)*b) := by
  apply joint_mix h
  · exact div_nonneg (sub_nonneg.mpr hd'.le) (by norm_num)
  · exact (div_le_iff₀ (by norm_num : (0:ℝ) < 9/10)).mpr (by linarith)
  · ring

/-- A pivot row and column give certain recovery whenever the cross is observed. -/
theorem one_joint_upper (hm : 0 < m) (hmn : m ≤ n) (hd : 0 < δ) (hd' : δ < 1) :
    Feasible .joint n m 1 δ ((1-δ)*(↑(n+m-1 : ℕ) : ℝ)) := by
  have full : Feasible .joint n m 1 0 (↑(n+m-1 : ℕ) : ℝ) := by
    refine ⟨n+m-1,fun z hz => ?_⟩
    obtain ⟨T,size,ok⟩ := pivot_mask z hz
    have card : T.card = n+m-1 := by omega
    refine ⟨point T,point_law _,card ▸ point_allowed .joint (hm.trans_le hmn) hm T,?_,
      rank_solves (point_law _) ?_⟩
    · rw [point_cost,card]
    · intro X S hs
      rw [chance_point,if_pos (ok X S hs),sub_zero]
  exact joint_mix full (sub_nonneg.mpr hd'.le) (sub_le_self _ hd.le) (by ring)

end
end MatrixCompletion.Nonadaptive
