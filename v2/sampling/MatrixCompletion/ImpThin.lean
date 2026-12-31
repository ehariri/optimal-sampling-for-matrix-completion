import MatrixCompletion.NAEnvelope

/-! # Thinning joint sampling laws under score overestimates

With probability q run the original experiment, retaining its full record.
Otherwise observe nothing and use an arbitrary decoder. This scales the
expected cost by q and preserves at least q times the original success.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax MeasureTheory
variable {n m r : ℕ} {α δ b B : ℝ}

theorem imp_envelope_mix {ε q : ℝ} (h : EnvelopeFeasible .joint n m r α ε b)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (eq : 1-q+q*ε = δ) (hb : q*b ≤ B) :
    EnvelopeFeasible .joint n m r α δ B := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,fun u z su sz hz => ?_⟩
  obtain ⟨w,hw,_,costw,β,fin,f,p,hp,mass,law,A,ok⟩ := h u z su sz hz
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
    exact (mul_le_mul_of_nonneg_left costw hq).trans hb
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
  · intro X S left right
    unfold rectRecordRisk
    rw [Fintype.sum_option, ← eq]
    apply add_le_add
    · exact mul_le_of_le_one_right hq0 (sub_le_self _ measureReal_nonneg)
    · have bound := mul_le_mul_of_nonneg_left (ok X S left right) hq
      simpa only [rectRecordRisk,f',p',A',Option.elim_some,mul_assoc,mul_sum] using bound

private theorem rank_one_rate (n m : ℕ) (ha : 1 ≤ α) :
    hiddenRate n m 1 α (1/10) ≤ 4 * ((n:ℝ)*min α (m:ℝ)) := by
  have log : Real.log 10 ≤ 4 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 10) (by norm_num : (10:ℝ) ≤ 2^4)
    rw [Real.log_pow,Nat.cast_ofNat] at h
    linarith only [h,Real.log_two_lt_d9]
  have hp := zero_le_one.trans ha
  norm_num [hiddenRate]
  rcases le_total α (m:ℝ) with h|h
  · rw [min_eq_left h]
    right
    linarith only [mul_le_mul_of_nonneg_left log (by positivity : 0 ≤ α*n)]
  · rw [min_eq_right h]
    left
    linarith only [show 0 ≤ (n:ℝ)*m by positivity]

/-- Diluting a constant-confidence law achieves a cost proportional to the
desired success probability, uniformly over all compatible envelopes. -/
theorem imp_low_upper (hm : 0 < m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hd : 1/10 ≤ δ) (hu : δ ≤ 1) :
    EnvelopeFeasible .joint n m 1 α δ (256 * ((1-δ)*(n:ℝ)*min α (m:ℝ))) := by
  have hq := sub_nonneg.mpr hu
  apply imp_envelope_mix (q:=(1-δ)/(9/10))
    (envelope_joint_upper one_pos hm hmn ha (by norm_num : (0:ℝ) < 1/10) le_rfl)
  · exact div_nonneg hq (by norm_num)
  · exact (div_le_iff₀ (by norm_num : (0:ℝ) < 9/10)).mpr (by linarith)
  · ring
  · have hp := zero_le_one.trans ha
    have cost := mul_le_mul_of_nonneg_left (rank_one_rate n m ha) hq
    have nn : 0 ≤ (1-δ)*(n:ℝ)*min α (m:ℝ) := by positivity
    linarith only [cost,nn]

end
end MatrixCompletion.Nonadaptive
