import MatrixCompletion.DeltaList
import MatrixCompletion.DeltaOneUpper

/-! # A single Bernoulli pivot at rank one

The decoder can guess from the list for a single observed pivot. Thinning
that pivot to the required probability preserves independent inclusion.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax MeasureTheory
variable {n m r : ℕ} {δ ε q : ℝ} {z : Scores n m}

/-- A mixture of an empty mask and a singleton mask is an independent
inclusion law, with one potentially nonzero inclusion probability. -/
private theorem pivot_mixture (e : Entry n m) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ok : Solves r ε z (point {e})) (he : 1 - q + q * ε = δ) :
    ∃ w : Weight n m, IsLaw w ∧ Independent w ∧ cost w = q ∧ Solves r δ z w := by
  let w : Weight n m := fun Ω => (1-q) * point ∅ Ω + q * point {e} Ω
  have hq0 : 0 ≤ 1-q := sub_nonneg.mpr hq'
  have mix (E : Sample n m → Prop) : chance w E =
      (1-q) * chance (point ∅) E + q * chance (point {e}) E := by
    unfold chance
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun Ω _ => ?_
    by_cases h : E Ω <;> simp only [w,h,if_true,if_false,mul_zero,add_zero]
  refine ⟨w,?_,?_,?_,?_⟩
  · refine ⟨fun Ω => add_nonneg (mul_nonneg hq0 ((point_law _).1 Ω))
      (mul_nonneg hq ((point_law _).1 Ω)),?_⟩
    unfold w
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, (point_law _).2, (point_law _).2]
    ring
  · refine ⟨fun x => if x = e then 1-q else 1, ?_, ?_, ?_⟩
    · intro x
      by_cases h : x = e <;> simp [h,hq']
    · intro x
      by_cases h : x = e <;> simp [h,hq]
    intro B
    rw [mix, chance_point, chance_point]
    by_cases h : e ∈ B
    · rw [prod_eq_single_of_mem e h (by intro x _ hx; exact if_neg hx)]
      simp [h]
    · rw [prod_eq_one (by
        intro x hx
        exact if_neg (show x ≠ e from fun he => h (he ▸ hx)))]
      simp [h]
  · have costw : cost w =
        (1-q)*cost (point (∅ : Sample n m)) + q*cost (point {e}) := by
      simp only [cost,w,add_mul,mul_assoc,sum_add_distrib,mul_sum]
    simp [costw,point_cost]
  obtain ⟨β,fin,f,p,hp,mass,law,A,hA⟩ := ok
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
    rw [mix,chance_point,law,Fintype.sum_option,mul_sum]
    simp only [f',p',Option.elim_none,Option.elim_some,mul_ite,mul_zero,mul_one]
  · intro X S hs
    unfold rectRecordRisk
    rw [Fintype.sum_option, ← he]
    apply add_le_add
    · exact mul_le_of_le_one_right hq0 (sub_le_self _ measureReal_nonneg)
    · have bound := mul_le_mul_of_nonneg_left (hA X S hs) hq
      simpa only [rectRecordRisk,f',p',A',Option.elim_some,mul_assoc,mul_sum] using bound

/-- For success at most the reciprocal of the one-pivot list size,
sample that pivot with probability equal to the required success times
the list size. This probability is also the expected cost. -/
theorem one_bern_small (hm : 0 < m) (hmn : m ≤ n) (hu : δ < 1)
    (tiny : (2:ℝ)^(n+m-1) * (1-δ) ≤ 2) :
    Feasible .bernoulli n m 1 δ ((2:ℝ)^(n+m-1) * (1-δ) / 2) := by
  let B : ℕ := 2^(n+m-1-1)
  let q : ℝ := 2^(n+m-1) * (1-δ) / 2
  have hB : 0 < B := by unfold B; positivity
  have hq : 0 ≤ q := by
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu.le)) (by norm_num)
  have hq' : q ≤ 1 := (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by simpa using tiny)
  have hqB : q = B * (1-δ) := by
    have hpow : (2:ℝ)^(n+m-1) = (B : ℝ)*2 := by
      unfold B
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ, show n+m-1-1+1 = n+m-1 by omega]
    unfold q
    rw [hpow]
    ring
  have eq : 1 - q + q * (1 - 1/(B:ℝ)) = δ := by
    rw [hqB]
    field_simp
    ring
  refine ⟨1,fun z hz => ?_⟩
  obtain ⟨Ω,card,cover⟩ := one_list (k:=1) hm hmn one_pos (by omega) hz
  obtain ⟨e,rfl⟩ := card_eq_one.mp card
  have h : Solves 1 (1 - 1/(B:ℝ)) z (point {e}) :=
    list_solves {e} hB (by linarith) cover
  obtain ⟨w,hw,hi,hc,hs⟩ := pivot_mixture e hq hq' h eq
  exact ⟨w,hw,hi,hc.le,hs⟩

end
end MatrixCompletion.Nonadaptive
