import MatrixCompletion.BorShort

/-! # Independent inclusion by guessing a short record -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r d : ℕ} {δ b : ℝ}

theorem BorShort.bernoulli {q t : ℝ} (h : BorShort n m r d q)
    (lo : 0 ≤ t) (hi : t ≤ 1) (gain : 1-δ ≤ t^d * (1-t)^(n*m) * q) :
    BorFeasible n m r δ ((n:ℝ)*m*t) := by
  intro z hz
  obtain ⟨β,fin,f,p,hp,mass,A,ok⟩ := h z hz
  let w := bern (fun _ : Entry n m => t)
  have hw : IsLaw w := bern_law _ (fun _ => lo) (fun _ => hi)
  refine ⟨w,hw,bern_independent _ (fun _ => lo) (fun _ => hi),
    by simp [w,bern_cost,Entry],β × Sample n m,inferInstance,Prod.snd,
    fun v => p v.1 * w v.2,fun v => mul_nonneg (hp _) (hw.1 _),?_,?_,
    fun v => A v.1,?_⟩
  · rw [Fintype.sum_prod_type]
    simp [← mul_sum,hw.2,mass]
  · intro E
    rw [Fintype.sum_prod_type]
    simp only [chance,← mul_ite_zero,← mul_sum,← sum_mul,mass,one_mul]
  intro X S hs
  have nn := sub_nonneg.mpr hi
  refine gain.trans ((mul_le_mul_of_nonneg_left (ok X S hs) (by positivity :
    0 ≤ t^d * (1-t)^(n*m))).trans ?_)
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun u _ => ?_
  have pos (Ω) : 0 ≤ p u * w Ω * (A u).success Ω X :=
    mul_nonneg (mul_nonneg (hp u) (hw.1 Ω)) ((A u).nonneg Ω X)
  refine le_trans ?_ (single_le_sum (fun Ω _ => pos Ω) (mem_univ (f u)))
  by_cases size : (f u).card ≤ d
  · rw [if_pos size,← mul_assoc,mul_comm _ (p u)]
    apply mul_le_mul_of_nonneg_right _ ((A u).nonneg _ _)
    apply mul_le_mul_of_nonneg_left _ (hp u)
    simp only [w,bern,prod_const]
    exact mul_le_mul (pow_le_pow_of_le_one lo hi size)
      (pow_le_pow_of_le_one nn (sub_le_self _ lo) (by simpa [Entry] using card_le_univ (f u)ᶜ))
      (by positivity) (by positivity)
  rw [if_neg size,mul_zero]
  exact pos _

end
end MatrixCompletion.Nonadaptive
