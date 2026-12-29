import MatrixCompletion.BorShort
import MatrixCompletion.BorFiber

/-! # Factorial obstruction from the least positive Borel count -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r d : ℕ} {δ b : ℝ}

theorem bor_short_fallback (dp : 0 < d) (ok : BorFeasible n m r δ b) :
    BorShort n m r (d-1) (1-δ-b^d/d.factorial) := by
  intro z hz
  obtain ⟨w,hw,ind,bd,β,fin,f,p,hp,mass,law,A,good⟩ := ok z hz
  obtain ⟨π,hπ,hu,rfl⟩ := independent_iff.mp ind
  rw [bern_cost] at bd
  have tail : chance (bern π) (fun Ω => d ≤ Ω.card) ≤ b^d/d.factorial := by
    have fac : (0:ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
    exact (le_div_iff₀ fac).mpr ((bern_factorial π hπ hu d).trans
      (pow_le_pow_left₀ (sum_nonneg fun i _ => hπ i) bd d))
  rw [law] at tail
  refine ⟨β,fin,f,p,hp,mass,A,fun X S hs => sub_le_iff_le_add.mpr ?_⟩
  refine (good X S hs).trans (le_trans ?_ (add_le_add le_rfl tail))
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : d ≤ (f t).card
  · rw [if_neg (show ¬ (f t).card ≤ d-1 by omega),if_pos ht,zero_add]
    exact mul_le_of_le_one_right (hp t) ((A t).le_one _ _)
  rw [if_pos (show (f t).card ≤ d-1 by omega),if_neg ht,add_zero]

theorem BorFirst.factorial (h : BorFirst n m r d) (dp : 0 < d) (dm : d ≤ n*m)
    (hd : 0 ≤ δ) (ok : BorFeasible n m r δ b) : (1-δ) * d.factorial ≤ b^d := by
  have fac : (0:ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  rw [← le_div_iff₀ fac]
  by_contra! lt
  have f := (bor_short_fallback dp ok).fixed (show d-1 ≤ n*m by omega)
  by_cases hb : 0 ≤ b
  · have u : 1-δ-b^d/d.factorial ≤ 1 :=
      (sub_le_self _ (div_nonneg (pow_nonneg hb d) fac.le)).trans (sub_le_self _ hd)
    exact (Nat.sub_lt dp one_pos).not_ge (h.2 ⟨_,sub_pos.mpr lt,u,f⟩)
  have hfull : BorShort n m r 0 1 := by
    intro z hz
    exact (hb (bor_nonneg hz ok)).elim
  exact dp.not_ge (h.2 ⟨1,one_pos,le_rfl,hfull.fixed (Nat.zero_le _)⟩)

end
end MatrixCompletion.Nonadaptive
