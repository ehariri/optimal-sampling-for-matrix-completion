import MatrixCompletion.HigherEntryTransfer
import MatrixCompletion.NASuccIID

/-! # Successive sampling inherits every achievable iid success guarantee -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax SuccessiveDraw
variable {n m r k : ℕ} {δ : ℝ}

private theorem padded_support (p : Law n m) (T : Sample n m) (sub : active p ⊆ T)
    (k : ℕ) (E : Sample n m → Prop) (inc : Monotone E) :
    (∑ x : Fin k → Entry n m, if E (univ.image x) then ∏ i, p.prob (x i) else 0) ≤
      chance (point T) E := by
  rw [chance_point]
  by_cases ok : E T
  · rw [if_pos ok]
    refine le_trans ?_ (iid_total k _ p.mass).le
    refine sum_le_sum fun x _ => ?_
    split
    · exact le_rfl
    · exact prod_nonneg fun _ _ => p.nonneg _
  rw [if_neg ok]
  apply le_of_eq
  refine sum_eq_zero fun x _ => ?_
  split_ifs with yes
  · by_contra nz
    apply ok
    apply inc _ yes
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have ne : p.prob (x i) ≠ 0 := fun h => nz (prod_eq_zero hi h)
    exact sub (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (p.nonneg _) ne.symm⟩)
  rfl

/-- Either draw k distinct support elements or reveal the entire support,
padded to the common count. The resulting law dominates every increasing
event of the iid observation set, even for laws with zeros. -/
theorem successive_dominates_iid (hn : 0 < n) (hm : 0 < m) (p : Law n m) (k : ℕ) :
    ∃ v : Weight n m, Successive v (min k (n*m)) ∧
      ∀ E : Sample n m → Prop, Monotone E →
        (∑ x : Fin k → Entry n m, if E (univ.image x) then ∏ i, p.prob (x i) else 0) ≤
          chance v E := by
  have size : (active p).card ≤ n*m := by simpa [Entry] using card_le_univ (active p)
  by_cases hk : k ≤ (active p).card
  · rw [min_eq_left (hk.trans size)]
    exact ⟨_,successive_exists p k hk,iid_le_successive p k hk⟩
  have hi : min k (n*m) ≤ (univ : Sample n m).card := by simp [Entry]
  obtain ⟨T,sub,_,eq⟩ := exists_subsuperset_card_eq (subset_univ (active p))
    (le_min (le_of_not_ge hk) size) hi
  refine ⟨point T,?_,padded_support p T sub k⟩
  rw [← eq]
  exact point_successive hn hm _

/-- At arbitrary rank, error and iid draw count, a successive plan with
the capped count achieves the same success guarantee. The original rule
may depend on all repetitions and their order. -/
theorem higher_iid_successive (hn : 0 < n) (hm : 0 < m)
    (ok : (k:ℝ) ∈ iidBudgets n m r δ) :
    Feasible .successive n m r δ (↑(min k (n*m)):ℝ) := by
  obtain ⟨j,eq,P,A,good⟩ := ok
  obtain rfl := Nat.cast_injective (R:=ℝ) eq
  refine ⟨min k (n*m),fun z _ => ?_⟩
  obtain ⟨w,_,sol,avg⟩ := iid_record_solves P A good z
  obtain ⟨v,succ,dom⟩ := successive_dominates_iid hn hm (P z) k
  refine ⟨v,succ.isLaw,succ,(fixed_cost succ.isLaw succ.fixed).le,?_⟩
  have cmp (E : Sample n m → Prop) (inc : Monotone E) : chance w E ≤ chance v E + 0 := by
    have h := avg (fun Ω => if E Ω then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at h
    rw [add_zero]
    exact h.le.trans (dom E inc)
  simpa only [add_zero] using sol.entry_transfer succ.isLaw cmp

end
end MatrixCompletion.Nonadaptive
