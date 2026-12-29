import MatrixCompletion.FrCover
import MatrixCompletion.HigherImpDet
import MatrixCompletion.NAEnvelopeIID
import MatrixCompletion.CutIID

/-! # Positive success at a fixed count and certainty for distinct masks -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage
variable {n m r k : ℕ} {α δ b : ℝ} {W : Weight n m}

theorem fr_cover_fixed (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α)
    (hu : δ < 1) (ok : HiddenSolves r α δ W) (fk : Fixed W k) : n*r ≤ k := by
  have bound := fr_cover_floor hr hrm hmn ha ok
  by_contra! small
  have empty : chance W (fun Ω => n*r ≤ Ω.card) = 0 := by
    refine sum_eq_zero fun Ω _ => ?_
    split_ifs with h
    · by_contra nz
      exact small.not_ge (h.trans_eq (fk Ω nz))
    · exact rfl
  exact (sub_pos.mpr hu).not_ge (bound.trans_eq empty)

/-- Every supported mask must meet the deterministic lower bound when
recovery is certain. -/
theorem fr_cover_zero (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α)
    (hw : IsLaw W) (ok : HiddenSolves r α 0 W) (Ω : Sample n m) (nz : W Ω ≠ 0) :
    n * (m - ⌈(m:ℝ)/(α*r)⌉₊ + 1) ≤ Ω.card := by
  have rp : 0 < r := by omega
  by_contra! small
  obtain ⟨i,j,V,g,lev,supp⟩ := HigherImpDet.isolate rp hrm ha.le Ω small
  have h : 1-0 ≤ chance W (fun T => T ≠ Ω) := by
    refine FrCover.necessary rp (hrm.trans hmn) ha ok V g lev _ ?_
    intro T ht
    obtain rfl := not_not.mp ht
    refine ⟨Matrix.single i j 1,?_,?_⟩
    · intro e
      simpa using congrFun (congrFun e i) j
    rintro ⟨a,b⟩ hab
    by_cases eq : a = i
    · subst a
      rw [Matrix.single_mul_apply_same,one_mul,Matrix.transpose_apply,supp _ hab]
    exact Matrix.single_mul_apply_of_ne _ _ _ _ _ eq _
  have missing : chance W (fun T => T ≠ Ω) = 1 - W Ω := by
    trans ∑ T ∈ univ.filter (fun T => T ≠ Ω), W T
    · rw [chance,sum_filter]
      exact sum_congr rfl fun T _ => by by_cases h : T = Ω <;> simp [h]
    suffices univ.filter (fun T => T ≠ Ω) = univ.erase Ω by
      rw [this,sum_erase_eq_sub (mem_univ Ω),hw.2]
    ext
    simp
  rw [missing] at h
  exact (lt_of_le_of_ne (hw.1 Ω) nz.symm).not_ge (by linarith only [h])

theorem fr_mask_zero (d : Model) (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) :
    (↑(n*m):ℝ)/2 < (↑(n * (m - ⌈(m:ℝ)/(α*r)⌉₊ + 1)) : ℝ) ∧
    (↑(n * (m - ⌈(m:ℝ)/(α*r)⌉₊ + 1)) : ℝ) ≤ blindBudget d n m r α 0 ∧
    blindBudget d n m r α 0 ≤ envelopeBudget d n m r α 0 ∧
    envelopeBudget d n m r α 0 ≤ ↑(n*m) := by
  have rp : 0 < r := by omega
  have hm := rp.trans_le hrm
  have hn := hm.trans_le hmn
  have link {x : ℝ} (f : EnvelopeFeasible d n m r α 0 x) :
      BlindFeasible d n m r α 0 x := f.hidden rp hrm hmn ha.le
  let L := (↑(n * (m - ⌈(m:ℝ)/(α*r)⌉₊ + 1)) : ℝ)
  have low (x : ℝ) (ok : BlindFeasible d n m r α 0 x) : L ≤ x := by
    obtain ⟨k,w,hw,_,bound,solve⟩ := ok
    refine le_trans ?_ bound
    calc
      L = ∑ Ω, w Ω * L := by rw [← sum_mul, hw.2, one_mul]
      _ ≤ cost w := by
        refine sum_le_sum fun Ω _ => ?_
        by_cases h : w Ω = 0
        · simp [h]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
          (fr_cover_zero hr hrm hmn ha hw solve Ω h)) (hw.1 Ω)
  have full : EnvelopeFeasible d n m r α 0 (↑(n*m)) := by
    refine ⟨(univ : Sample n m).card, fun _ _ _ _ _ =>
      ⟨point univ, point_law _, point_allowed d hn hm _, by simp [point_cost,Entry],
        envelope_nuclear_solves (point_law _) ?_⟩⟩
    intro X _ _ _
    rw [chance_point,if_pos (uniqueRecovery_univ X),sub_zero]
  have lb : BddBelow {x | BlindFeasible d n m r α 0 x} := ⟨L,fun x h => low x h⟩
  have lb' : BddBelow {x | EnvelopeFeasible d n m r α 0 x} := ⟨L,fun x h => low x (link h)⟩
  exact ⟨(higher_imp_det hr hrm hmn ha le_rfl zero_lt_one).1,
    le_csInf ⟨_,link full⟩ low, le_csInf ⟨_,full⟩ (fun _ h => csInf_le lb (link h)),
    csInf_le lb' full⟩


open private iid_cut_mask from MatrixCompletion.CutIID in
/-- Any finite iid record has a positive chance of observing at most a
single entry, so certainty is impossible at rank at least two. -/
theorem fr_iid_zero (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α) :
    ¬ HiddenIIDFeasible n m r α 0 b := by
  rintro ⟨k,rfl,p,A,h⟩
  obtain ⟨w,_,avg⟩ := iid_cut_mask p k
  have law (E : Sample n m → Prop) : chance w E = ∑ x : Fin k → Entry n m,
      if E (univ.image x) then ∏ j, p.prob (x j) else 0 := by
    simpa only [chance,mul_ite,mul_one,mul_zero] using avg (fun Ω => if E Ω then 1 else 0)
  have ok : HiddenSolves r α 0 w := ⟨_,inferInstance,fun x => univ.image x,
    fun x => ∏ j, p.prob (x j),fun _ => prod_nonneg fun _ _ => p.nonneg _,
    iid_total k _ p.mass,law,A,h⟩
  have needed := fr_cover_floor hr hrm hmn ha ok
  rw [law,sub_zero] at needed
  obtain ⟨e,_,en⟩ := exists_ne_zero_of_sum_ne_zero (p.mass.trans_ne one_ne_zero)
  have ep := lt_of_le_of_ne (p.nonneg e) en.symm
  let x : Fin k → Entry n m := fun _ => e
  have sm : (univ.image x).card ≤ 1 := card_le_one.mpr fun a ha b hb => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    rfl
  have gap : (univ.image x).card < n*r :=
    sm.trans_lt (lt_of_lt_of_le (by decide : 1 < 2*2) (Nat.mul_le_mul (by omega) hr))
  apply needed.not_gt
  refine lt_of_lt_of_eq (sum_lt_sum ?_ ⟨x, mem_univ _,?_⟩) (iid_total k p.prob p.mass)
  · intro y _
    split_ifs
    · exact le_rfl
    · exact prod_nonneg fun _ _ => p.nonneg _
  · rw [if_neg gap.not_ge]
    exact prod_pos fun _ _ => ep

end
end MatrixCompletion.Nonadaptive

