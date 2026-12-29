import MatrixCompletion.NAConverseBase
import MatrixCompletion.NAIndependent
import MatrixCompletion.NAJoint
import MatrixCompletion.NASuccessive

/-! # Necessary budgets for every nonadaptive mask model -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
variable {n m r : ℕ} {δ b : ℝ} {w : Weight n m}

theorem joint_necessary (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ ≤ 1/10) (hw : IsLaw w)
    (ok : Solves r δ (flat n m r) w) :
    jointRate n m r δ / 2^12 < cost w := by
  have rp : 0 < r := by omega
  obtain ⟨F⟩ := geometry rp hrm hmn
  have hm := rp.trans_le hrm
  have hn := hm.trans_le hmn
  have one := jointRate_one rp hrm hmn hd hu
  by_contra! low
  exact averaged_obstruction (T := jointRate n m r δ / 2^10)
    (fun σ => hitsAll (F.family σ).cells) hd (by linarith) hw (by linarith)
    (fun σ => ok.flat_hits hn hm (F.family σ))
    (fun Ω small => joint_hit_bound hr hrm hmn F Ω hd hu small)

/-- A single flat profile suffices for all five converses. -/
theorem mask_lower (d : Model) (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ ≤ 1/10) (feas : Feasible d n m r δ b) :
    rate d n m r δ / 2^20 ≤ b := by
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  obtain ⟨F⟩ := geometry hr hrm hmn
  obtain ⟨k,f⟩ := feas
  obtain ⟨w,hw,law,bnd,ok⟩ := f _ (flat_realized hn hm (F.family (Equiv.refl _)))
  have row := row_cost hr hrm hmn hw ok
  have mincost : (4/5:ℝ)*n ≤ cost w :=
    (mul_le_mul_of_nonneg_right (by linarith only [hu]) (Nat.cast_nonneg n)).trans row
  by_cases one : r = 1
  · simp only [rate,if_pos one]
    linarith only [mincost,bnd,Nat.cast_nonneg (α:=ℝ) n]
  have two : 2 ≤ r := by omega
  have pos : 1 ≤ cost w := by
    have h : (2:ℝ) ≤ n := by exact_mod_cast (two.trans (hrm.trans hmn))
    linarith only [h,mincost]
  by_contra! small
  cases d with
  | bernoulli =>
    simp only [rate,if_neg one] at small
    obtain ⟨σ,bad,_⟩ := independent_hit (b:=b) two hrm hmn hd hu hw law
      (by linarith only [bnd,pos]) (by linarith only [small]) F
    linarith only [bad,ok.flat_hits hn hm (F.family σ),hd]
  | successive =>
    simp only [rate,if_neg one] at small
    have h : Successive w k := law
    have eq := fixed_cost hw h.fixed
    obtain ⟨v,hv,hi,cc,cmp⟩ := successive_comparison h
    obtain ⟨σ,_,extra⟩ := independent_hit two hrm hmn hd hu hv hi cc
      (by linarith only [eq,bnd,small]) F
    have bad := extra (by linarith only [eq,pos])
    have transfer := cmp (hitsAll (F.family σ).cells)
      (fun _ _ sub => hitsAll_increasing _ _ _ sub)
    rw [neg_mul] at transfer
    linarith only [transfer,bad,ok.flat_hits hn hm (F.family σ),hd]
  | deterministic =>
    simp only [rate,if_neg one] at small
    obtain ⟨T,rfl⟩ := (show ∃ T, w = point T from law)
    rw [point_cost] at bnd pos
    have low : 8 * T.card ≤ n*m := by
      exact_mod_cast (show (8:ℝ) * T.card ≤ ↑(n*m) by linarith only [pos,bnd,small])
    obtain ⟨σ,miss⟩ := deterministic_miss two hrm hmn F T low
    have hit := ok.flat_hits hn hm (F.family σ)
    rw [chance_point,if_neg miss] at hit
    linarith only [hit,hu]
  | joint | fixed =>
    simp only [rate,if_neg one] at small
    linarith only [joint_necessary two hrm hmn hd hu hw ok,small,bnd,pos]

end
end MatrixCompletion.Nonadaptive
