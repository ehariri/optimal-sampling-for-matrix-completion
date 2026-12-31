import MatrixCompletion.FourSignProjective
import MatrixCompletion.FourCore
import MatrixCompletion.FourProduct
import MatrixCompletion.FourTail

/-! # A nonasymptotic quartic converse and the leading coefficient -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective Topology Filter

theorem four_value_bound {b : ℝ} (hb : 0 ≤ b) :
    bernValue 4 2 2 b ≤ 3/4096*b^4 + b^5/120 := by
  obtain ⟨_,_,k,plan⟩ := (bern_maximum 4 2 2 hb).1
  obtain ⟨sz,prof,_⟩ := four_signs
  obtain ⟨X,hx⟩ := card_pos.mp (show 0 < signTargets.card by rw [sz]; decide)
  obtain ⟨w,law,ind,cst,ok⟩ := plan _ ⟨X,prof X hx⟩
  obtain ⟨p,hp,hu,rfl⟩ := independent_iff.mp ind
  have tail := four_tail_bound law ok
  rw [sub_sub_cancel] at tail
  have prod := four_balanced_product p hp hu
  have fac := bern_factorial p hp hu 5
  norm_num [Nat.factorial] at fac
  rw [bern_cost] at cst
  have nn : 0 ≤ ∑ e, p e := sum_nonneg fun i _ => hp i
  linarith only [tail,prod,fac,pow_le_pow_left₀ nn cst 4,pow_le_pow_left₀ nn cst 5]

/-- If the four-entry test succeeds, the leading coefficient is at most
3/4096. The premise is left explicit. -/
theorem four_lead_bound (d : FirstPositive 4 2 2 4) :
    leadStar 4 2 2 4 ≤ 3/4096 := by
  obtain ⟨j,_,_,first,_,_,_,_,lim,_⟩ :=
    bern_leading (n:=4) (m:=2) (r:=2) (by decide) (by decide) (by decide)
  obtain rfl : j = 4 := IsLeast.unique first d
  have idlim : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have upper : Tendsto (fun b : ℝ => 3/4096+b/120) (𝓝[>] 0) (𝓝 (3/4096)) := by
    simpa using ((idlim.div_const (120:ℝ)).const_add (3/4096))
  refine le_of_tendsto_of_tendsto lim upper ?_
  filter_upwards [show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin] with b hb
  rw [div_le_iff₀ (by positivity)]
  exact (four_value_bound hb.le).trans_eq (by ring)

end
end MatrixCompletion.Nonadaptive.Four
