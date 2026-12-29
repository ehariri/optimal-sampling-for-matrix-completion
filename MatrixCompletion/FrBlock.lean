import MatrixCompletion.FrBlockCount
import MatrixCompletion.FrBlockRisk
import MatrixCompletion.FrBlockScalar

/-! # The two incidence lower bounds for fixed-size masks under strict slack -/

namespace MatrixCompletion.Nonadaptive
noncomputable section

variable {n m r : ℕ} {α δ b : ℝ}

/-- A common mask size must pay both for one incident edge per active row
and for the disjoint pairs forced by simultaneous row and column coverage. -/
theorem fr_block_lower (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (_hd : 0 ≤ δ) (hu : δ < 1)
    (big : 2*((r:ℝ)*n) < (n:ℝ)*min (α*r) (m:ℝ))
    (f : BlindFeasible .fixed n m r α δ b) :
    (1-δ)^((1:ℝ)/r)*((n:ℝ)*min (α*r) (m:ℝ)) ≤ 256*b ∧
    Real.sqrt ((1-δ)^((1:ℝ)/r)*((m:ℝ)*min (α*r) (n:ℝ))*((n:ℝ)*min (α*r) (m:ℝ))) ≤
      256*b := by
  have rp : 0 < r := by omega
  have hm := rp.trans_le hrm
  have hn := hm.trans_le hmn
  have hp := zero_lt_one.trans ha
  have hq := (sub_pos.mpr hu).le
  have large : 2*(r:ℝ) < min (α*r) (m:ℝ) := by
    apply (mul_lt_mul_iff_right₀ (show (0:ℝ)<n by positivity)).mp
    linarith only [big]
  have large' := large.trans_le (min_le_min_left (α*r) (Nat.cast_le.mpr hmn : (m:ℝ) ≤ n))
  obtain ⟨a,pa,fitA,slackA,sizeA⟩ := FrBlock.size_choice hr large'
  obtain ⟨c,pc,fitC,slackC,sizeC⟩ := FrBlock.size_choice hr large
  obtain ⟨S⟩ := FrBlock.exists_of_fit fitA
  obtain ⟨T⟩ := FrBlock.exists_of_fit fitC
  obtain ⟨k,w,hw,hk,bd,ok⟩ := f
  change Fixed w k at hk
  rw [fixed_cost hw hk] at bd
  have cover (U : FrBlock n r a) (V : FrBlock m r c) :=
    U.coverage V (by omega) (by omega) hp.le slackA slackC ok
  have mono := mul_le_mul_of_nonneg_left bd (by norm_num : (0:ℝ) ≤ 256)
  constructor
  · have inc := S.incidence T hn hm hw hk cover
      (fun U V _ h => U.choices_one V h)
    have step := FrBlock.root rp hq (by positivity) inc
    rw [pow_one] at step
    exact (FrBlock.linear hn hm pa (Nat.cast_nonneg k) (by positivity) sizeC step).trans mono
  · have inc := S.incidence T hn hm hw hk cover
      (fun U V _ h => U.choices_two V h)
    have step := FrBlock.root rp hq (by positivity) inc
    exact (FrBlock.quadratic hn hm pa pc (by positivity) (Nat.cast_nonneg k)
      (by positivity) (by positivity) sizeA sizeC step).trans mono

end
end MatrixCompletion.Nonadaptive
