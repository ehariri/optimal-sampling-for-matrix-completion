import MatrixCompletion.LeadExact
import MatrixCompletion.LeadUpper
import MatrixCompletion.LeadInverse

/-! # The leading coefficient of optimal Bernoulli success and its budget inverse -/

namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage Filter Topology
variable {n m r d : ℕ}

/-- The degree-d polynomial controls the optimal success probability at the
first size admitting a positive uniform projection bound. -/
theorem bern_success_limit (hn : 0 < n) (hm : 0 < m) (dp : 0 < d) (dim : d ≤ n*m)
    (large : ∃ c : ℝ, 0 < c ∧ ProjectionBound n m r d c)
    (small : ∀ c : ℝ, 0 < c → ¬ ProjectionBound n m r (d-1) c) :
    Tendsto (fun b => bernValue n m r b / b^d) (𝓝[>] 0) (𝓝 (leadStar n m r d)) := by
  obtain ⟨eta,lo,_⟩ := lead_bounds hn hm dp dim large small
  have hp : 0 < leadStar n m r d := lt_of_lt_of_le (by positivity) lo
  obtain ⟨c,_,ok⟩ := large
  let levels := {u : ℝ | ∃ e : ℝ, 0 < e ∧ LeadTest n m r d e u}
  have ne : levels.Nonempty := ⟨_,1,one_pos,ok.lead hn hm 1⟩
  have bd : BddAbove levels := by
    refine ⟨1 / (d.factorial:ℝ),?_⟩
    rintro u ⟨e,ep,test⟩
    exact test.factorial hn hm dp dim ep small
  have pos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨u,⟨e,ep,test⟩,high⟩ := exists_lt_of_lt_csSup ne (max_lt ha hp)
    obtain ⟨au,up⟩ := max_lt_iff.mp high
    filter_upwards [pos,test.eventual hn hm dp ep up au] with b hb pass
    obtain ⟨q,hq,qu,feas,lt⟩ := pass
    exact lt.trans_le (div_le_div_of_nonneg_right
      ((bern_maximum n m r hb.le).2 ⟨hq,qu,feas⟩) (by positivity))
  · intro a ha
    have lim : Tendsto (fun b : ℝ => leadStar n m r d + 2*b) (𝓝[>] 0)
        (𝓝 (leadStar n m r d)) := by
      have idlim : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using ((idlim.const_mul 2).const_add (leadStar n m r d))
    filter_upwards [pos,lim.eventually_lt_const ha] with b hb lt
    obtain ⟨hq,_,feas⟩ := (bern_maximum n m r hb.le).1
    have high := lead_upper (d:=d) hn hm hb hq feas
    exact lt_of_le_of_lt (sub_le_iff_le_add.mp (le_csSup bd
      ⟨b^(d+1),by positivity,high⟩)) lt

/-- A factorial lower bound on the budget, with no small-success restriction. -/
theorem bern_factorial_budget (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (dp : 0 < d) (dim : d ≤ n*m)
    (small : ∀ c : ℝ, 0 < c → ¬ ProjectionBound n m r (d-1) c)
    {q : ℝ} (hq : 0 ≤ q) (qu : q ≤ 1) :
    ((d.factorial:ℝ)*q)^((1:ℝ)/d) ≤ budget .bernoulli n m r (1-q) := by
  have ok := (bern_minimum hr hrm hmn (sub_nonneg.mpr qu) (sub_le_self _ hq)).1
  obtain ⟨D⟩ := geometry hr hrm hmn
  have hz := flat_realized (hr.trans_le (hrm.trans hmn)) (hr.trans_le hrm)
    (D.family (Equiv.refl _))
  obtain ⟨p,hp,_,cost,_⟩ :=
    (bern_iff_cuts (sub_le_self _ hq)).mp ok _ hz ∅ (by simp [InProfile])
  apply le_of_pow_le_pow_left₀ dp.ne' ((sum_nonneg fun e _ => hp e).trans cost)
  rw [one_div,Real.rpow_inv_natCast_pow (by positivity) dp.ne',mul_comm]
  simpa only [sub_sub_cancel] using bern_power_lower dp dim small ok

/-- At each positive shape and rank, the first fixed size with positive
success determines both asymptotic powers. The coefficient is the right
limit of the finite leading tests. -/
theorem bern_leading (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n*m ∧ FirstPositive n m r d ∧
      0 < leadEta n m r d ∧ leadEta n m r d / ((n:ℝ)*m)^d ≤ leadStar n m r d ∧
      leadStar n m r d ≤ 1 / (d.factorial:ℝ) ∧
      Tendsto (leadAt n m r d) (𝓝[>] 0) (𝓝 (leadStar n m r d)) ∧
      Tendsto (fun b => bernValue n m r b / b^d) (𝓝[>] 0) (𝓝 (leadStar n m r d)) ∧
      Tendsto (fun q => budget .bernoulli n m r (1-q) /
        (q/leadStar n m r d)^((1:ℝ)/d)) (𝓝[>] 0) (𝓝 1) ∧
      ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
        ((d.factorial:ℝ)*q)^((1:ℝ)/d) ≤ budget .bernoulli n m r (1-q) := by
  obtain ⟨d,dp,dim,first,_⟩ := bern_power hr hrm hmn
  have large := (fixed_positive_iff (r:=r) dim).mp first.1
  have small : ∀ c : ℝ, 0 < c → ¬ ProjectionBound n m r (d-1) c := by
    intro c hc ok
    have le := first.2 ((fixed_positive_iff (Nat.sub_le d 1 |>.trans dim)).mpr ⟨c,hc,ok⟩)
    exact (Nat.sub_lt dp one_pos).not_ge le
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  obtain ⟨eta,lo,up⟩ := lead_bounds hn hm dp dim large small
  have hp : 0 < leadStar n m r d := lt_of_lt_of_le (by positivity) lo
  have lim := bern_success_limit hn hm dp dim large small
  refine ⟨d,dp,dim,first,eta,lo,up,lead_at_limit hn hm dp dim large small,lim,
    lead_inverse hr hrm hmn dp hp _ ?_ ?_ lim,fun _ hq qu =>
      bern_factorial_budget hr hrm hmn dp dim small hq qu⟩
  · exact fun _ _ hb hq qu le => (bernValue_iff hr hrm hmn hb.le hq qu).mp le.le
  · exact fun _ _ hb hq qu lt => lt_of_not_ge fun le =>
      lt.not_ge ((bernValue_iff hr hrm hmn hb.le hq qu).mpr le)

/-- Both leading equivalences, expressed using the asymptotic equivalence
relation on the right-hand neighborhood of zero. -/
theorem bern_leading_equiv (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (first : FirstPositive n m r d) :
    0 < leadStar n m r d ∧
      Asymptotics.IsEquivalent (𝓝[>] 0) (bernValue n m r)
        (fun b => leadStar n m r d * b^d) ∧
      Asymptotics.IsEquivalent (𝓝[>] 0) (fun q => budget .bernoulli n m r (1-q))
        (fun q => (q/leadStar n m r d)^((1:ℝ)/d)) := by
  obtain ⟨j,_,_,minimum,eta,lo,_,_,lim,inv,_⟩ := bern_leading hr hrm hmn
  have eq : j = d := IsLeast.unique minimum first
  subst j
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  have hp : 0 < leadStar n m r d := lt_of_lt_of_le (by positivity) lo
  have pos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  refine ⟨hp,(Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr ?_,
    (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr inv⟩
  · filter_upwards [pos] with b hb
    exact (mul_pos hp (pow_pos hb d)).ne'
  · have adj := lim.div_const (leadStar n m r d)
    rw [div_self hp.ne'] at adj
    exact adj.congr fun b => by simp only [Pi.div_apply,div_mul_eq_div_div,mul_comm]
  · filter_upwards [pos] with q hq
    exact (Real.rpow_pos_of_pos (div_pos hq hp) _).ne'

end MatrixCompletion.Nonadaptive
