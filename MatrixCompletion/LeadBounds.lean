import MatrixCompletion.LeadLower

/-! # The leading variational problem and its sharp universal upper bound -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Filter Topology
variable {n m r d : ℕ} {ε h : ℝ}

/-- Every level below a positive passing level can be reached uniformly
as a normalized success probability at all sufficiently small budgets. -/
theorem LeadTest.eventual (test : LeadTest n m r d ε h)
    (hn : 0 < n) (hm : 0 < m) (dp : 0 < d) (ep : 0 < ε) (hp : 0 < h)
    {a : ℝ} (ha : a < h) :
    ∀ᶠ b : ℝ in 𝓝[>] 0, ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧
      Feasible .bernoulli n m r (1-q) b ∧ a < q/b^d := by
  have pos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  have idlim : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have small := idlim.eventually_lt_const zero_lt_one
  have adj : Tendsto (fun t => (1-t)^d * h) (𝓝[>] 0) (𝓝 h) := by
    simpa using ((idlim.const_sub 1).pow d).mul_const h
  obtain ⟨t,ht,tu,good⟩ := (pos.and (small.and (adj.eventually_const_lt ha))).exists
  let f (b : ℝ) := (1-b)^(n*m) * (1-t)^d * h
  have lim : Tendsto f (𝓝[>] 0) (𝓝 ((1-t)^d * h)) := by
    simpa [f] using ((((idlim.const_sub 1).pow (n*m)).mul_const ((1-t)^d)).mul_const h)
  have tiny := (idlim.mul_const h).eventually_lt_const
    (show 0*h < (t/((n:ℝ)*m))^d * ε by rw [zero_mul]; positivity)
  have cap : Tendsto (fun b => b^d * f b) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow dp.ne',zero_mul] using (idlim.pow d).mul lim
  filter_upwards [pos,small,tiny,lim.eventually_const_lt good,cap.eventually_lt_const zero_lt_one]
    with b hb bu cost hit prob
  have bn := sub_nonneg.mpr bu.le
  have tn := sub_nonneg.mpr tu.le
  refine ⟨b^d * f b, by unfold f; positivity, prob.le,
    lead_lower hn hm hb bu.le ht.le tu.le hp.le test cost.le,?_⟩
  rwa [mul_div_cancel_left₀ _ (by positivity)]

/-- A uniform allocation converts a projection ratio into a passing level
at every tolerance. -/
theorem ProjectionBound.lead {c : ℝ} (bd : ProjectionBound n m r d c)
    (hn : 0 < n) (hm : 0 < m) (ε : ℝ) :
    LeadTest n m r d ε (c / ((n:ℝ)*m)^d) := by
  intro z _ F good
  let t := ((n:ℝ)*m)⁻¹
  have tp : 0 < t := by unfold t; positivity
  refine ⟨fun _ => t,fun _ => tp.le,?_,fun G sub _ => ?_⟩
  · rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_mul]
    exact mul_inv_cancel₀ (by positivity)
  have eq : c / ((n:ℝ)*m)^d * G.card = t^d * (c * G.card) := by
    unfold t
    rw [div_eq_mul_inv,inv_pow]
    ring
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (bd z G fun X hx => good X (sub hx))
    (pow_nonneg tp.le d)).trans_eq ?_
  unfold leadTerm
  rw [mul_sum]
  exact sum_congr rfl fun A _ => by by_cases e : A.card = d <;> simp [e]

/-- The factorial obstruction bounds every passing level. -/
theorem LeadTest.factorial (test : LeadTest n m r d ε h)
    (hn : 0 < n) (hm : 0 < m) (dp : 0 < d) (dim : d ≤ n*m) (ep : 0 < ε)
    (small : ∀ c : ℝ, 0 < c → ¬ ProjectionBound n m r (d-1) c) :
    h ≤ 1 / (d.factorial:ℝ) := by
  have fp : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  by_contra! lt
  have hp : 0 < h := lt_trans (by positivity) lt
  have pos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  obtain ⟨b,hb,q,_,_,ok,high⟩ := (pos.and (test.eventual hn hm dp ep hp lt)).exists
  have bound := bern_power_lower dp dim small ok
  rw [sub_sub_cancel] at bound
  rw [div_lt_div_iff₀ fp (by positivity),one_mul] at high
  exact high.not_ge bound

/-- H at one positive tolerance, expressed through its feasible levels. -/
def leadAt (n m r d : ℕ) (ε : ℝ) : ℝ :=
  sSup {h : ℝ | LeadTest n m r d ε h}

/-- The leading coefficient is strictly positive, bounds the projection
ratio divided by N^d, and is at most the reciprocal factorial. -/
theorem lead_bounds (hn : 0 < n) (hm : 0 < m) (dp : 0 < d) (dim : d ≤ n*m)
    (large : ∃ c : ℝ, 0 < c ∧ ProjectionBound n m r d c)
    (small : ∀ c : ℝ, 0 < c → ¬ ProjectionBound n m r (d-1) c) :
    0 < leadEta n m r d ∧ leadEta n m r d / ((n:ℝ)*m)^d ≤ leadStar n m r d ∧
      leadStar n m r d ≤ 1 / (d.factorial:ℝ) := by
  obtain ⟨c,hc,ok⟩ := large
  have bd : ∀ u ∈ {v : ℝ | ∃ e : ℝ, 0 < e ∧ LeadTest n m r d e v},
      u ≤ 1 / (d.factorial:ℝ) := by
    rintro u ⟨e,ep,test⟩
    exact test.factorial hn hm dp dim ep small
  have upper (x : ℝ) (h : ProjectionBound n m r d x) :
      x ≤ leadStar n m r d * ((n:ℝ)*m)^d := by
    apply (div_le_iff₀ (by positivity)).mp
    exact le_csSup ⟨_,bd⟩ ⟨1,one_pos,h.lead hn hm 1⟩
  refine ⟨hc.trans_le (le_csSup ⟨_,fun x hx => upper x hx⟩ ok),
    (div_le_iff₀ (by positivity)).mpr (csSup_le ⟨c,ok⟩ (fun x hx => upper x hx)),?_⟩
  exact csSup_le ⟨_,1,one_pos,ok.lead hn hm 1⟩ bd

/-- Taking the supremum over positive tolerances is exactly the right
limit of the single-tolerance coefficients. -/
theorem lead_at_limit (hn : 0 < n) (hm : 0 < m) (dp : 0 < d) (dim : d ≤ n*m)
    (large : ∃ c : ℝ, 0 < c ∧ ProjectionBound n m r d c)
    (small : ∀ c : ℝ, 0 < c → ¬ ProjectionBound n m r (d-1) c) :
    Tendsto (leadAt n m r d) (𝓝[>] 0) (𝓝 (leadStar n m r d)) := by
  obtain ⟨c,_,ok⟩ := large
  have bd : BddAbove {v : ℝ | ∃ e : ℝ, 0 < e ∧ LeadTest n m r d e v} := by
    refine ⟨1 / (d.factorial:ℝ),?_⟩
    rintro u ⟨e,ep,test⟩
    exact test.factorial hn hm dp dim ep small
  have pos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a lt
    obtain ⟨h,⟨e,ep,test⟩,ah⟩ := exists_lt_of_lt_csSup
      (show {v : ℝ | ∃ e : ℝ, 0 < e ∧ LeadTest n m r d e v}.Nonempty from
        ⟨_,1,one_pos,ok.lead hn hm 1⟩) lt
    filter_upwards [pos,(eventually_lt_nhds ep).filter_mono nhdsWithin_le_nhds] with b bp be
    have sub : {v : ℝ | LeadTest n m r d b v} ⊆ {v : ℝ | ∃ e : ℝ, 0 < e ∧ LeadTest n m r d e v} :=
      fun _ hb => ⟨b,bp,hb⟩
    refine ah.trans_le (le_csSup (bd.mono sub) ?_)
    intro z hz F hf
    obtain ⟨x,hx,one,pass⟩ := test z hz F hf
    exact ⟨x,hx,one,fun G inc low => pass G inc
      (low.trans (mul_le_mul_of_nonneg_right be.le (Nat.cast_nonneg _)))⟩
  · intro a gt
    filter_upwards [pos] with b bp
    exact lt_of_le_of_lt (csSup_le ⟨_,ok.lead hn hm b⟩
      (fun _ test => le_csSup bd ⟨b,bp,test⟩)) gt

end
end MatrixCompletion.Nonadaptive
