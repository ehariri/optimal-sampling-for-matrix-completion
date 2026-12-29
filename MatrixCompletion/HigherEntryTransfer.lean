import MatrixCompletion.CutClassification
import MatrixCompletion.CutIID
import MatrixCompletion.DeltaOneIidLower
import MatrixCompletion.NASuccessive
import MatrixCompletion.NAGeometry

/-! # Budget comparisons at arbitrary success

Increasing-event domination transfers the finite observation inequalities
with the same additive error. This permits successive draws to be compared
with independent inclusions without any decoder restrictions.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax SuccessiveDraw
variable {n m r k : ℕ} {δ b : ℝ}

private theorem count_layers (w : Weight n m) (f : Sample n m → ℕ) (d : ℕ)
    (bound : ∀ Ω, f Ω ≤ d) :
    (∑ Ω, w Ω * (f Ω : ℝ)) = ∑ i ∈ range d, chance w (fun Ω => i < f Ω) := by
  unfold chance
  rw [sum_comm]
  refine sum_congr rfl fun Ω _ => ?_
  have eq : (range d).filter (fun i => i < f Ω) = range (f Ω) := by
    ext i
    simp only [mem_filter,mem_range,and_iff_right_iff_imp]
    exact fun lt => lt.trans_le (bound Ω)
  trans ∑ i ∈ range d, if i < f Ω then w Ω else 0
  · rw [← sum_filter,eq,sum_const,card_range,nsmul_eq_mul,mul_comm]
  · exact sum_congr rfl fun i _ => by by_cases h : i < f Ω <;> simp [h]

open private projection_card_mono from MatrixCompletion.CutLower in
/-- Domination on increasing events transfers a common decoder guarantee
to the larger experiment, at a loss of at most η in success. -/
theorem Solves.entry_transfer {w v : Weight n m} {z : Scores n m} {η : ℝ}
    (ok : Solves r δ z w) (hv : IsLaw v)
    (cmp : ∀ E : Sample n m → Prop, Monotone E → chance w E ≤ chance v E + η) :
    Solves r (δ+η) z v := by
  by_cases hu : δ+η ≤ 1
  case neg =>
    refine rank_solves hv fun X _ _ => (sub_nonpos.mpr (le_of_not_ge hu)).trans ?_
    exact sum_nonneg fun Ω _ => ite_nonneg (hv.1 Ω) le_rfl
  refine (solves_iff_cuts hv hu).mpr ?_
  intro G good
  let f (Ω : Sample n m) := (G.image (sampleProj Ω)).card
  have le (Ω) : f Ω ≤ G.card := card_image_le
  have h := ok.cut G good
  change _ ≤ ∑ Ω, w Ω * (f Ω:ℝ) at h
  change _ ≤ ∑ Ω, v Ω * (f Ω:ℝ)
  rw [count_layers w f G.card le] at h
  rw [count_layers v f G.card le]
  have sum := sum_le_sum (s:=range G.card) (fun i _ =>
    cmp (fun Ω => i < f Ω) (fun _ _ sub hi => hi.trans_le (projection_card_mono G sub)))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at sum
  linarith only [h,sum]

open private support_comparison poisson_comparison from MatrixCompletion.NASuccessive in
/-- A longer Poisson prefix gives an exponentially smaller comparison
error even for success probabilities as low as exp(-32k). -/
theorem higher_successive_comparison {w : Weight n m} (h : Successive w k) :
    ∃ v : Weight n m, IsLaw v ∧ Independent v ∧ cost v ≤ 128*(k:ℝ) ∧
      ∀ E : Sample n m → Prop, Monotone E →
        chance w E ≤ chance v E + Real.exp (-48*(k:ℝ)) := by
  obtain ⟨p,hk,rfl⟩ := h
  by_cases small : ((active p).card:ℝ) ≤ 8*((16*k:ℕ):ℝ)
  · refine ⟨point (active p),point_law _,point_independent _,?_,?_⟩
    · rw [point_cost]
      push_cast at small
      linarith only [small]
    · exact fun E inc => (support_comparison p k hk E inc).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
  obtain ⟨t,ht,htime⟩ := exists_time p (16*k) (lt_of_not_ge small)
  let q (e : Entry n m) := 1 - Real.exp (-t * p.prob e)
  have lo (e) : 0 ≤ q e := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (p.nonneg e)))
  have hi (e) : q e ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have law := bern_law q lo hi
  refine ⟨bern q,law,bern_independent q lo hi,?_,?_⟩
  · rw [bern_cost]
    refine htime.le.trans_eq ?_
    push_cast
    ring
  intro E inc
  refine (poisson_comparison p k hk t ht E inc).trans (add_le_add le_rfl ?_)
  have tail := bern_tail q lo hi (16*k) htime
  rw [show -3*((16*k:ℕ):ℝ) = -48*k by push_cast; ring] at tail
  refine le_trans ?_ tail
  unfold chance
  refine sum_le_sum fun Ω _ => ?_
  by_cases e : Ω.card < k
  · simp [e,q,show Ω.card < 16*k by omega]
  · rw [if_neg e]
    split <;> first | exact law.1 Ω | exact le_rfl

/-- A fixed number of successive draws can be replaced by an independent
inclusion vector with small additional risk. The new vector works for
every target in the same score profile. -/
theorem higher_successive_transfer (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ok : Feasible .successive n m r δ b) :
    ∃ k : ℕ, (k:ℝ) ≤ b ∧ Feasible .fixed n m r δ (k:ℝ) ∧
      Feasible .bernoulli n m r (δ+Real.exp (-48*(k:ℝ))) (128*k) := by
  obtain ⟨k,plan⟩ := ok
  obtain ⟨G⟩ := geometry hr hrm hmn
  obtain ⟨w,hw,hs,hb,_⟩ := plan _ (flat_realized (hr.trans_le (hrm.trans hmn))
    (hr.trans_le hrm) (G.family 1))
  rw [fixed_cost hw (Successive.fixed hs)] at hb
  refine ⟨k,hb,⟨k,fun z hz => ?_⟩,⟨0,fun z hz => ?_⟩⟩
  · obtain ⟨u,law,draw,_,sol⟩ := plan z hz
    have fixed := Successive.fixed draw
    exact ⟨u,law,fixed,(fixed_cost law fixed).le,sol⟩
  · obtain ⟨u,_,draw,_,sol⟩ := plan z hz
    obtain ⟨v,hv,ind,cost,cmp⟩ := higher_successive_comparison draw
    exact ⟨v,hv,ind,cost,sol.entry_transfer hv cmp⟩

open private projection_card_mono from MatrixCompletion.CutLower in
/-- Repetitions do not evade the fixed-count projection obstruction. -/
theorem higher_iid_projection (hk : k ≤ n*m) (hu : δ ≤ 1)
    (ok : (k:ℝ) ∈ iidBudgets n m r δ) : ProjectionBound n m r k (1-δ) := by
  obtain ⟨P,cut⟩ := (iid_iff_cuts hu).mp ok
  intro z G good
  let p := P z
  let score (Ω : Sample n m) : ℝ := if Ω.card = k then (G.image (sampleProj Ω)).card else 0
  let C := ∑ Ω, score Ω
  have nn (Ω) : 0 ≤ score Ω := by unfold score; split <;> positivity
  have room : k ≤ (univ : Sample n m).card := by simpa [Entry] using hk
  have bound (x : Fin k → Entry n m) : ((G.image (sampleProj (univ.image x))).card:ℝ) ≤ C := by
    have le : (univ.image x).card ≤ k := card_image_le.trans (by simp)
    obtain ⟨T,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ _) le room
    refine (Nat.cast_le.mpr (projection_card_mono G sub)).trans ?_
    have h := single_le_sum (f:=score) (fun Ω _ => nn Ω) (mem_univ T)
    simpa only [score,if_pos size] using h
  refine (cut z G good).trans ?_
  calc
    _ ≤ ∑ x : Fin k → Entry n m, (∏ i, p.prob (x i))*C :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (bound x) (prod_nonneg fun _ _ => p.nonneg _)
    _ = C := by rw [← sum_mul,iid_total k _ p.mass,one_mul]

end
end MatrixCompletion.Nonadaptive
