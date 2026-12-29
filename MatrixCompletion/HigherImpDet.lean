import MatrixCompletion.DeltaRisk
import MatrixCompletion.HigherImpDetScale

/-! # Deterministic masks with strict slack in the score bounds

For each record, a decoder can assign total success probability at most
one to targets with the same observed entries. Summing over all targets
then averaging over records yields the inequality for the mask law.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax MeasureTheory
attribute [local instance] rectMatSpace rectMatSingleton

open private marginal_sum from MatrixCompletion.DeltaRisk in
/-- Every finite set of compatible targets must satisfy the cut inequality,
including when the decoder sees a refinement of the observed mask. -/
private theorem hidden_cut {n m r : ℕ} {μ : ℝ} {δ : ℝ} {w : Weight n m}
    (ok : HiddenSolves r μ δ w) (G : Finset (Mat n m))
    (good : ∀ X ∈ G, ∃ S : CompactSVD X r, Incoherent S μ) :
    (1-δ) * G.card ≤ ∑ Ω, w Ω * (G.image (sampleProj Ω)).card := by
  obtain ⟨β,fin,f,p,hp,mass,law,A,hA⟩ := ok
  let Y (Ω : Sample n m) := G.image (sampleProj Ω)
  let hit (t : β) (X : Mat n m) :=
    (A t (sampleProj (f t) X) : Measure (Mat n m)).real {X}
  have input (X) (hX : X ∈ G) : 1-δ ≤ ∑ t, p t * hit t X := by
    obtain ⟨S,hS⟩ := good X hX
    have h : (∑ t, p t * (1-hit t X)) ≤ δ := hA _ S hS
    simp only [mul_sub,mul_one,sum_sub_distrib,mass] at h
    exact sub_le_comm.mp h
  have count (t : β) : ∑ X ∈ G, hit t X ≤ ((Y (f t)).card : ℝ) := by
    let Q (y : Mat n m) : Measure (Mat n m) := A t y
    have one (y : Mat n m) : (∑ X ∈ G, (Q y).real {X}) ≤ 1 := by
      haveI : IsProbabilityMeasure (Q y) := (A t y).prop
      have dis : (↑G : Set (Mat n m)).PairwiseDisjoint
          (fun X => ({X} : Set (Mat n m))) := by
        intro X _ X' _ h
        exact Set.disjoint_singleton.mpr h
      rw [← measureReal_biUnion_finset (μ := Q y) dis (fun _ _ => measurableSet_singleton _)]
      exact measureReal_le_one
    calc
      _ ≤ ∑ X ∈ G, ∑ y ∈ Y (f t), (Q y).real {X} := by
        refine sum_le_sum fun X hX => ?_
        exact single_le_sum (f := fun y => (Q y).real {X}) (fun _ _ => measureReal_nonneg)
          (mem_image_of_mem (sampleProj (f t)) hX)
      _ = ∑ y ∈ Y (f t), ∑ X ∈ G, (Q y).real {X} := sum_comm
      _ ≤ ∑ _ ∈ Y (f t), (1 : ℝ) := sum_le_sum fun y _ => one y
      _ = _ := by simp
  calc
    _ = ∑ _ ∈ G, (1-δ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ X ∈ G, ∑ t, p t * hit t X := sum_le_sum input
    _ = ∑ t, p t * ∑ X ∈ G, hit t X := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ t, p t * ((Y (f t)).card : ℝ) :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (count t) (hp t)
    _ = _ := marginal_sum f p law (fun Ω => ((Y Ω).card : ℝ))

variable {n m r : ℕ} {μ δ b : ℝ}

/-- Every row must leave fewer than the minimum possible support size
unobserved. This gives the exact full-matrix lower bound when μr ≥ m. -/
theorem higher_imp_det_lower (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < μ)
    (hu : δ < 1) (f : BlindFeasible .deterministic n m r μ δ b) :
    (↑(n * (m - ⌈(m:ℝ)/(μ*r)⌉₊ + 1)) : ℝ) ≤ b := by
  obtain ⟨_,w,_,allow,cost,ok⟩ := f
  obtain ⟨Ω,rfl⟩ := (show ∃ Ω, w = point Ω from allow)
  rw [point_cost] at cost
  refine le_trans ?_ cost
  apply Nat.cast_le.mpr
  by_contra! small
  obtain ⟨F,inj,good,same⟩ := HigherImpDet.family hr hrm hmn ha Ω small
  obtain ⟨L,hL⟩ := exists_nat_gt (1/(1-δ))
  have strict : 1 < Real.sqrt μ := by simpa using Real.sqrt_lt_sqrt zero_le_one ha
  obtain ⟨I,sub,size⟩ := (Set.Icc_infinite strict).exists_subset_card_eq L
  have bound := hidden_cut ok (I.image F) (by
    intro X hX
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hX
    exact good t (sub ht))
  rw [card_image_of_injective _ inj,size,mul_comm] at bound
  simp only [point,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true] at bound
  have one : ((I.image F).image (sampleProj Ω)).card ≤ 1 := by
    apply card_le_one.mpr
    intro X hx Y hy
    obtain ⟨X,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨Y,hy',rfl⟩ := mem_image.mp hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx'
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy'
    exact same x y
  exact (not_le.mpr ((div_lt_iff₀ (sub_pos.mpr hu)).mp hL))
    (bound.trans (by exact_mod_cast one))

private theorem full_det (n m r : ℕ) (μ : ℝ) (hd : 0 ≤ δ) :
    EnvelopeFeasible .deterministic n m r μ δ (↑(n*m):ℝ) := by
  refine ⟨n*m,?_⟩
  intro u v _ _ _
  refine ⟨point univ,point_law _,⟨univ,rfl⟩,by simp [point_cost,Entry],
    envelope_nuclear_solves (point_law _) ?_⟩
  intro X _ _ _
  rw [chance_point,if_pos (uniqueRecovery_univ X)]
  exact sub_le_self _ hd

/-- With any strict slack, even arbitrarily low positive success requires
a dense deterministic mask. The statement includes error zero. -/
theorem higher_imp_det (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < μ)
    (hd : 0 ≤ δ) (hu : δ < 1) :
    (↑(n*m):ℝ)/2 < (↑(n * (m - ⌈(m:ℝ)/(μ*r)⌉₊ + 1)) : ℝ) ∧
    (↑(n * (m - ⌈(m:ℝ)/(μ*r)⌉₊ + 1)) : ℝ) ≤ blindBudget .deterministic n m r μ δ ∧
    blindBudget .deterministic n m r μ δ ≤ envelopeBudget .deterministic n m r μ δ ∧
    envelopeBudget .deterministic n m r μ δ ≤ ↑(n*m) := by
  have rp : 0 < r := by omega
  have np : 0 < n := by omega
  have link {x : ℝ} (f : EnvelopeFeasible .deterministic n m r μ δ x) :
      BlindFeasible .deterministic n m r μ δ x := f.hidden rp hrm hmn ha.le
  have lo : ∀ x ∈ {x | BlindFeasible .deterministic n m r μ δ x},
      (↑(n * (m - ⌈(m:ℝ)/(μ*r)⌉₊ + 1)) : ℝ) ≤ x :=
    fun _ h => higher_imp_det_lower rp hrm hmn ha hu h
  have lb : BddBelow {x | BlindFeasible .deterministic n m r μ δ x} :=
    ⟨_,fun x h => lo x h⟩
  have lb' : BddBelow {x | EnvelopeFeasible .deterministic n m r μ δ x} :=
    ⟨_,fun x h => lo x (link h)⟩
  have ok := full_det n m r μ hd
  refine ⟨?_, le_csInf ⟨_,link ok⟩ lo,
    le_csInf ⟨_,ok⟩ (fun _ h => csInf_le lb (link h)), csInf_le lb' ok⟩
  have two : 2 ≤ μ*r :=
    (show 2 ≤ (r:ℝ) by exact_mod_cast hr).trans (le_mul_of_one_le_left (by positivity) ha.le)
  have cap : ⌈(m:ℝ)/(μ*r)⌉₊ ≤ m :=
    Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg _) (by linarith))
  have ap := zero_lt_one.trans ha
  have width := Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/(μ*r))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_sub cap,Nat.cast_one,mul_div_assoc]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  linarith only [width, div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by norm_num) two]

end
end MatrixCompletion.Nonadaptive
