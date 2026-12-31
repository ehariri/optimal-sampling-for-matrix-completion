import MatrixCompletion.DeltaBound
import MatrixCompletion.DeltaOne
import MatrixCompletion.DeltaRate
import MatrixCompletion.DeltaBern
import MatrixCompletion.DeltaIid

/-! # The expected budget for every positive success level

The admissibility predicate and infimum are exactly those of the main
nonadaptive classification. No changes to the sampler or decoder are used.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
variable {n m r : ℕ} {δ b : ℝ} {w : Weight n m}

theorem Solves.geometry_payoff (ok : Solves r δ (flat n m r) w)
    (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) :
    ∃ F : Geometry n m r, ∀ σ, 1-δ ≤ ∑ Ω, w Ω * payoff (rectangles F σ) Ω := by
  obtain ⟨F,eq⟩ := geometry_cells hr hrm hmn
  refine ⟨F,fun σ => ?_⟩
  obtain ⟨e,he⟩ := eq σ
  have same (Ω : Sample n m) : payoff (F.family σ).cells Ω = payoff (rectangles F σ) Ω := by
    simp only [payoff,survival]
    congr 1
    rw [← Equiv.prod_comp e (fun i => if Disjoint Ω ((F.family σ).cells i) then (1/2:ℝ) else 1)]
    simp only [he,rectangles]
  simpa only [same] using ok.flat_payoff (by omega) (by omega) hr (F.family σ)

theorem joint_all_lower (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ < 1) (h : Feasible .joint n m r δ b) :
    ((1-δ) * jointRate n m r δ) / 2^50 ≤ b := by
  have hr' : 0 < r := by omega
  have q : 0 ≤ 1-δ := by linarith only [hu]
  by_cases hh : δ ≤ 1/10
  · have lo := mask_lower .joint hr' hrm hmn hd hh h
    simp only [rate, if_neg (show r ≠ 1 by omega)] at lo
    have pos := jointRate_one hr' hrm hmn hd hh
    nlinarith only [lo,pos,mul_nonneg hd.le (zero_le_one.trans pos)]
  obtain ⟨k,hw⟩ := h
  obtain ⟨G⟩ := geometry hr' hrm hmn
  obtain ⟨w,law,_,costle,ok⟩ :=
    hw _ (flat_realized (by omega) (by omega) (G.family (Equiv.refl _)))
  obtain ⟨F,good⟩ := ok.geometry_payoff hr' hrm hmn
  have pos := jointRate_one hr' hrm hmn (by norm_num : (0:ℝ)<1/10) le_rfl
  have low := average_payoff (fun σ => payoff (rectangles F σ)) law
    (zero_le_one.trans pos) good (payoff_cost hr hrm hmn F)
  have mono : jointRate n m r δ ≤ jointRate n m r (1/10) := by
    apply min_le_min le_rfl
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_of_not_ge hh))) (by positivity)
  linarith only [low,costle,mul_le_mul_of_nonneg_left mono q]

/-- Sharp order for arbitrary patterns charged in expectation, all errors. -/
theorem joint_all_delta (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : 0 < δ) (hu : δ < 1) :
    ((1-δ) * jointRate n m r δ) / 2^50 ≤ budget .joint n m r δ ∧
    budget .joint n m r δ ≤ 2^55 * ((1-δ) * jointRate n m r δ) := by
  obtain ⟨a,ha,cap⟩ := joint_all_upper hr hrm hmn hd hu
  have lo : ∀ x ∈ {x | Feasible .joint n m r δ x},
      ((1-δ) * jointRate n m r δ) / 2^50 ≤ x :=
    fun _ hx => joint_all_lower hr hrm hmn hd hu hx
  exact ⟨le_csInf ⟨a,ha⟩ lo,(csInf_le ⟨_,fun x hx => lo x hx⟩ ha).trans cap⟩

/-- Exact expected cost at rank one, including a singleton. -/
theorem joint_one_exact (hm : 0 < m) (hmn : m ≤ n) (hd : 0 < δ) (hu : δ < 1) :
    budget .joint n m 1 δ = (1-δ) * (↑(n+m-1 : ℕ) : ℝ) := by
  have cap := one_joint_upper hm hmn hd hu
  have lower : ∀ x ∈ {x | Feasible .joint n m 1 δ x}, (1-δ) * (↑(n+m-1 : ℕ) : ℝ) ≤ x := by
    rintro x ⟨k,hk⟩
    obtain ⟨F⟩ := geometry (r:=1) (by decide) hm hmn
    obtain ⟨v,hv,_,bnd,sol⟩ :=
      hk _ (flat_realized (by omega) hm (F.family (Equiv.refl _)))
    exact (one_success_cost hm hmn hv sol).trans bnd
  exact le_antisymm (csInf_le ⟨_,fun x hx => lower x hx⟩ cap) (le_csInf ⟨_,cap⟩ lower)

end
end MatrixCompletion.Nonadaptive
