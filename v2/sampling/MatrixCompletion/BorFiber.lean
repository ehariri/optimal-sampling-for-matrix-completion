import MatrixCompletion.BorModel

/-! # The atomless-fiber converse for Borel decoders -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r d : ℕ} {δ b : ℝ}

theorem BorRule.measurable_success (A : BorRule n m) (Ω : Sample n m) :
    Measurable (A.success Ω) := by
  let K := A.kernel.comap (sampleProj Ω) (measurable_projection Ω)
  let T : Set (Mat n m × Mat n m) := {p | p.2 = p.1}
  have ht : MeasurableSet T := by
    have e : T = ⋂ i, ⋂ j, {p : Mat n m × Mat n m | p.2 i j = p.1 i j} := by
      ext p
      simp only [T,Set.mem_setOf_eq,Set.mem_iInter,Matrix.ext_iff]
    rw [e]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    have h : Measurable (fun X : Mat n m => X i j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact measurableSet_eq_fun (h.comp measurable_snd) (h.comp measurable_fst)
  exact (Kernel.measurable_kernel_prodMk_left (κ := K) ht).ennreal_toReal

/-- Product coordinates dominating the prior may vary with the mask. -/
def AtomlessFiber (μ : Measure (Mat n m)) (Ω : Sample n m) : Prop :=
  ∃ (U V : Type) (_ : MeasurableSpace U) (_ : MeasurableSpace V)
    (ρ : Measure U) (ν : Measure V) (_ : SFinite ν) (_ : NoAtoms ν)
    (F : U × V → Mat n m), Measurable F ∧ μ ≪ (ρ.prod ν).map F ∧
    (∀ u, Function.Injective (fun v => F (u,v))) ∧
    ∀ u v v', sampleProj Ω (F (u,v)) = sampleProj Ω (F (u,v'))

theorem atomless_fiber_zero {μ : Measure (Mat n m)} {Ω : Sample n m}
    (h : AtomlessFiber μ Ω) (A : BorRule n m) :
    ∀ᵐ X ∂μ, A.success Ω X = 0 := by
  obtain ⟨U,V,mU,mV,ρ,ν,sf,na,F,hF,ac,inj,same⟩ := h
  have hs := measurableSet_eq_fun (A.measurable_success Ω) (measurable_const (a := (0:ℝ)))
  apply ac.ae_le
  apply (ae_map_iff hF.aemeasurable hs).mpr
  apply (Measure.ae_prod_iff_ae_ae (hs.preimage hF)).mpr
  refine Filter.Eventually.of_forall fun u => ?_
  cases isEmpty_or_nonempty V with
  | inl h => exact Filter.Eventually.of_forall fun v => isEmptyElim v
  | inr h =>
    obtain ⟨v₀⟩ := h
    let P := A.kernel (sampleProj Ω (F (u,v₀)))
    have cnt : Set.Countable {x : Mat n m | 0 < P {x}} :=
      Measure.countable_meas_level_set_pos (μ := P) measurable_id
    apply ae_iff.mpr
    apply (Set.Countable.mono _ (cnt.preimage (inj u))).measure_zero
    intro v hv
    change A.success Ω (F (u,v)) ≠ 0 at hv
    unfold BorRule.success at hv
    rw [same u v v₀] at hv
    change 0 < P {F (u,v)}
    exact pos_of_ne_zero fun hz => hv (by change (P {F (u,v)}).toReal = 0; rw [hz]; rfl)

def FiberProfile (n m r d : ℕ) : Prop :=
  ∃ (z : Scores n m) (μ : Measure (Mat n m)), μ ≠ 0 ∧
    (∀ᵐ X ∂μ, ∃ S : CompactSVD X r, scores S = z) ∧
    ∀ Ω : Sample n m, Ω.card < d → AtomlessFiber μ Ω

theorem fiber_forces_tail (h : FiberProfile n m r d)
    (ok : BorFeasible n m r δ b) :
    ∃ w : Weight n m, IsLaw w ∧ Independent w ∧ cost w ≤ b ∧
      1-δ ≤ chance w (fun Ω => d ≤ Ω.card) := by
  obtain ⟨z,μ,ne,profile,fib⟩ := h
  haveI := ae_neBot.mpr ne
  obtain ⟨w,hw,ind,bd,β,fin,f,p,hp,_,law,A,good⟩ := ok z profile.exists
  have all : ∀ᵐ X ∂μ, ∀ t, (f t).card < d → (A t).success (f t) X = 0 := by
    refine ae_all_iff.mpr fun t => ?_
    by_cases ht : (f t).card < d
    · exact (atomless_fiber_zero (fib _ ht) (A t)).mono fun _ eq _ => eq
    exact Filter.Eventually.of_forall fun _ h' => absurd h' ht
  obtain ⟨X,⟨S,hS⟩,hx⟩ := (profile.and all).exists
  refine ⟨w,hw,ind,bd,(good X S hS).trans ?_⟩
  rw [law]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : d ≤ (f t).card
  · rw [if_pos ht]
    exact mul_le_of_le_one_right (hp t) ((A t).le_one _ _)
  simp [ht,hx t (lt_of_not_ge ht)]

theorem fiber_factorial (h : FiberProfile n m r d)
    (ok : BorFeasible n m r δ b) : (1-δ) * d.factorial ≤ b^d := by
  obtain ⟨w,hw,ind,bd,tail⟩ := fiber_forces_tail h ok
  obtain ⟨p,hp,hp',rfl⟩ := independent_iff.mp ind
  rw [bern_cost] at bd
  exact (mul_le_mul_of_nonneg_right tail (Nat.cast_nonneg _)).trans
    ((bern_factorial p hp hp' d).trans
      (pow_le_pow_left₀ (sum_nonneg fun i _ => hp i) bd d))

theorem fiber_lower (h : FiberProfile n m r d)
    (dp : 0 < d) (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    (d / Real.exp 1) * (1-δ) ^ (d:ℝ)⁻¹ ≤ borBudget n m r δ := by
  apply le_csInf ⟨_,bor_full _ _ _ hd⟩
  intro b ok
  have bn : 0 ≤ b := by
    obtain ⟨w,hw,_,bd,_⟩ := fiber_forces_tail h ok
    exact (sum_nonneg fun Ω _ => mul_nonneg (hw.1 Ω) (Nat.cast_nonneg _)).trans bd
  apply le_of_pow_le_pow_left₀ dp.ne' bn
  rw [mul_pow,Real.rpow_inv_natCast_pow (sub_nonneg.mpr hu) dp.ne',mul_comm,div_pow]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hu)) (fiber_factorial h ok)
  rw [div_le_iff₀ (by positivity),mul_comm,← Real.exp_nat_mul,mul_one]
  exact (div_le_iff₀ (by positivity : 0 < (d.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp d (by positivity) d)

end
end MatrixCompletion.Nonadaptive
