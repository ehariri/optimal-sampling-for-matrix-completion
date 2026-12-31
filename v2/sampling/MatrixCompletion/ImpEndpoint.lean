import MatrixCompletion.DeltaClassification
import MatrixCompletion.NAEnvelope

/-! # Exact joint budgets at the unit envelope factor

The leverage scores of each frame sum to its rank. An upper envelope
of that same mass therefore determines the scores coordinate by coordinate.
Without side information, the flat rank-one family gives the matching lower bound.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage

variable {n m r : ℕ} {δ b : ℝ}

private theorem endpoint_vector (U : Mat n r) (gram : U.transpose * U = 1)
    {u : Fin n → ℝ} (hu : ∀ i, lev U i ≤ u i) (su : ∑ i, u i ≤ 1*r) :
    lev U = u := by
  have le : ∀ i ∈ univ, lev U i ≤ u i := fun i _ => hu i
  have eq : ∑ i, lev U i = ∑ i, u i :=
    le_antisymm (sum_le_sum le) (by rwa [sum_lev U gram, ← one_mul (r:ℝ)])
  exact funext fun i => (sum_eq_sum_iff_of_le le).mp eq i (mem_univ _)

/-- Every exact-score design works unchanged at unit envelope factor. -/
theorem Feasible.tight_envelope {d : Model} (h : Feasible d n m r δ b) :
    EnvelopeFeasible d n m r 1 δ b := by
  obtain ⟨k,plan⟩ := h
  refine ⟨k,?_⟩
  intro u v su sv hz
  have exact_scores (X : Mat n m) (S : CompactSVD X r)
      (hu : ∀ i, (scores S).1 i ≤ u i) (hv : ∀ j, (scores S).2 j ≤ v j) :
      scores S = (u,v) :=
    Prod.ext (endpoint_vector S.U S.orthU hu su) (endpoint_vector S.V S.orthV hv sv)
  obtain ⟨X₀,S₀,h₁,h₂⟩ := hz
  obtain ⟨w,hw,allow,bnd,β,fin,f,p,hp,mass,law,A,ok⟩ :=
    plan (u,v) ⟨X₀,S₀,exact_scores X₀ S₀ h₁ h₂⟩
  exact ⟨w,hw,allow,bnd,β,fin,f,p,hp,mass,law,A,
    fun X S hu hv => ok X S (exact_scores X S hu hv)⟩

/-- With unit envelope factor both the blind and envelope joint experiments
have the exact rank-one cross cost multiplied by the required success probability. -/
theorem imp_endpoint (hm : 0 < m) (hmn : m ≤ n) (hd : 0 < δ) (hu : δ < 1) :
    blindBudget .joint n m 1 1 δ = (1-δ)*(↑(n+m-1 : ℕ):ℝ) ∧
    envelopeBudget .joint n m 1 1 δ = (1-δ)*(↑(n+m-1 : ℕ):ℝ) := by
  let B := (1-δ)*(↑(n+m-1 : ℕ):ℝ)
  have upper : EnvelopeFeasible .joint n m 1 1 δ B :=
    (one_joint_upper hm hmn hd hu).tight_envelope
  have link {x : ℝ} (h : EnvelopeFeasible .joint n m 1 1 δ x) :
      BlindFeasible .joint n m 1 1 δ x := h.hidden one_pos hm hmn le_rfl
  have lower (x : ℝ) (h : BlindFeasible .joint n m 1 1 δ x) : B ≤ x := by
    obtain ⟨_,w,hw,_,bnd,β,fin,f,p,hp,mass,law,A,ok⟩ := h
    refine (one_success_cost hm hmn hw ?_).trans bnd
    refine ⟨β,fin,f,p,hp,mass,law,A,?_⟩
    intro X S hs
    apply ok X S
    change (∀ i, (scores S).1 i ≤ 1 * (↑(1:ℕ):ℝ) / n) ∧
      ∀ j, (scores S).2 j ≤ 1 * (↑(1:ℕ):ℝ) / m
    simp [hs,flat]
  have blind : IsLeast {x | BlindFeasible .joint n m 1 1 δ x} B :=
    ⟨link upper,fun x hx => lower x hx⟩
  have envelope : IsLeast {x | EnvelopeFeasible .joint n m 1 1 δ x} B :=
    ⟨upper,fun x hx => lower x (link hx)⟩
  exact ⟨blind.csInf_eq,envelope.csInf_eq⟩

end
end MatrixCompletion.Nonadaptive
