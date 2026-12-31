import Fast.Atoms

/-!
# Products of whole random functions

Separate linearity at each child is used before evaluating the mask.
The cost of the child forest controls the product of the complex phases.
The empty product is included.
-/

noncomputable section
namespace Fast.Atoms
open Finset Oriented Coefficients Expansion
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n q : ℕ} {p α C : ℝ} {u : Label n → E}
    {w : Fin q → Shape} {x : Fin q → Rand n}

abbrev Mult (A : Type) [NormedAddCommGroup A] [NormedSpace ℂ A] (q : ℕ) :=
  ContinuousMultilinearMap ℂ (fun _ : Fin q => A) A

/-- Lift a deterministic multilinear operation to whole functions. -/
def pointwise (Q : Mult (Mat n) q) : Mult (Rand n) q :=
  ContinuousMultilinearMap.pi fun Ω => Q.compContinuousLinearMap
    (fun _ => ContinuousLinearMap.proj Ω)

@[simp] theorem pointwise_apply (Q : Mult (Mat n) q) (x : Fin q → Rand n)
    (Ω : Finset (Entry n)) : pointwise Q x Ω = Q (fun i => x i Ω) := rfl

theorem multilinear {S : Set (Rand n)} (F : Mult (Rand n) q)
    (hx : ∀ i, x i ∈ Tree u p C α (w i)) (hS : 0 ∈ S)
    (base : ∀ b : Fin q → Node ℂ E, (∀ i, (b i).semantic = w i) →
      ∀ z : ℂ, ‖z‖ ≤ cost C α (Shape.pack w) →
      z • F (fun i Ω => (b i).mat u (cross p Ω)) ∈ S) :
    F x ∈ closedConvexHull ℝ S := by
  refine Mixtures.separate (S := fun i => trees u p C α (w i)) F ?_ hx ?_
  · intro y i
    exact ⟨(F.toContinuousLinearMap y i).restrictScalars ℝ,fun v => rfl⟩
  · intro y hy
    apply subset_closedConvexHull
    by_cases he : ∃ i, y i = 0
    · obtain ⟨i,hi⟩ := he
      rw [F.map_coord_zero i hi]
      exact hS
    have hb : ∀ i, ∃ t : Node ℂ E, t.semantic = w i ∧ ∃ z : ℂ,
        ‖z‖ ≤ cost C α (w i) ∧ ∀ Ω, y i Ω = z • t.mat u (cross p Ω) :=
      fun i => (show _ ∨ _ from hy i).resolve_left (fun e => he ⟨i,e⟩)
    choose b hs hz using hb
    choose z hcost hform using hz
    have hform' : y = (fun i => z i • (fun Ω => (b i).mat u (cross p Ω))) :=
      funext fun i => funext (hform i)
    rw [hform',F.map_smul_univ]
    apply base b hs
    rw [norm_prod,cost_pack]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hcost i)

theorem forest_prod (hx : ∀ i, x i ∈ Tree u p C α (w i)) :
    (fun Ω => (List.ofFn fun i => x i Ω).prod) ∈ Forest u p C α (Shape.pack w) := by
  let Q := ContinuousMultilinearMap.mkPiAlgebraFin ℂ q (Mat n)
  change pointwise Q x ∈ _
  apply multilinear (S := forests u p C α (Shape.pack w)) _ hx (Or.inl rfl)
  intro b hs z hz
  refine Or.inr ⟨List.ofFn b,?_,z,hz,?_⟩
  · change semanticFrame (List.ofFn b) = _
    rw [semanticFrame_pack,funext hs]
  · intro Ω
    rw [Pi.smul_apply,pointwise_apply,ContinuousMultilinearMap.mkPiAlgebraFin_apply,
        rowMatrix,List.map_ofFn]
    congr!
    exact congrArg (fun d : DecidableEq (Label n) => @Matrix.one (Label n) ℂ d _ _)
      (Subsingleton.elim _ _)

end Fast.Atoms

