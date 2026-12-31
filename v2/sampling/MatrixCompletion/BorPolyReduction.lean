import Mathlib

/-! # Counting zeros of a system with diagonal highest powers

On a finite family of solutions the evaluation of every polynomial lies
in the span of monomials of coordinate degrees strictly below D. Polynomial
interpolation then gives the bound on the number of solutions.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open MvPolynomial Finset Classical Module
variable {ι α : Type} [Fintype ι] [Fintype α] {D : ℕ}

omit [Fintype ι] in
/-- Elementary interpolation by a product of affine coordinate functions. -/
private theorem bor_interpolate (y : α → ι → ℝ) (inj : Function.Injective y) (i : α) :
    ∃ p : MvPolynomial ι ℝ, ∀ j, eval (y j) p = if j = i then 1 else 0 := by
  have separate (j : α) : ∃ g : MvPolynomial ι ℝ,
      eval (y i) g = 1 ∧ (j ≠ i → eval (y j) g = 0) := by
    by_cases eq : j = i
    · exact ⟨1,map_one _,fun ne => (ne eq).elim⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (inj.ne (Ne.symm eq))
    refine ⟨C (y i k - y j k)⁻¹ * (X k - C (y j k)),?_,?_⟩
    · simp [inv_mul_cancel₀ (sub_ne_zero.mpr hk)]
    · simp
  choose g top off using separate
  refine ⟨∏ j, g j,fun j => ?_⟩
  rw [map_prod]
  split
  next eq => rw [eq]; exact prod_eq_one fun k _ => top k
  next ne => exact prod_eq_zero (mem_univ j) (off j ne)

private def bor_box (D : ℕ) (y : α → ι → ℝ) (a : ι → Fin D) (j : α) : ℝ :=
  ∏ k, y j k ^ (a k).val

omit [Fintype α] in
private theorem bor_reduce (p : ι → MvPolynomial ι ℝ) (degree : ∀ k, (p k).totalDegree < D)
    (y : α → ι → ℝ) (root : ∀ j k, y j k ^ D = eval (y j) (p k)) (f : MvPolynomial ι ℝ) :
    (fun j => eval (y j) f) ∈ Submodule.span ℝ (Set.range (bor_box D y)) := by
  let V := Submodule.span ℝ (Set.range (bor_box D y))
  induction f using WellFounded.induction (measure MvPolynomial.totalDegree).wf with
  | h f ih =>
    have decomp : (fun j => eval (y j) f) =
        ∑ v ∈ f.support, fun j => eval (y j) (monomial v (coeff v f)) := by
      funext j
      rw [sum_apply,← map_sum,← f.as_sum]
    rw [decomp]
    refine V.sum_mem fun v hv => ?_
    by_cases small : ∀ k, v k < D
    · let a : ι → Fin D := fun k => ⟨v k,small k⟩
      have incl : bor_box D y a ∈ V := Submodule.subset_span (Set.mem_range_self a)
      have eq : (fun j => eval (y j) (monomial v (coeff v f))) = coeff v f • bor_box D y a := by
        funext j
        rw [eval_monomial,Finsupp.prod_pow]
        rfl
      rw [eq]
      exact V.smul_mem _ incl
    push Not at small
    obtain ⟨k,large⟩ := small
    let u := v - Finsupp.single k D
    have add : u + Finsupp.single k D = v :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr large)
    let g := monomial u (coeff v f) * p k
    have strict : g.totalDegree < f.totalDegree := by
      have bound : v.degree ≤ f.totalDegree := le_totalDegree hv
      rw [← add,Finsupp.degree_add,Finsupp.degree_single] at bound
      exact (totalDegree_mul _ _).trans_lt
        ((Nat.add_lt_add_of_le_of_lt (totalDegree_monomial_le u _) (degree k)).trans_le bound)
    have eq : (fun j => eval (y j) (monomial v (coeff v f))) =
        (fun j => eval (y j) g) := by
      funext j
      have red : monomial v (coeff v f) = monomial u (coeff v f) * X k ^ D :=
        (congrArg (fun s => monomial s (coeff v f)) add.symm).trans monomial_add_single
      unfold g
      rw [red,map_mul,map_mul,map_pow,eval_X,root j k]
    rw [eq]
    exact ih g strict

/-- Counting solutions after diagonal perturbation. There is no regularity
requirement for the perturbed solutions themselves. -/
theorem bor_box_card (p : ι → MvPolynomial ι ℝ) (degree : ∀ k, (p k).totalDegree < D)
    (y : α → ι → ℝ) (inj : Function.Injective y)
    (root : ∀ j k, y j k ^ D = eval (y j) (p k)) :
    Fintype.card α ≤ D ^ Fintype.card ι := by
  let V := Submodule.span ℝ (Set.range (bor_box D y))
  have eq : V = ⊤ := by
    refine top_unique fun x _ => ?_
    have rep : x = ∑ i, Pi.single i (x i) := by
      funext i
      rw [sum_apply,Fintype.sum_pi_single]
    rw [rep]
    refine V.sum_mem fun i _ => ?_
    obtain ⟨f,hf⟩ := bor_interpolate y inj i
    have val : Pi.single i (x i) = x i • (fun j => eval (y j) f) := by
      funext j
      simp [Pi.single_apply,hf]
    rw [val]
    exact V.smul_mem _ (bor_reduce p degree y root f)
  have bound : finrank ℝ V ≤ Fintype.card (ι → Fin D) := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_card]
    exact Fintype.card_range_le _
  rwa [eq,finrank_top,finrank_pi,Fintype.card_fun,Fintype.card_fin] at bound

end
end MatrixCompletion.Nonadaptive
