import Mathlib

/-! # Simultaneous compression of finitely many injective derivatives

One linear projection onto the input dimension suffices at all the chosen
solutions. At each step the excluded scalars lie in finite spectra or
their reciprocal images.
-/
namespace MatrixCompletion.Nonadaptive
open Finset Classical Filter
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private theorem bor_pencil (A B : E →ₗ[ℝ] E) (inj : Function.Injective A ∨ Function.Injective B) :
    ∀ᶠ t : ℝ in cofinite, Function.Injective (A + t • B : E →ₗ[ℝ] E) := by
  rcases inj with ha | hb
  · obtain ⟨R,hR⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
    let T : Module.End ℝ E := R.comp B
    have ev : ∀ᶠ t : ℝ in cofinite, ¬ T.HasEigenvalue (-t⁻¹) := by
      rw [eventually_cofinite]
      simp only [not_not]
      exact T.finite_hasEigenvalue.preimage (f:=fun t : ℝ => -t⁻¹)
        (neg_injective.comp inv_injective).injOn
    filter_upwards [ev] with t ht
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hRx : R (A x) = x := LinearMap.congr_fun hR x
    have eq := congrArg R hx
    simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,hRx,map_zero] at eq
    by_cases h : t = 0
    · simpa [h] using eq
    by_contra ne
    apply ht
    apply Module.End.hasEigenvalue_of_hasEigenvector (x:=x)
    refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_,ne⟩
    change R (B x) = _
    rw [neg_smul,← smul_neg,← eq_neg_of_add_eq_zero_right eq,inv_smul_smul₀ h]
  · obtain ⟨R,hR⟩ := B.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hb)
    let T : Module.End ℝ E := R.comp A
    have ev : ∀ᶠ t : ℝ in cofinite, ¬ T.HasEigenvalue (-t) := by
      rw [eventually_cofinite]
      simp only [not_not]
      exact T.finite_hasEigenvalue.preimage (f:=fun t : ℝ => -t) neg_injective.injOn
    filter_upwards [ev] with t ht
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hRx : R (B x) = x := LinearMap.congr_fun hR x
    have eq := congrArg R hx
    simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,hRx,map_zero] at eq
    by_contra ne
    apply ht
    apply Module.End.hasEigenvalue_of_hasEigenvector (x:=x)
    refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_,ne⟩
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left eq

omit [FiniteDimensional ℝ F] in
private theorem compress_linear {α : Type} (S : Finset α) (L : α → E →ₗ[ℝ] F)
    (inj : ∀ z ∈ S, Function.Injective (L z)) :
    ∃ P : F →ₗ[ℝ] E, ∀ z ∈ S, Function.Injective (P.comp (L z)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert z S _ ih =>
    obtain ⟨P,hold⟩ := ih (fun x hx => inj x (mem_insert_of_mem hx))
    obtain ⟨Q,hQ⟩ := (L z).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (inj z (mem_insert_self _ _)))
    have ev : ∀ᶠ t : ℝ in cofinite, ∀ x ∈ insert z S,
        Function.Injective ((P + t • Q).comp (L x)) := by
      apply (eventually_all_finite (insert z S).finite_toSet).mpr
      intro x hx
      exact bor_pencil (P.comp (L x)) (Q.comp (L x)) (by
        rcases mem_insert.mp hx with rfl | h
        · right; rw [hQ]; exact Function.injective_id
        exact Or.inl (hold _ h))
    obtain ⟨t,ok⟩ := ev.exists
    exact ⟨_,ok⟩

/-- A common linear projection makes all the selected solution derivatives
surjective without increasing the number of equations beyond the input dimension. -/
theorem bor_compress (S : Finset E) (f : E → F)
    (reg : ∀ z ∈ S, ∃ L : E →L[ℝ] F, HasStrictFDerivAt f L z ∧ Function.Injective L) :
    ∃ P : F →L[ℝ] E, ∀ z ∈ S, ∃ L : E →L[ℝ] E,
      HasStrictFDerivAt (fun x => P (f x)) L z ∧ Function.Surjective L := by
  let L (z : E) := fderiv ℝ f z
  have hL z (hz : z ∈ S) : HasStrictFDerivAt f (L z) z ∧ Function.Injective (L z) := by
    obtain ⟨M,hM,inj⟩ := reg z hz
    unfold L
    rw [hM.hasFDerivAt.fderiv]
    exact ⟨hM,inj⟩
  obtain ⟨P,ok⟩ := compress_linear S (fun z => (L z).toLinearMap) (fun z hz => (hL z hz).2)
  refine ⟨P.toContinuousLinearMap,fun z hz => ⟨P.toContinuousLinearMap.comp (L z),?_,?_⟩⟩
  · exact (P.toContinuousLinearMap.hasStrictFDerivAt).comp z (hL z hz).1
  · exact LinearMap.surjective_of_injective (ok z hz)

end MatrixCompletion.Nonadaptive
