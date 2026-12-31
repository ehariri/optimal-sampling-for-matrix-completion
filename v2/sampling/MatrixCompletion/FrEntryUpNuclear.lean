import MatrixCompletion.BorUnique

/-! # A Borel implementation of nuclear norm minimization

The set of all minimizers on their own observation fibers is closed.
Its projection onto each unambiguous observation admits a Borel inverse.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax MeasureTheory ProbabilityTheory
attribute [local instance] rectMatSpace rectMatSingleton

variable {n m : ℕ}
private theorem nuc_difference (X Y : Mat n m) :
    nuclearNorm X - nuclearNorm Y ≤ ∑ i, ∑ j, |X i j - Y i j| := by
  rw [sub_le_iff_le_add]
  refine csSup_le ⟨_,0,operatorNormLE_zero zero_le_one,rfl⟩ ?_
  rintro _ ⟨A,hA,rfl⟩
  apply le_trans _ (add_le_add le_rfl (pairing_le_nuclearNorm hA Y))
  rw [← sub_le_iff_le_add]
  unfold frobeniusInner
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sub]
  have hcol := hA.2 (fun k => if k = j then 1 else 0)
  simp [mul_ite, ite_pow] at hcol
  have unit := (sq_le_one_iff_abs_le_one _).mp
    ((single_le_sum (fun k _ => sq_nonneg (A k j)) (mem_univ i)).trans hcol)
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) unit))

theorem fr_continuous_nuclear : Continuous (nuclearNorm : Mat n m → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro Y
  let f (X : Mat n m) := ∑ i, ∑ j, |X i j - Y i j|
  have hf : Continuous f := continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    ((continuous_id.matrix_elem i j).sub continuous_const).abs
  have hy : f Y = 0 := by simp [f]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun X => nuclearNorm Y - f X) (h := fun X => nuclearNorm Y + f X)
  · simpa only [hy,sub_zero] using (continuous_const (y:=nuclearNorm Y) |>.sub hf).tendsto Y
  · simpa only [hy,add_zero] using (continuous_const (y:=nuclearNorm Y) |>.add hf).tendsto Y
  · intro X
    have h : nuclearNorm Y - nuclearNorm X ≤ f X := by
      simpa only [f,abs_sub_comm (Y _ _) (X _ _)] using nuc_difference Y X
    exact sub_le_comm.mp h
  · intro X
    exact sub_le_iff_le_add'.mp (nuc_difference X Y)

local instance matBorel : BorelSpace (Mat n m) :=
  inferInstanceAs (BorelSpace (Fin n → Fin m → ℝ))
local instance matLC : LocallyCompactSpace (Mat n m) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin m → ℝ))
local instance matSC : SecondCountableTopology (Mat n m) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin m → ℝ))

/-- The rule is independent of the rank and of any supplied bounds. -/
theorem fr_bor_nuclear (Ω : Sample n m) :
    ∃ A : BorRule n m, ∀ X : Mat n m, UniqueRecovery Ω X → A.success Ω X = 1 := by
  let K := {X : Mat n m | ∀ Z : Mat n m, AgreesOn Ω Z 0 → nuclearNorm X ≤ nuclearNorm (X+Z)}
  have closed : IsClosed K := by
    unfold K
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun Z => isClosed_iInter fun _ =>
      isClosed_le fr_continuous_nuclear (fr_continuous_nuclear.comp
        (continuous_id.add continuous_const))
  have hc : IsSigmaCompact K :=
    isSigmaCompact_univ.of_isClosed_subset closed (Set.subset_univ _)
  obtain ⟨g,mg,good⟩ := UniqueObservation.selector K hc _ (UniqueObservation.continuous_projection Ω)
  let A : BorRule n m := ⟨Kernel.deterministic g mg,inferInstance⟩
  refine ⟨A,fun X uniq => ?_⟩
  have eq : g (sampleProj Ω X) = X := by
    apply good X
    · intro Z hZ
      by_cases h : X+Z = X
      · exact le_of_eq (congrArg nuclearNorm h.symm)
      refine (uniq _ ?_ h).le
      intro e he
      simp only [Matrix.add_apply,hZ e he,Matrix.zero_apply,add_zero]
    intro Y hY eq
    by_contra ne
    have agr : AgreesOn Ω Y X := by
      rintro ⟨i,j⟩ hij
      simpa [sampleProj,hij] using congrFun (congrFun eq i) j
    have h := hY (X-Y) (by
      intro e he
      simp only [Matrix.sub_apply, agr e he, sub_self, Matrix.zero_apply])
    rw [add_sub_cancel] at h
    exact (uniq _ agr ne).not_ge h
  simp [BorRule.success,A,Kernel.deterministic_apply,eq,Measure.real]

end
end MatrixCompletion.Nonadaptive
