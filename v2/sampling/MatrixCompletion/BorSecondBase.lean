import MatrixCompletion.BorUnique
import MatrixCompletion.HigherEntropy

/-! # Measurability tools for the second observation batch -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory ProbabilityTheory
attribute [local instance] rectMatSpace rectMatSingleton
  UniqueObservation.matBorel UniqueObservation.matLC UniqueObservation.matSC
variable {n m r : ℕ}

open private UniqueObservation.sigma_inter UniqueObservation.sigma_open
  UniqueObservation.sigma_closed UniqueObservation.sigma_measurable from MatrixCompletion.BorUnique in
/-- A candidate passes the rank and score tests on a Borel set. -/
theorem measurable_profile (r : ℕ) (z : Scores n m) :
    MeasurableSet {Y : Mat n m | ∃ S : CompactSVD Y r, scores S = z} := by
  let T := Mat n r × Mat m r × (Fin r → ℝ)
  let U : T → Mat n r := Prod.fst
  let V : T → Mat m r := fun p => p.2.1
  let d : T → Fin r → ℝ := fun p => p.2.2
  have cu : Continuous U := continuous_fst
  have cv : Continuous V := continuous_fst.comp continuous_snd
  have cd : Continuous d := continuous_snd.comp continuous_snd
  let s (p : T) : Scores n m :=
    (fun i => ∑ j, (U p i j)^2, fun i => ∑ j, (V p i j)^2)
  have cs : Continuous s := by
    exact Continuous.prodMk
      (continuous_pi fun i => continuous_finset_sum _ fun j _ => (cu.matrix_elem i j).pow 2)
      (continuous_pi fun i => continuous_finset_sum _ fun j _ => (cv.matrix_elem i j).pow 2)
  let C : Set T := ({p | (U p).transpose * U p = 1} ∩
    {p | (V p).transpose * V p = 1}) ∩ {p | s p = z}
  let O : Set T := {p | ∀ i, 0 < d p i}
  let X (p : T) := U p * Matrix.diagonal (d p) * (V p).transpose
  have cx : Continuous X := (cu.matrix_mul cd.matrix_diagonal).matrix_mul cv.matrix_transpose
  have closed : IsClosed C :=
    ((isClosed_eq (cu.matrix_transpose.matrix_mul cu) continuous_const).inter
      (isClosed_eq (cv.matrix_transpose.matrix_mul cv) continuous_const)).inter
        (isClosed_eq cs continuous_const)
  have op : IsOpen O := by
    unfold O
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp cd)
  have eq : {Y : Mat n m | ∃ S : CompactSVD Y r, scores S = z} = X '' (C ∩ O) := by
    ext Y
    constructor
    · rintro ⟨S,h⟩
      exact ⟨(S.U,S.V,S.σ),⟨⟨⟨S.orthU,S.orthV⟩,h⟩,S.positive⟩,S.reconstruct.symm⟩
    · rintro ⟨p,⟨⟨⟨gu,gv⟩,eq⟩,pos⟩,rfl⟩
      exact ⟨⟨U p,V p,d p,gu,gv,pos,rfl⟩,eq⟩
  rw [eq]
  exact UniqueObservation.sigma_measurable
    ((UniqueObservation.sigma_inter (UniqueObservation.sigma_closed closed)
      (UniqueObservation.sigma_open op)).image cx)

namespace BorSecond

/-- A law indexed by a finite observable code, followed by a measurable
transformation depending on the record, gives a Markov kernel. -/
theorem recode {ι : Type} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    (code : Mat n m → ι) (mc : Measurable code) (law : ι → ProbabilityMeasure (Mat n m))
    (out : Mat n m × Mat n m → Mat n m) (mo : Measurable out) :
    ∃ A : BorRule n m, ∀ Y Z : Mat n m,
      (law (code Y) : Measure (Mat n m)).real {Z} ≤ (A.kernel Y).real {out (Y,Z)} := by
  let μ (Y : Mat n m) : Measure (Mat n m) := law (code Y)
  have mm : Measurable μ :=
    (measurable_of_countable (fun i => (law i : Measure (Mat n m)))).comp mc
  have prob (Y : Mat n m) : IsProbabilityMeasure (μ Y) := by unfold μ; infer_instance
  let K : BorRule n m := ⟨⟨μ,mm⟩,⟨prob⟩⟩
  letI : IsMarkovKernel K.kernel := K.markov
  let f (Y Z : Mat n m) := out (Y,Z)
  have mf (Y : Mat n m) : Measurable (f Y) := mo.comp measurable_prodMk_left
  let ν (Y : Mat n m) := (μ Y).map (f Y)
  have mn : Measurable ν := by
    apply Measure.measurable_of_measurable_coe
    intro S hs
    simp only [ν, Measure.map_apply (mf _) hs]
    exact Kernel.measurable_kernel_prodMk_left (κ:=K.kernel) (mo hs)
  have np (Y : Mat n m) : IsProbabilityMeasure (ν Y) := by
    haveI := prob Y
    exact Measure.isProbabilityMeasure_map (mf Y).aemeasurable
  refine ⟨⟨⟨ν,mn⟩,⟨np⟩⟩,fun Y Z => ?_⟩
  change (μ Y).real {Z} ≤ (ν Y).real {out (Y,Z)}
  haveI := prob Y
  unfold ν Measure.real
  rw [Measure.map_apply (mf Y) (measurableSet_singleton _)]
  exact measureReal_mono (Set.singleton_subset_iff.mpr rfl)

end BorSecond
end
end MatrixCompletion.Nonadaptive
