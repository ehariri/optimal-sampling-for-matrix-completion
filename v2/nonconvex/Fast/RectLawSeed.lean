import Fast.RectLawBase
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Projection of the independent Gaussian stream
-/

open Fast.Gaussian MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace Fast.RectLaw
variable {n₂ N r : ℕ}

theorem column_law (f : Fin n₂ ↪ Fin N) :
    MeasurePreserving (fun z : Fin N → ℝ => fun i => z (f i)) (columnLaw N) (columnLaw n₂) := by
  have hi : iIndepFun (fun i (z : Fin N → ℝ) => z i) (columnLaw N) :=
    iIndepFun_pi (X := fun _ => id) (μ := fun _ => std) (fun _ => measurable_id.aemeasurable)
  have hj := hi.precomp f.injective
  have hm (i : Fin n₂) :
      MeasurePreserving (fun z : Fin N → ℝ => z (f i)) (columnLaw N) std :=
    measurePreserving_eval (fun _ : Fin N => std) _
  refine ⟨measurable_pi_lambda _ fun i => (hm i).measurable, ?_⟩
  have he := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mp hj
  refine he.trans ?_
  congr 1
  exact funext fun i => (hm i).map_eq

def draw (f : Fin n₂ ↪ Fin N) (g : Draw N r) : Draw n₂ r := fun j i => g j (f i)

theorem draw_law (f : Fin n₂ ↪ Fin N) :
    MeasurePreserving (draw (r := r) f) (law N r) (law n₂ r) := by
  have h := column_law f
  refine ⟨measurable_pi_lambda _ fun j => h.measurable.comp (measurable_pi_apply j), ?_⟩
  have he := Measure.pi_map_pi (μ := fun _ : Fin r => columnLaw N)
    (f := fun _ => fun z i => z (f i)) (fun _ => h.aemeasurable)
  simpa only [h.map_eq] using he

theorem continuous_seed (f : Fin n₂ ↪ Fin N) : Continuous (seed (r := r) f) := by
  unfold seed
  fun_prop

/-- Independence across entries, columns, and every step of the infinite
stream is preserved by restricting the coordinate maps. -/
theorem seed_law (f : Fin n₂ ↪ Fin N) :
    MeasurePreserving (seed (r := r) f) (sequenceLaw N r) (sequenceLaw n₂ r) := by
  have h := draw_law (r := r) f
  refine ⟨(continuous_seed _).measurable, ?_⟩
  have he := Measure.infinitePi_map_pi (fun _ : ℕ => law N r)
    (f := fun _ => draw f) (fun _ => h.measurable)
  simpa only [h.map_eq] using he

/-- Projection of a Borel event need not be Borel. Project a countable
family of compact subsets with masses tending to the full event mass.
The union of the images is measurable and loses no probability. -/
theorem project_good (f : Fin n₂ ↪ Fin N) {E : Set (Seed N r)} (hE : MeasurableSet E) :
    ∃ F : Set (Seed n₂ r), MeasurableSet F ∧ F ⊆ seed f '' E ∧
      (sequenceLaw N r).real E ≤ (sequenceLaw n₂ r).real F := by
  let μ := sequenceLaw N r
  let ν := sequenceLaw n₂ r
  let δ (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have hδ (k : ℕ) : 0 < δ k := by unfold δ; positivity
  haveI : μ.InnerRegular := InnerRegular_of_polishSpace μ
  have hK (k : ℕ) := hE.exists_isCompact_lt_add (measure_ne_top μ _)
    (ENNReal.ofReal_pos.mpr (hδ k)).ne'
  choose K hKs hKc hKm using hK
  let F := ⋃ k, seed f '' K k
  have hm : MeasurableSet F :=
    MeasurableSet.iUnion fun i => ((hKc i).image (continuous_seed f)).measurableSet
  refine ⟨F, hm, Set.iUnion_subset fun k => Set.image_mono (hKs k), ?_⟩
  change μ.real E ≤ ν.real F
  by_contra! hlt
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  have hx : μ.real (K k) ≤ ν.real F := by
    rw [← (seed_law f).measureReal_preimage hm.nullMeasurableSet]
    exact measureReal_mono (fun y hy => Set.mem_iUnion.mpr ⟨k, y,hy,rfl⟩)
  have hy := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ (K k), ENNReal.ofReal_ne_top⟩) (hKm k).le
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (hδ k).le] at hy
  change μ.real E ≤ μ.real (K k) + δ k at hy
  change δ k < _ at hk
  linarith only [hk,hx,hy]

end Fast.RectLaw
