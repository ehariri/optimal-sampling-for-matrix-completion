import Fast.GaussianBase
import Fast.MaskAverage
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Probability bounds for a standard Gaussian power start

The product law is over independent entries arranged by columns. The
energy tail follows from an exact second moment. For the singular-value
tail, a small image of a unit vector forces some column close to the span
of the rest. After conditioning on those other columns, projection onto
any one unit normal has exactly the standard one-dimensional Gaussian law.
The resulting constants suffice for the occupied-scale union bound.
-/

open scoped RealInnerProductSpace InnerProduct ENNReal NNReal
open ContinuousLinearMap Fast.Recovery Fast.Numerics MeasureTheory ProbabilityTheory
noncomputable section
namespace Fast.Gaussian

variable {n r : ℕ}

/-- The standard normal distribution with mean zero and variance one. -/
abbrev std := gaussianReal 0 1
abbrev columnLaw (n : ℕ) := Measure.pi fun _ : Fin n => std
/-- Independent real standard Gaussian entries, organized as `r` columns. -/
abbrev law (n r : ℕ) := Measure.pi fun _ : Fin r => columnLaw n

theorem entryLaw (j : Fin r) (i : Fin n) :
    MeasurePreserving (fun g : Draw n r => g j i) (law n r) std :=
  (measurePreserving_eval (fun _ : Fin n => std) i).comp
    (measurePreserving_eval (fun _ : Fin r => columnLaw n) j)

theorem second_moment : ∫ x, x^2 ∂std = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa [id_def, integral_id_gaussianReal] using h

theorem entry_second_moment (j : Fin r) (i : Fin n) :
    ∫ g, (g j i)^2 ∂law n r = 1 := by
  have h := entryLaw j i
  have hh := integral_map h.aemeasurable (f := fun x : ℝ => x^2) (by fun_prop)
  rw [h.map_eq, second_moment] at hh
  exact hh.symm

theorem entry_sq_integrable (j : Fin r) (i : Fin n) :
    Integrable (fun g => (g j i)^2) (law n r) :=
  (entryLaw j i).integrable_comp_of_integrable
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable_sq

theorem col_energy_integrable (j : Fin r) :
    Integrable (fun g => ∑ i, (g j i)^2) (law n r) :=
  integrable_finset_sum _ (f := fun (i : Fin n) (g : Draw n r) => (g j i)^2)
    (fun i _ => entry_sq_integrable j i)

theorem energy_integrable : Integrable energy (law n r) :=
  integrable_finset_sum _ (f := fun (j : Fin r) (g : Draw n r) => ∑ i, (g j i)^2)
    (fun j _ => col_energy_integrable j)

theorem expected_energy : ∫ g, energy g ∂law n r = (r:ℝ) * n := by
  unfold energy
  rw [integral_finset_sum _ (f := fun (j : Fin r) (g : Draw n r) => ∑ i, (g j i)^2)
    (fun j _ => col_energy_integrable j)]
  have h (j : Fin r) : (∫ g, ∑ i, (g j i)^2 ∂law n r) = n := by
    rw [integral_finset_sum _ (f := fun (i : Fin n) (g : Draw n r) => (g j i)^2)
    (fun i _ => entry_sq_integrable j i)]
    simp [entry_second_moment]
  simp [h]

theorem energy_tail (hn : 2 ≤ n) (hr : r ≤ n) :
    (law n r).real {g | (n:ℝ)^40 ≤ energy g} ≤ 1 / (n:ℝ)^38 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun g => show 0 ≤ energy g from
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (energy_integrable (n := n) (r := r)) ((n:ℝ)^40)
  rw [expected_energy] at he
  apply le_of_mul_le_mul_left _ (pow_pos hn' 40)
  exact he.trans ((mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ n by exact_mod_cast hr)
    hn'.le).trans_eq (by field_simp))

theorem block_tail (hn : 2 ≤ n) (hr : r ≤ n) :
    (law n r).real {g | (n:ℝ)^20 < ‖block g‖} ≤ 1 / (n:ℝ)^38 := by
  refine (measureReal_mono ?_).trans (energy_tail hn hr)
  intro g hg
  change (n : ℝ)^40 ≤ energy g
  apply le_of_not_gt
  intro h
  exact not_le_of_gt hg (block_norm_le _ (by positivity) (h.le.trans_eq (by ring)))

theorem std_density (x : ℝ) : gaussianPDF 0 1 x ≤ 1 := by
  apply ENNReal.ofReal_le_one.mpr
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  exact mul_le_one₀ (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr
    (by linarith [Real.pi_gt_three]))) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))

theorem std_interval {t : ℝ} (ht : 0 ≤ t) : std.real (Set.Ioo (-t) t) ≤ 2*t := by
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [gaussianReal_apply _ one_ne_zero]
  refine (lintegral_mono (g := fun _ => 1) std_density).trans ?_
  rw [lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- Every fixed unit projection of one column has the standard real
Gaussian law. No independence of the entries after projection is needed. -/
theorem projection (v : Row n) (hv : ‖v‖ = 1) :
    MeasurePreserving (fun z => ⟪v, col z⟫) (columnLaw n) std := by
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i z => v i * z i
  let d : Fin n → ℝ≥0 := fun i => ⟨(v i)^2, sq_nonneg _⟩
  have hm (i : Fin n) : Measurable (X i) := (measurable_pi_apply i).const_mul _
  have hi : iIndepFun X (columnLaw n) :=
    iIndepFun_pi (X := fun i (z : ℝ) => v i * z) (μ := fun _ => std)
      (fun i => (measurable_id'.const_mul _).aemeasurable)
  have hX (i : Fin n) : (columnLaw n).map (X i) = gaussianReal 0 (d i) := by
    have hm' : MeasurePreserving (fun z : Fin n → ℝ => z i) (columnLaw n) std :=
      measurePreserving_eval (fun _ : Fin n => std) i
    change (columnLaw n).map ((v i * ·) ∘ (fun z : Fin n → ℝ => z i)) = _
    rw [← Measure.map_map (measurable_id'.const_mul _) hm'.measurable, hm'.map_eq,
      gaussianReal_map_const_mul, mul_zero, mul_one]
  have hs (s : Finset (Fin n)) :
      (columnLaw n).map (∑ i ∈ s, X i) = gaussianReal 0 (∑ i ∈ s, d i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, gaussianReal_zero_var]
      change (columnLaw n).map (fun _ => (0:ℝ)) = Measure.dirac 0
      simp [Measure.map_const]
    | @insert i s hi' ih =>
      rw [Finset.sum_insert hi', Finset.sum_insert hi']
      simpa only [add_zero] using gaussianReal_add_gaussianReal_of_indepFun
        (hi.indepFun_finset_sum_of_notMem hm hi').symm (hX i) ih
  have hd : ∑ i, d i = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_sum, NNReal.coe_one]
    have hv' := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow] at hv'
    simpa [d] using hv'.symm
  have he : (fun z => ⟪v, col z⟫) = ∑ i, X i := by
    ext z
    simp [PiLp.inner_apply, RCLike.inner_apply, Finset.sum_apply, col, X, mul_comm]
  refine ⟨?_, ?_⟩
  · exact (continuous_const.inner (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))).measurable
  · rw [he, hs, hd]

theorem slab (v : Row n) (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (columnLaw n).real {z | |⟪v, col z⟫| < t} ≤ 2*t := by
  have hp := (projection v hv).measureReal_preimage
    (measurableSet_Ioo (a := -t) (b := t)).nullMeasurableSet
  simpa [Set.preimage, abs_lt] using hp.le.trans (std_interval ht)

theorem fiber_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (X × Y)} (hE : MeasurableSet E) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ y, μ.real {x | (x,y) ∈ E} ≤ p) : (μ.prod ν).real E ≤ p := by
  apply ENNReal.toReal_le_of_le_ofReal hp
  rw [Measure.prod_apply_symm hE]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal p) fun y => ?_).trans ?_
  · have he := ENNReal.ofReal_le_ofReal (h y)
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
    exact he
  · simp

/-- The projected column may be tested against a different unit normal
in each section, since the event itself is measurable before disintegration. -/
theorem smallColumn_tail (V : Block n r) (hV : Ortho V) (j : Fin r) {t : ℝ} (ht : 0 ≤ t) :
    (law n r).real (smallColumn V j t) ≤ 2*t := by
  cases r with
  | zero => exact j.elim0
  | succ k =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Fin n → ℝ) j
    have hp : MeasurePreserving e.symm ((columnLaw n).prod (law n k)) (law n (k+1)) :=
      MeasurePreserving.symm e (measurePreserving_piFinSuccAbove (fun _ => columnLaw n) j)
    have hm := (smallColumn_open V j t).measurableSet
    rw [← hp.measureReal_preimage hm.nullMeasurableSet]
    refine fiber_bound (hm.preimage hp.measurable) (by positivity) fun y => ?_
    obtain ⟨u,hu,hu'⟩ := unit_normal (fun i => (V†) (col (y i)))
    refine (measureReal_mono ?_).trans (slab (V u) ((hV u).trans hu) ht)
    intro z hz
    have hj : e.symm (z,y) j = z := congrArg Prod.fst (e.apply_symm_apply (z,y))
    have hi (i : Fin k) : e.symm (z,y) (j.succAbove i) = y i :=
      congrArg (fun w => w.2 i) (e.apply_symm_apply (z,y))
    have hu'' (i : Fin k) : ⟪u, (V†) (col (e.symm (z,y) (j.succAbove i)))⟫ = 0 := by
      rw [hi]
      exact hu' i
    have hs := smallColumn_slab V j t u hu (e.symm (z,y)) hu'' hz
    rw [hj] at hs
    exact hs

/-- A small singular value of the square projected block. -/
theorem minimum_tail (V : Block n r) (hV : Ortho V) {a : ℝ} (ha : 0 ≤ a) :
    (law n r).real {g | ∃ x : Row r, ‖((V†).comp (block g)) x‖ < a * ‖x‖} ≤
      r * (2 * (Real.sqrt r * a)) := by
  refine (measureReal_mono (smallColumn_cover V ha)).trans
    ((measureReal_iUnion_fintype_le _).trans ?_)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    smallColumn_tail V hV j (show 0 ≤ Real.sqrt r * a by positivity))
  simpa using h

theorem budget (hn : 2 ≤ n) (hr : r ≤ n) :
    1 / (n:ℝ)^38 + r * (2 * (Real.sqrt r * (1 / (n:ℝ)^30))) ≤ 1 / (n:ℝ)^20 := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n:ℝ) := by linarith
  have h0 : 0 < (n:ℝ) := by linarith
  have hr' : (r:ℝ) ≤ n := by exact_mod_cast hr
  have hs : Real.sqrt r ≤ n := Real.sqrt_le_iff.mpr ⟨h0.le, hr'.trans (by nlinarith)⟩
  have h38 : 1 / (n:ℝ)^38 ≤ 1 / (n:ℝ)^28 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide))
  have h8 : (3 : ℝ) ≤ (n:ℝ)^8 :=
    (show (3:ℝ) ≤ (2:ℝ)^8 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hn' _)
  calc
    _ ≤ 1 / (n:ℝ)^28 + n * (2 * ((n:ℝ) * (1 / (n:ℝ)^30))) := by gcongr
    _ = 3 / (n:ℝ)^28 := by field_simp; ring
    _ ≤ (n:ℝ)^8 / (n:ℝ)^28 := by gcongr
    _ = _ := by field_simp

/-- The two deterministic inequalities needed for the power sketch. -/
def Good (V : Block n r) (g : Draw n r) : Prop :=
  ‖block g‖ ≤ (n:ℝ)^20 ∧
    ∀ x : Row r, (1 / (n:ℝ)^30) * ‖x‖ ≤ ‖((V†).comp (block g)) x‖

/-- Failure is open jointly in the frame and in the fresh draw. -/
theorem open_failure : IsOpen {p : Draw n r × Block n r | ¬Good p.2 p.1} := by
  simp only [Good, not_and_or, not_forall, not_le, Set.setOf_or, Set.setOf_exists]
  apply IsOpen.union (isOpen_lt continuous_const (continuous_block.comp continuous_fst).norm)
  apply isOpen_iUnion
  intro x
  have hav : Continuous (fun p : Draw n r × Block n r => p.2†) :=
    adjoint.continuous.comp continuous_snd
  have hx : Continuous (fun p : Draw n r × Block n r => block p.1 x) :=
    (continuous_block.comp continuous_fst).clm_apply continuous_const
  exact isOpen_lt (hav.clm_apply hx).norm continuous_const

/-- Joint failure probability for the starting block and its projection. -/
theorem failure (hn : 2 ≤ n) (hr : r ≤ n) (V : Block n r) (hV : Ortho V) :
    (law n r).real {g | ¬Good V g} ≤ 1 / (n:ℝ)^20 := by
  simp only [Good, not_and_or, not_forall, not_le, Set.setOf_or]
  exact (measureReal_union_le _ _).trans ((add_le_add (block_tail hn hr)
    (minimum_tail V hV (by positivity))).trans (budget hn hr))

theorem Good.inverse {V : Block n r} {g : Draw n r} (hg : Good V g) (hn : 2 ≤ n) :
    ∃ J : Sq r, ‖J‖ ≤ (n:ℝ)^30 ∧
      ((V†).comp (block g)).comp J = ContinuousLinearMap.id ℝ (Row r) :=
  rightInverse hn V (block g) hg.2

/-- Equivalent upper bound phrased using the right inverse of the projected block. -/
theorem inverse_failure (hn : 2 ≤ n) (hr : r ≤ n) (V : Block n r) (hV : Ortho V) :
    (law n r).real {g | ¬(‖block g‖ ≤ (n:ℝ)^20 ∧ ∃ J : Sq r, ‖J‖ ≤ (n:ℝ)^30 ∧
      ((V†).comp (block g)).comp J = ContinuousLinearMap.id ℝ (Row r))} ≤ 1 / (n:ℝ)^20 := by
  refine (measureReal_mono ?_).trans (failure hn hr V hV)
  exact fun _ h hg => h ⟨hg.1, hg.inverse hn⟩

end Fast.Gaussian
