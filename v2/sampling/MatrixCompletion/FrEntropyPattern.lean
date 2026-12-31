import MatrixCompletion.BorUnique
import MatrixCompletion.BorSecondBase

/-! # Measurability tools for the second observation batch -/
namespace MatrixCompletion.Nonadaptive.FrPattern
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory ProbabilityTheory
attribute [local instance] rectMatSpace rectMatSingleton
  UniqueObservation.matBorel UniqueObservation.matLC UniqueObservation.matSC
variable {n m r N : ℕ}

open private UniqueObservation.sigma_inter UniqueObservation.sigma_open
  UniqueObservation.sigma_closed UniqueObservation.sigma_measurable from MatrixCompletion.BorUnique in
/-- A candidate passes the rank and score tests on a Borel set. -/
theorem measurable_profile (r : ℕ) (z : Scores n m) :
    MeasurableSet {Y : Mat n m | ∃ S : CompactSVD Y r, scores S ≤ z} := by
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
    {p | (V p).transpose * V p = 1}) ∩ {p | s p ≤ z}
  let O : Set T := {p | ∀ i, 0 < d p i}
  let X (p : T) := U p * Matrix.diagonal (d p) * (V p).transpose
  have cx : Continuous X := (cu.matrix_mul cd.matrix_diagonal).matrix_mul cv.matrix_transpose
  have closed : IsClosed C :=
    ((isClosed_eq (cu.matrix_transpose.matrix_mul cu) continuous_const).inter
      (isClosed_eq (cv.matrix_transpose.matrix_mul cv) continuous_const)).inter
        (isClosed_le cs continuous_const)
  have op : IsOpen O := by
    unfold O
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp cd)
  have eq : {Y : Mat n m | ∃ S : CompactSVD Y r, scores S ≤ z} = X '' (C ∩ O) := by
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

abbrev Slots (n m N : ℕ) := Fin N → Mat n m
abbrev Pattern (n m N : ℕ) :=
  (Fin N → Bool) × (Sample n m → Fin N → Fin N → Bool)

private def bit (P : Prop) : Bool := if P then true else false

private theorem bit_true {P : Prop} : bit P = true ↔ P := by by_cases h : P <;> simp [bit,h]

private theorem measurable_bit {E : Type} [MeasurableSpace E] {P : E → Prop}
    (h : MeasurableSet {x | P x}) : Measurable (fun x => bit (P x)) :=
  Measurable.ite h measurable_const measurable_const

def pattern (r : ℕ) (z : Scores n m) (U : Slots n m N) : Pattern n m N :=
  (fun i => bit (∃ S : CompactSVD (U i) r, scores S ≤ z),
    fun T i j => bit (sampleProj T (U i) = sampleProj T (U j)))

def rep (r : ℕ) (z : Scores n m) (c : Pattern n m N) : Slots n m N :=
  if h : ∃ U : Slots n m N, pattern r z U = c then h.choose else 0

variable {z : Scores n m}

private theorem same (U : Slots n m N) :
    pattern r z (rep r z (pattern r z U)) = pattern r z U := by
  have h : ∃ W, pattern r z W = pattern r z U := ⟨U,rfl⟩
  unfold rep
  rw [dif_pos h]
  exact h.choose_spec

theorem valid (U : Slots n m N) (i : Fin N) (S : CompactSVD (U i) r) (hs : scores S ≤ z) :
    ∃ V : CompactSVD (rep r z (pattern r z U) i) r, scores V ≤ z := by
  apply bit_true.mp
  change (pattern r z (rep r z (pattern r z U))).1 i = true
  rw [same]
  exact bit_true.mpr ⟨S,hs⟩

theorem agrees (r : ℕ) (z : Scores n m) (U : Slots n m N) (T : Sample n m) (i j : Fin N) :
    sampleProj T (rep r z (pattern r z U) i) = sampleProj T (rep r z (pattern r z U) j) ↔
    sampleProj T (U i) = sampleProj T (U j) := by
  refine bit_true.symm.trans (Iff.trans ?_ bit_true)
  change (pattern r z (rep r z (pattern r z U))).2 T i j = true ↔
    (pattern r z U).2 T i j = true
  rw [same]

theorem pattern_measurable (r : ℕ) (z : Scores n m) (U : Mat n m → Slots n m N)
    (mU : ∀ i, Measurable fun Y => U Y i) :
    Measurable (fun Y => pattern r z (U Y)) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun i => ?_)
    (measurable_pi_iff.mpr fun T => measurable_pi_iff.mpr fun i =>
      measurable_pi_iff.mpr fun j => ?_)
  · exact measurable_bit ((measurable_profile r z).preimage (mU i))
  · exact measurable_bit (measurableSet_eq_fun ((measurable_projection T).comp (mU i))
      ((measurable_projection T).comp (mU j)))

private def pick (hN : 0 < N) (b : Fin N → Bool) : Fin N :=
  if h : ∃ i, b i = true then h.choose else ⟨0,hN⟩

private theorem picked (hN : 0 < N) (b : Fin N → Bool) (i : Fin N) (hi : b i = true) :
    b (pick hN b) = true := by
  have h : ∃ j, b j = true := ⟨i,hi⟩
  unfold pick
  rw [dif_pos h]
  exact h.choose_spec

/-- Transport a family of strategies, one per pattern, to the actual
observations, simultaneously for every possible true slot. -/
theorem transport (r : ℕ) (z : Scores n m) (hN : 0 < N)
    (U : Mat n m → Slots n m N) (mU : ∀ i, Measurable fun Y => U Y i)
    (D : Pattern n m N → RectDecoder (Sample n m) n m) (T : Sample n m) :
    ∃ A : BorRule n m, ∀ Y i, sampleProj T (U Y i) = sampleProj T Y →
      let c := pattern r z (U Y)
      let Z := rep r z c i
      (D c T (sampleProj T Z) : Measure (Mat n m)).real {Z} ≤ (A.kernel Y).real {U Y i} := by
  let c (Y) := pattern r z (U Y)
  let hit (Y) (i) := bit (sampleProj T (U Y i) = sampleProj T Y)
  let j (Y) := pick hN (hit Y)
  have mc : Measurable c := pattern_measurable r z U mU
  have mj : Measurable j := by
    refine (measurable_of_countable (pick hN)).comp (measurable_pi_iff.mpr fun i => ?_)
    exact measurable_bit (measurableSet_eq_fun ((measurable_projection T).comp (mU i))
      (measurable_projection T))
  let code (Y) := (c Y,j Y)
  let μ (p : Pattern n m N × Fin N) := D p.1 T (sampleProj T (rep r z p.1 p.2))
  let label (p : Pattern n m N × Mat n m) :=
    pick hN (fun i => bit (rep r z p.1 i = p.2))
  have ml : Measurable label := by
    refine (measurable_of_countable (pick hN)).comp (measurable_pi_iff.mpr fun i => ?_)
    exact measurable_bit (measurableSet_eq_fun
      ((measurable_of_countable fun a : Pattern n m N => rep r z a i).comp measurable_fst)
      measurable_snd)
  let out (p : Mat n m × Mat n m) := U p.1 (label (c p.1,p.2))
  have mo : Measurable out := by
    have m : Measurable (fun p : Mat n m × Fin N => U p.1 p.2) :=
      measurable_from_prod_countable_left mU
    exact m.comp (measurable_fst.prodMk
      (ml.comp ((mc.comp measurable_fst).prodMk measurable_snd)))
  obtain ⟨A,ha⟩ := BorSecond.recode code (mc.prodMk mj) μ out mo
  refine ⟨A,fun Y i yes => ?_⟩
  let Z := rep r z (c Y) i
  have chosen : sampleProj T (U Y (j Y)) = sampleProj T Y :=
    bit_true.mp (picked hN (hit Y) i (bit_true.mpr yes))
  have sel : sampleProj T (rep r z (c Y) (j Y)) = sampleProj T Z :=
    (agrees r z (U Y) T _ _).mpr (chosen.trans yes.symm)
  have sameLabel : rep r z (c Y) (label (c Y,Z)) = Z :=
    bit_true.mp (picked hN (fun l => bit (rep r z (c Y) l = Z)) i (bit_true.mpr rfl))
  have recover : out (Y,Z) = U Y i := by
    have proj := (agrees r z (U Y) univ (label (c Y,Z)) i).mp
      (congrArg (sampleProj univ) sameLabel)
    have full (X : Mat n m) : sampleProj univ X = X := by ext a b; simp [sampleProj]
    rw [full,full] at proj
    exact proj
  have b := ha Y Z
  change (D (c Y) T (sampleProj T (rep r z (c Y) (j Y))) :
    Measure (Mat n m)).real {Z} ≤ (A.kernel Y).real {out (Y,Z)} at b
  rw [sel,recover] at b
  exact b

end
end MatrixCompletion.Nonadaptive.FrPattern
