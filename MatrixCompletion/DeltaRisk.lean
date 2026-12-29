import MatrixCompletion.DeltaBase
import MatrixCompletion.DeltaFlip

/-! # A necessary bound on the probability of exact recovery

On a nonempty mask we count all missed signs. On an empty mask an arbitrary
common positive scale can be chosen outside the atoms of every output law.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax MeasureTheory
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r : ℕ} {δ : ℝ} {w : Weight n m} {z : Scores n m}

private theorem target_ne_zero {X : Mat n m} (hr : 0 < r) (S : CompactSVD X r) :
    X ≠ 0 := by
  have h : S.U.transpose * X * S.V = Matrix.diagonal S.σ := by
    conv_lhs => lhs; rhs; rw [S.reconstruct]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, S.orthU, Matrix.one_mul,
      Matrix.mul_assoc, S.orthV, Matrix.mul_one]
  intro hX
  conv_lhs at h => lhs; rhs; rw [hX]
  rw [Matrix.mul_zero, Matrix.zero_mul] at h
  let j : Fin r := ⟨0,hr⟩
  exact (S.positive j).ne (by simpa using congrFun (congrFun h j) j)

private def changeScale {X : Mat n m} (S : CompactSVD X r) {c : ℝ} (hc : 0 < c) :
    CompactSVD (c • X) r :=
  ⟨S.U,S.V,c • S.σ,S.orthU,S.orthV,fun j => mul_pos hc (S.positive j),by
    conv_lhs => rw [S.reconstruct]
    rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]⟩

variable {ι : Type} [Fintype ι]

/-- One scale avoids the countable set of atoms simultaneously for all
records and all matrices in the family. -/
private theorem avoid_atoms {β : Type} [Fintype β] (A : RectDecoder β n m)
    (F : ι → Mat n m) (hne : ∀ b, F b ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ t b, (A t 0 : Measure (Mat n m)).real {c • F b} = 0 := by
  let bad (t : β) (b : ι) : Set ℝ :=
    {u | 0 < (A t 0 : Measure (Mat n m)) {Real.exp u • F b}}
  have cnt (t : β) (b : ι) : (bad t b).Countable := by
    have inj : Function.Injective (fun u => Real.exp u • F b) :=
      (smul_left_injective ℝ (hne b)).comp Real.exp_injective
    apply Measure.countable_meas_pos_of_disjoint_iUnion
      (As := fun u => {Real.exp u • F b}) (fun _ => measurableSet_singleton _)
    intro x y h
    exact Set.disjoint_singleton.mpr (inj.ne h)
  have cnt' : (⋃ t, ⋃ b, bad t b).Countable :=
    Set.countable_iUnion fun t => Set.countable_iUnion (cnt t)
  obtain ⟨u,hu⟩ : ∃ u : ℝ, u ∉ ⋃ t, ⋃ b, bad t b := by
    by_contra! h
    exact Set.not_countable_univ (cnt'.mono (fun a _ => h a))
  refine ⟨Real.exp u,Real.exp_pos _,fun t b => ?_⟩
  have h : u ∉ bad t b := fun h =>
    hu (Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨b,h⟩⟩)
  have h0 : (A t 0 : Measure (Mat n m)) {Real.exp u • F b} = 0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt h)
  rw [measureReal_def,h0,ENNReal.toReal_zero]

private theorem marginal_sum {β : Type} [Fintype β]
    (f : β → Sample n m) (p : β → ℝ)
    (law : ∀ E : Sample n m → Prop,
      chance w E = ∑ t, if E (f t) then p t else 0) (g : Sample n m → ℝ) :
    ∑ t, p t * g (f t) = ∑ Ω, w Ω * g Ω := by
  have atom (Ω : Sample n m) : w Ω = ∑ t, if f t = Ω then p t else 0 := by
    have ch : chance w (fun S => S = Ω) = ∑ t, if f t = Ω then p t else 0 := by
      have h := law (fun S => S = Ω)
      rw [h]
      refine sum_congr rfl fun t _ => ?_
      by_cases e : f t = Ω <;> simp [e]
    refine Eq.trans ?_ ch
    rw [chance, sum_eq_single Ω]
    · simp
    · exact fun i _ hi => if_neg hi
    · simp
  simp_rw [atom, sum_mul]
  rw [sum_comm (f := fun Ω t => _)]
  simp [ite_mul]

/-- A bound on the total success probability for each nonempty observation
gives a necessary condition on the mask marginal of any valid experiment. -/
theorem Solves.scale_bound [Nonempty ι] (ok : Solves r δ z w) (hr : 0 < r)
    (F : ι → Mat n m) (hz : ∀ b, ∃ S : CompactSVD (F b) r, scores S = z)
    (g : Sample n m → ℝ) (hg : g ∅ = 0)
    (bound : ∀ Ω, Ω ≠ ∅ → ∀ A : Mat n m → ProbabilityMeasure (Mat n m),
      ∀ c : ℝ, 0 < c →
      (∑ b, (A (sampleProj Ω (c • F b)) : Measure (Mat n m)).real {c • F b}) ≤
        (Fintype.card ι : ℝ) * g Ω) :
    1 - δ ≤ ∑ Ω, w Ω * g Ω := by
  obtain ⟨β,fin,f,p,hp,mass,law,A,hA⟩ := ok
  obtain ⟨c,hc,h0⟩ := avoid_atoms A F fun b => target_ne_zero hr (hz b).choose
  let hit (t : β) (b : ι) : ℝ :=
    (A t (sampleProj (f t) (c • F b)) : Measure (Mat n m)).real {c • F b}
  let N : ℝ := Fintype.card ι
  have each (t : β) : (∑ b, hit t b) ≤ N * g (f t) := by
    by_cases he : f t = ∅
    · have obs (X : Mat n m) : sampleProj ∅ X = 0 := by
        ext i j
        simp [sampleProj]
      simp only [hit, obs, h0, he, hg, mul_zero, sum_const_zero, le_refl]
    exact bound _ he (A t) c hc
  have input (b : ι) : 1 - δ ≤ ∑ t, p t * hit t b := by
    obtain ⟨S,hS⟩ := hz b
    have h : (∑ t, p t * (1 - hit t b)) ≤ δ := hA _ (changeScale S hc) hS
    simp only [mul_sub,mul_one,sum_sub_distrib,mass] at h
    exact sub_le_comm.mp h
  have hpN : 0 < N := by unfold N; positivity
  apply le_of_mul_le_mul_left _ hpN
  calc
    _ = ∑ _ : ι, (1 - δ) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ ∑ b, ∑ t, p t * hit t b := sum_le_sum fun b _ => input b
    _ = ∑ t, p t * ∑ b, hit t b := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ t, p t * (N * g (f t)) :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (each t) (hp t)
    _ = N * ∑ Ω, w Ω * g Ω := by
      rw [← marginal_sum f p law g, mul_sum]
      exact sum_congr rfl fun t _ => mul_left_comm _ _ _

theorem Solves.payoff_bound (ok : Solves r δ z w) (hr : 0 < r) (F : PairedInputs n m)
    (hz : ∀ b, ∃ S : CompactSVD (F.matrix b) r, scores S = z) :
    1 - δ ≤ ∑ Ω, w Ω * payoff F.cells Ω := by
  letI := F.count
  letI := F.inhabited
  refine ok.scale_bound hr F.matrix hz (payoff F.cells) (by simp [payoff]) ?_
  intro Ω hΩ A c hc
  rw [payoff, if_neg hΩ]
  exact paired_success F Ω A hc

theorem Solves.flat_payoff (ok : Solves r δ (flat n m r) w)
    (hn : 0 < n) (hm : 0 < m) (hr : 0 < r) (F : HiddenFamily n m r 1) :
    1 - δ ≤ ∑ Ω, w Ω * payoff F.cells Ω := by
  refine ok.payoff_bound hr F.toPairedInputs fun b => ?_
  obtain ⟨S,hi,_⟩ := F.admissible b
  exact ⟨S,scores_flat S hn hm hi⟩

/-- For distinct inputs the number of distinct observations bounds the
sum of the probabilities of correct answers on a nonempty mask. -/
theorem Solves.image_bound [Nonempty ι] (ok : Solves r δ z w) (hr : 0 < r)
    (F : ι → Mat n m) (hz : ∀ b, ∃ S : CompactSVD (F b) r, scores S = z)
    (inj : Function.Injective F) (g : Sample n m → ℝ) (hg : g ∅ = 0)
    (h : ∀ Ω, Ω ≠ ∅ → ((univ.image (fun b => sampleProj Ω (F b))).card:ℝ) ≤
      (Fintype.card ι : ℝ) * g Ω) :
    1 - δ ≤ ∑ Ω, w Ω * g Ω := by
  refine ok.scale_bound hr F hz g hg ?_
  intro Ω hΩ A c hc
  let obs (b : ι) := sampleProj Ω (F b)
  let Y := univ.image obs
  let Q (y : Mat n m) : Measure (Mat n m) := A (c • y)
  have scaled (b : ι) : sampleProj Ω (c • F b) = c • obs b := by
    ext i j
    by_cases he : (i,j) ∈ Ω <;> simp [obs,sampleProj,he]
  have one (y : Mat n m) : (∑ b, (Q y).real {c • F b}) ≤ 1 := by
    haveI : IsProbabilityMeasure (Q y) := (A _).prop
    have dis : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint
        (fun b => ({c • F b} : Set (Mat n m))) := by
      intro i _ j _ hij
      exact Set.disjoint_singleton.mpr ((smul_right_injective _ hc.ne').ne (inj.ne hij))
    rw [← measureReal_biUnion_finset (μ := Q y) dis (fun _ _ => measurableSet_singleton _)]
    exact measureReal_le_one
  simp only [scaled]
  calc
    _ ≤ ∑ b, ∑ y ∈ Y, (Q y).real {c • F b} := by
      refine sum_le_sum fun b _ => ?_
      exact single_le_sum (f := fun y => (Q y).real {c • F b}) (fun _ _ => measureReal_nonneg)
        (mem_image_of_mem obs (mem_univ b))
    _ = ∑ y ∈ Y, ∑ b, (Q y).real {c • F b} := sum_comm
    _ ≤ ∑ _ ∈ Y, (1 : ℝ) := sum_le_sum fun y _ => one y
    _ = (Y.card : ℝ) := by simp
    _ ≤ _ := h Ω hΩ

end
end MatrixCompletion.Nonadaptive
