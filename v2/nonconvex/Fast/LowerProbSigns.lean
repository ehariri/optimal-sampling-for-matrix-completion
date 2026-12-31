import Fast.Lower.RectBase

/-!
# Randomized decoding with unobserved signs

Adapted from MatrixCompletion.DeltaFlip and MatrixCompletion.RectRisk
in the local optimal-sampling-for-matrix-completion-four project.
Here the probabilities are those of exact recovery on the original
matrix, with all its positive singular values equal to one.
-/

open Finset MatrixCompletion MatrixCompletion.Minimax MeasureTheory
open scoped Classical
noncomputable section
namespace Fast.LowerBound

local instance rectMatSpace {n m : ℕ} : MeasurableSpace (Mat n m) :=
  inferInstanceAs (MeasurableSpace (Fin n → Fin m → ℝ))
local instance rectMatSingleton {n m : ℕ} : MeasurableSingletonClass (Mat n m) :=
  inferInstanceAs (MeasurableSingletonClass (Fin n → Fin m → ℝ))

/-- The decoder sees both the entire mask and the zero-filled data.
Its output law may use unrestricted internal randomness. -/
abbrev Decoder (n m : ℕ) :=
  Sample n m → Mat n m → ProbabilityMeasure (Mat n m)

variable {n m : ℕ}

def success (A : Decoder n m) (X : Mat n m) (Ω : Sample n m) : ℝ :=
  (A Ω (sampleProj Ω X) : Measure (Mat n m)).real {X}

def unseen {I : Type*} [DecidableEq I] {k : ℕ} (B : Fin k → Finset I) (Ω : Finset I) : ℕ :=
  (univ.filter (fun i => Disjoint Ω (B i))).card

/- Compose one flip for each selected cell. Applying the new flip first
keeps the induction valid even when the flips do not commute. -/
private theorem flip_family (F : PairedInputs n m) (T : Finset (Fin F.k)) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Equiv.Perm F.states),
      Fintype.card ι = 2 ^ T.card ∧
      (∀ z b (x : Entry n m), (∀ i ∈ T, x ∉ F.cells i) →
        F.matrix (P z b) x.1 x.2 = F.matrix b x.1 x.2) ∧
      ∀ b, Function.Injective (fun z => F.matrix (P z b)) := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨Unit, inferInstance, fun _ => Equiv.refl _, by simp, fun _ _ _ _ => rfl,
      fun _ _ _ _ => Subsingleton.elim _ _⟩
  | @insert i T hi ih =>
    obtain ⟨ι, inst, P, card, same, inj⟩ := ih
    let R : Bool × ι → Equiv.Perm F.states :=
      fun z => if z.1 then (F.flip i).trans (P z.2) else P z.2
    have cross (b : F.states) (j l : ι) :
        F.matrix (P j b) ≠ F.matrix (P l (F.flip i b)) := by
      intro e
      apply F.ne i b
      ext a c
      by_cases h : (a,c) ∈ F.cells i
      · have outside : ∀ u ∈ T, (a,c) ∉ F.cells u := by
          intro u hu
          exact disjoint_left.mp (F.disj i u (by rintro rfl; contradiction)) h
        exact (same j b (a,c) outside).symm.trans
          ((congrArg (fun X : Mat n m => X a c) e).trans (same l (F.flip i b) (a,c) outside))
      · exact (F.same i b (a,c) h).symm
    refine ⟨Bool × ι, inferInstance, R, ?_, ?_, ?_⟩
    · simp [card_insert_of_notMem hi, card, pow_succ, Nat.mul_comm]
    · rintro ⟨d,j⟩ b x hx
      have out : ∀ u ∈ T, x ∉ F.cells u := fun u hu => hx u (mem_insert_of_mem hu)
      cases d
      · exact same j b x out
      · exact (same j (F.flip i b) x out).trans (F.same i b x (hx i (mem_insert_self _ _)))
    · rintro b ⟨d,j⟩ ⟨e,l⟩ h
      cases d <;> cases e
      · exact congrArg (Prod.mk false) (inj b (a₁ := j) (a₂ := l) h)
      · exact (cross b j l h).elim
      · exact (cross b l j h.symm).elim
      · exact congrArg (Prod.mk true) (inj (F.flip i b) (a₁ := j) (a₂ := l) h)

/-- For a fixed record each missed cell
halves the largest possible average probability of exact decoding. -/
theorem paired_success (F : PairedInputs n m) (Ω : Sample n m)
    (A : Decoder n m) :
    letI := F.count
    (∑ b, success A (F.matrix b) Ω)
      ≤ (Fintype.card F.states : ℝ) * (1 / 2 ^ (unseen F.cells Ω)) := by
  letI := F.count
  let T := univ.filter (fun i => Disjoint Ω (F.cells i))
  obtain ⟨ι, inst, P, card, same, inj⟩ := flip_family F T
  let X (b : F.states) := F.matrix b
  let success (b : F.states) := (A Ω (sampleProj Ω (X b)) : Measure (Mat n m)).real {X b}
  have obs (b : F.states) (z : ι) : sampleProj Ω (X (P z b)) = sampleProj Ω (X b) := by
    ext a j
    by_cases h : (a,j) ∈ Ω
    · have out : ∀ i ∈ T, (a,j) ∉ F.cells i :=
        fun i hi => disjoint_left.mp (mem_filter.mp hi).2 h
      simp only [sampleProj, if_pos h, X, same z b (a,j) out]
    · simp [sampleProj,h]
  have bound (b : F.states) : (∑ z, success (P z b)) ≤ 1 := by
    let Q : Measure (Mat n m) := A Ω (sampleProj Ω (X b))
    haveI : IsProbabilityMeasure Q := (A Ω _).prop
    have dis : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint
        (fun z => ({X (P z b)} : Set (Mat n m))) := by
      intro z _ u _ h
      exact Set.disjoint_singleton.mpr (fun e => h (inj b e))
    simp only [success, obs]
    rw [← measureReal_biUnion_finset (μ := Q) dis (fun _ _ => measurableSet_singleton _)]
    exact measureReal_le_one
  have h := sum_le_sum (s := univ) fun b _ => bound b
  rw [sum_comm] at h
  simp only [Equiv.sum_comp _ success, sum_const, card_univ, nsmul_eq_mul, mul_one,
    card, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_comm]
  exact h

end Fast.LowerBound
