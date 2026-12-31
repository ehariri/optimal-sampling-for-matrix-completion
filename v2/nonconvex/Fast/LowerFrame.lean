import Fast.Lower.RectLower

/-!
# The rectangular sign family, including rank one

The sparse frame construction in `Fast.Lower` works for both orientations
of a rectangle, every positive feasible rank, and all μ ≥ 1. Here we
check directly that the sign cube embeds into the set of targets. Each
entry depends on at most one designated bit. Equality of any subset of
the observed bits therefore implies equality of the corresponding data.
-/

namespace MatrixCompletion.Minimax
noncomputable section
open Finset

variable {n m r : ℕ} {μ : ℝ}

namespace SignedFamily
variable (F : SignedFamily n m r μ)

/-- Nonzero singular values are all equal to one. -/
def target (ω : Fin F.k → Bool) : Mat n m := F.matrix (F.signs ω)

theorem target_admissible (ω : Fin F.k → Bool) :
    ∃ S : CompactSVD (F.target ω) r, Incoherent S μ ∧ ∀ i, S.σ i = 1 :=
  F.admissible _

/-- The Boolean coordinate involution, with all other signs unchanged. -/
def change (i : Fin F.k) (ω : Fin F.k → Bool) : Fin F.k → Bool :=
  fun j => if j = i then !(ω j) else ω j

theorem target_ne (i : Fin F.k) (ω : Fin F.k → Bool) :
    F.target ω ≠ F.target (F.change i ω) := by
  unfold target change
  rw [F.toggle]
  exact F.ne _ _

theorem outside (i : Fin F.k) (ω : Fin F.k → Bool) (x : Entry n m) (hx : x ∉ F.cells i) :
    F.target (F.change i ω) x.1 x.2 = F.target ω x.1 x.2 := by
  unfold target change
  rw [F.toggle]
  exact F.same _ _ x hx

/-- Every bit changes at least one actual matrix entry in its cell. -/
theorem inside (i : Fin F.k) (ω : Fin F.k → Bool) :
    ∃ x ∈ F.cells i, F.target (F.change i ω) x.1 x.2 ≠ F.target ω x.1 x.2 := by
  by_contra! h
  apply F.target_ne i ω
  symm
  apply Matrix.ext
  intro j l
  by_cases hx : (j,l) ∈ F.cells i
  · exact h _ hx
  · exact F.outside i ω _ hx

theorem locality (ω τ : Fin F.k → Bool) (x : Entry n m)
    (h : ∀ i, x ∈ F.cells i → ω i = τ i) :
    F.target ω x.1 x.2 = F.target τ x.1 x.2 := by
  let mix (s : Finset (Fin F.k)) (i : Fin F.k) := if i ∈ s then τ i else ω i
  have transfer (s : Finset (Fin F.k)) :
      F.target ω x.1 x.2 = F.target (mix s) x.1 x.2 := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      by_cases he : ω i = τ i
      · have hs : mix (insert i s) = mix s := by
          funext j
          by_cases hj : j = i <;> simp [mix, hj, hi, he]
        rw [hs]
        exact ih
      · have ht : τ i = !(ω i) := by
          cases h₁ : ω i <;> cases h₂ : τ i <;> simp_all only [Bool.not_false,
            Bool.not_true, not_true_eq_false]
        have hx : x ∉ F.cells i := fun hx => he (h i hx)
        have hs : mix (insert i s) = F.change i (mix s) := by
          funext j
          by_cases hj : j = i <;> simp [mix, change, hj, hi, ht]
        rw [hs, F.outside i _ x hx]
        exact ih
  simpa [mix] using transfer univ

/-- The target family consists of 2^k distinct matrices, one for each
assignment of the independently variable signs. -/
theorem injective : Function.Injective F.target := by
  intro ω τ eq
  funext i
  by_contra h
  have hi : (!(ω i)) = τ i := by
    cases h₁ : ω i <;> cases h₂ : τ i <;> simp_all only [Bool.not_false,
      Bool.not_true, not_true_eq_false]
  obtain ⟨x,hx,hne⟩ := F.inside i ω
  apply hne
  rw [eq]
  apply F.locality
  intro j hj
  have hji : j = i := by
    by_contra ne
    exact disjoint_left.mp (F.disj _ _ ne) hj hx
  simp only [change,hji,if_true,hi]

theorem indistinguishable (Ω : Sample n m) (ω τ : Fin F.k → Bool)
    (h : ∀ i, ¬ Disjoint Ω (F.cells i) → ω i = τ i) :
    sampleProj Ω (F.target ω) = sampleProj Ω (F.target τ) := by
  apply Matrix.ext
  intro i j
  by_cases hx : (i,j) ∈ Ω
  · simp only [sampleProj, if_pos hx]
    exact F.locality _ _ (i,j) fun a ha => h a fun hd => disjoint_left.mp hd hx ha
  · simp [sampleProj,hx]

end SignedFamily

/-- For rank one all rows of the longer side have their own bit. -/
theorem rectangular_rank_one (hn : 0 < n) (hm : 0 < m) (hμ : 1 ≤ μ) :
    ∃ F : SignedFamily n m 1 μ, F.k = max n m := by
  obtain ⟨F⟩ := signed_rectangular_family (by decide : 0 < 1) hn hm hμ
  exact ⟨F, by simpa using F.exact_count⟩

end
end MatrixCompletion.Minimax
