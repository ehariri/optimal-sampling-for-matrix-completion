import Fast.EndToEnd
import Fast.RuntimeRate

/-!
# Optimal sampling theorem

The same numerical method, without a tuning constant depending on the
target, works for every fixed compact SVD. The single multiplicative
constant is selected before the dimension, rank, coherence and spectrum.
The event can depend on the target. The iteration and operation statements
are uniform over the requested accuracy once the event holds.
-/
noncomputable section
namespace Fast.Optimal
open Finset Recovery Gaussian Constants Isometry MaskAverage MeasureTheory

variable {n r m : ℕ} [NeZero n] {M : MatrixCompletion.Mat n n}
  {S : MatrixCompletion.CompactSVD M r} {C D μ p : ℝ}

omit [NeZero n] in
theorem rank_le (S : MatrixCompletion.CompactSVD M r) : r ≤ n := by
  have hi : Function.Injective (frame S.U).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact norm_eq_zero.mp ((frame_isometry _ S.orthU x).symm.trans
      (by change ‖(frame S.U).toLinearMap x‖ = 0; rw [hx,norm_zero]))
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simpa [Row,Transport.Vec] using h

theorem for_fraction (U : Sums.Universal C)
    (hn : 2 ≤ n) (hr : 1 ≤ r) (hμ : 1 ≤ μ) (inc : MatrixCompletion.Incoherent S μ)
    (hm : m ≤ n^2) (hs : count n r μ C ≤ m) :
    Success M r μ (fraction n m) := by
  rcases fixed_cases U.size hn hr hμ hm hs with e|h
  · subst m
    rw [fraction,Nat.cast_pow, div_self (by positivity)]
    exact full inc
  · exact sparse U h inc

theorem for_probability (U : Sums.Universal C)
    (hn : 2 ≤ n) (hr : 1 ≤ r) (hμ : 1 ≤ μ) (inc : MatrixCompletion.Incoherent S μ)
    (hp : p ≤ 1) (hs : bernoulliRate n r μ C ≤ p) :
    Success M r μ p := by
  rcases bernoulli_cases U.size hn hr hμ hp hs with e|h
  · subst p; exact full inc
  · exact sparse U h inc

/-- Both models at the single-log rate. The first branch covers the
uniform law with any admissible count m. Success includes the probability
for that m by fraction_eq. The second branch includes the Bernoulli
sample count on the same event. For n = 1 use full directly. -/
theorem optimal :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (n r : ℕ) [NeZero n] (M : MatrixCompletion.Mat n n)
        (S : MatrixCompletion.CompactSVD M r) (μ : ℝ),
        2 ≤ n → 1 ≤ r → 1 ≤ μ → MatrixCompletion.Incoherent S μ →
        (∀ m : ℕ, m ≤ n^2 → min (n^2) ⌈D * μ * n * r * Real.log n⌉₊ ≤ m →
            Success M r μ (fraction n m)) ∧
        (∀ p : ℝ, p ≤ 1 → min 1 (D * μ * r * Real.log n / n) ≤ p →
            Success M r μ p) := by
  obtain ⟨C,U⟩ := Sums.universal
  refine ⟨sample C,by linarith only [sample_ge C,threshold_ge C],?_⟩
  intro n r _ M S μ hn hr hμ inc
  exact ⟨fun _ => for_fraction U hn hr hμ inc,
    fun _ => for_probability U hn hr hμ inc⟩

/-- The schedule at fixed sample size. The full observation case uses a
copy. The sparse case returns factors. -/
def storage (n m r : ℕ) :=
  if m = n^2 then Runtime.copyWords n else Runtime.words n m r

omit [NeZero n] in
theorem storage_bound (hr : 1 ≤ r) (hrn : r ≤ n) :
    storage n m r ≤ 512 * (m+n*r) := by
  unfold storage
  split
  · subst m
    unfold Runtime.copyWords
    nlinarith [Nat.zero_le (n*r)]
  · exact Runtime.words_bound hr hrn


/-- End-to-end uniform recovery, with an explicit expected-event average
over the uniform m-subsets and independent starting stream. The work
and storage bounds refer to the primitive counts in RuntimeSchedule. -/
theorem uniform :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (n r : ℕ) [NeZero n] (M : MatrixCompletion.Mat n n)
        (S : MatrixCompletion.CompactSVD M r) (μ : ℝ) (m : ℕ),
        2 ≤ n → 1 ≤ r → 1 ≤ μ → MatrixCompletion.Incoherent S μ →
        m ≤ n^2 → min (n^2) ⌈D * μ * n * r * Real.log n⌉₊ ≤ m →
        ∃ E : Finset (Entry n) → Set (Seed n r),
          (∀ Ω, MeasurableSet (E Ω)) ∧
          (1 - 1/(n:ℝ)^10 ≤ fixed m (fun Ω => (sequenceLaw n r).real (E Ω))) ∧
          ∀ Ω, Ω.card = m → ∀ y ∈ E Ω,
            let X := estimate r (fraction n m) Ω (observe Ω (vector M)) y
            Recovers (vector M) μ r X ∧
            storage n m r ≤ 512 * (m+n*r) ∧
            ∀ ε : ℝ, 0 < ε → ε < 1 →
              ‖X (iterations r ε) - vector M‖ ≤ ε * ‖vector M‖ ∧
              (Runtime.scheduled n m r ε : ℝ) ≤
                24002400 * ((m:ℝ)*r+n*(r:ℝ)^2) * Real.log (2*n) * Real.log (2*r/ε) := by
  obtain ⟨D,hD,h⟩ := optimal
  refine ⟨D,hD,?_⟩
  intro n r _ M S μ m hn hr hμ inc hm hs
  obtain ⟨E,⟨hmeas,_,hw⟩,hg⟩ := (h n r M S μ hn hr hμ inc).1 m hm hs
  refine ⟨E,hmeas,hw m hm (fraction_eq (by omega) m),?_⟩
  intro Ω _ y hy
  have hx := (hg Ω y hy).2
  exact ⟨hx, storage_bound hr (rank_le S), fun ε he he' =>
    ⟨hx.2.2 ε he he', Runtime.scheduled_bound hn hr (rank_le S) he he'⟩⟩

end Fast.Optimal
