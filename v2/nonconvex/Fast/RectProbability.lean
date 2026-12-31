import Fast.RectLaw
import Fast.SingleMask

/-!
# One high-probability event on the physical rectangle

We retain the Bernoulli slack from the square theorem before conditioning
on the number of physical observations. Two additional events pay for
the refined square tests and for controlling the physical count. A
rectangular success includes an extension to a good square realization.
Only the restriction of the Gaussian sequence is used in the rectangle.
-/

noncomputable section
namespace Fast.RectLaw
open Finset Recovery Gaussian Quantized MaskAverage Constants MeasureTheory
open scoped Classical

variable {I : Type*} [Fintype I] {n₂ N r : ℕ} {p : ℝ}

theorem slack (e : I ↪ Entry N) (hn : 2 ≤ N) (hr : r ≤ N) :
    ((Fintype.card I : ℝ) + 1) * ((5 + 8 * (r : ℝ)) * (1 / (N : ℝ)^20)) ≤
      1 / (N : ℝ)^10 := by
  have hn' : 2 ≤ (N : ℝ) := by exact_mod_cast hn
  have hr' : (r : ℝ) ≤ N := by exact_mod_cast hr
  have hpos : 0 < (N : ℝ) := by linarith
  have hI : (Fintype.card I : ℝ) ≤ (N : ℝ)^2 := by
    exact_mod_cast (show Fintype.card I ≤ N^2 by
      simpa [Entry,sq] using Fintype.card_le_of_embedding e)
  have hn7 : 22 ≤ (N : ℝ)^7 :=
    le_trans (by norm_num : (22 : ℝ) ≤ 2^7) (pow_le_pow_left₀ (by norm_num) hn' _)
  have ha : (Fintype.card I : ℝ) + 1 ≤ 2 * (N : ℝ)^2 := by nlinarith
  have hb : 5 + 8 * (r : ℝ) ≤ 11 * N := by linarith
  calc
    _ = (((Fintype.card I : ℝ) + 1) * (5 + 8 * r)) / (N : ℝ)^20 := by ring
    _ ≤ (2 * (N : ℝ)^2 * (11 * N)) / (N : ℝ)^20 :=
      div_le_div_of_nonneg_right (mul_le_mul ha hb (by positivity) (by positivity)) (by positivity)
    _ = (22 / (N : ℝ)^7) * (1 / (N : ℝ)^10) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hn7)

/-- Conditioning is on the physical count, never the padded count. -/
theorem both_laws (e : I ↪ Entry N) (hn : 2 ≤ N) (hr : r ≤ N)
    (hp : 0 ≤ p) (hp' : p ≤ 1) {F : Finset I → Set (Seed n₂ r)}
    (hm : ∀ Ω, MeasurableSet (F Ω))
    (hf : MaskAverage.bernoulli p (fun Ω => (sequenceLaw n₂ r).real (F Ω)ᶜ) ≤
      (5 + 8 * (r : ℝ)) * (1 / (N : ℝ)^20)) :
    1 - 1/(N:ℝ)^10 ≤ MaskAverage.bernoulli p (fun Ω => (sequenceLaw n₂ r).real (F Ω)) ∧
      ∀ m : ℕ, m ≤ Fintype.card I → p * Fintype.card I = m →
        1 - 1/(N:ℝ)^10 ≤ fixed m (fun Ω => (sequenceLaw n₂ r).real (F Ω)) := by
  let ok := fun Ω (_ : ℕ) (y : Seed n₂ r) => y ∈ F Ω
  have he (Ω : Finset I) : {y | ∀ i, ok Ω i y} = F Ω := by ext; simp [ok]
  have hc (Ω : Finset I) : {y | ¬∀ i, ok Ω i y} = (F Ω)ᶜ := by ext; simp [ok]
  have hx : runFailure (sequenceLaw n₂ r) ok =
      (fun Ω => (sequenceLaw n₂ r).real (F Ω)ᶜ) := by
    funext Ω
    rw [runFailure,hc]
  have hy : runSuccess (sequenceLaw n₂ r) ok =
      (fun Ω => (sequenceLaw n₂ r).real (F Ω)) := by
    funext Ω
    rw [runSuccess,he]
  have ht := success_of_failure hp hp' (sequenceLaw n₂ r) ok
    (fun Ω => by rw [he]; exact hm Ω)
    (δ := (5 + 8 * (r : ℝ)) * (1 / (N : ℝ)^20))
    (by rw [hx]; exact hf)
  rw [hy] at ht
  have hb := slack e hn hr
  exact ⟨(sub_le_sub_left ((le_mul_of_one_le_left (by positivity)
    (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans hb) _).trans ht.1,
    fun m hm' hmp => (sub_le_sub_left hb _).trans (ht.2 m hm' hmp)⟩

section Square
variable [NeZero N] {M : MatrixCompletion.Mat N N}
    {S : MatrixCompletion.CompactSVD M r} {C μ η δ θ : ℝ}
    {H : Type} (a : Program N r H)

omit [NeZero N] in
/-- A nonempty rectangle has at least as many entries as its longer
dimension. The square RIP rate alone pays for its count tail. -/
theorem physical_mean (h : Setup N r μ p C η δ θ) (hcard : N ≤ Fintype.card I) :
    60 * Real.log N ≤ p * Fintype.card I := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.dimension; omega)
  have hn : (0:ℝ) < N := by linarith
  have hr : (1:ℝ) ≤ r := by exact_mod_cast h.rank_pos
  have hd : 60 ≤ 16384 / δ^2 := by
    rw [le_div_iff₀ (pow_pos h.δ_pos 2)]
    have hs := pow_le_pow_left₀ h.δ_pos.le h.δ_le 2
    linarith only [hs]
  have h60 : 60 ≤ 16384 / δ^2 * μ * r := by
    have hm := hd.trans (le_mul_of_one_le_right (by positivity) h.incoherence)
    exact hm.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 60).trans hm) hr)
  calc
    _ ≤ 16384 / δ^2 * μ * r * Real.log (2*N) :=
      mul_le_mul h60 (Real.log_le_log hn (by linarith))
        (Real.log_nonneg hN) ((by norm_num : (0:ℝ) ≤ 60).trans h60)
    _ ≤ p * N := (div_le_iff₀ hn).mp h.rip
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) h.p_pos.le

/-- Reuse the actual first-failure analysis before its slack is spent
in the square fixed-size bound. -/
theorem square_failure (U : Sums.Universal C) (h : Setup N r μ p C η δ θ)
    (inc : MatrixCompletion.Incoherent S μ) :
    MaskAverage.bernoulli p
      (fun Θ => (sequenceLaw N r).real (SingleMask.good a S μ p η δ Θ)ᶜ) ≤
      (3 + 8 * (r : ℝ)) * (1 / (N : ℝ)^20) := by
  have hn : 2 ≤ N := by have := h.dimension; omega
  let G := SingleMask.guard S μ p η δ
  let ok := fun Ω k (y : Seed N r) => a.ok Ω p S G k (stream y)
  let d := 1 / (N:ℝ)^20
  have hd : 0 ≤ d := by unfold d; positivity
  have hf (i : Option Bool) (_ : i ∈ univ) :
      probability p (SingleMask.failure S μ p η δ i) ≤ d := by
    cases i with
    | none => exact count_failure h.p_pos.le h.p_le (by omega) (SingleMask.mean h)
    | some b => exact h.bad_bound inc (Sums.inputs U h inc) b
  change MaskAverage.bernoulli p (runFailure (sequenceLaw N r) ok) ≤ _
  refine (all_steps_budget h.p_pos.le h.p_le univ (SingleMask.failure S μ p η δ)
    (fun _ => d) hf (sequenceLaw N r) ok (fun Ω => Gaussian.Algorithm.stages Ω p S)
    (fun _ _ => d) (show 0 ≤ 8 * (r:ℝ) * d by positivity) ?_).trans ?_
  · intro Ω hΩ
    refine ⟨fun _ ht _ _ => ⟨hΩ,fun hh => False.elim (ht hh)⟩, fun k _ => ?_, ?_⟩
    · exact Quantized.adaptive_tail hn h.rank_le (a.ok Ω p S G) k
        (firstFailure_measurable (a.ok_measurable Ω p S G)) (a.risk Ω p S hΩ k)
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Windows.occupied_card S.σ (initial p (observe Ω (Isometry.vector M)))) hd
  · rw [sum_const, nsmul_eq_mul, show (univ : Finset (Option Bool)).card = 3 by decide, add_mul]
    norm_num [d]


/-- Each successful physical realization admits a good square extension.
The statement simultaneously controls the physical observation count and
allows one more square-mask event, e.g. for coordinate-dependent tests.
The order of the mask and seed restrictions is literal, before rounding. -/
theorem transfer (e : I ↪ Entry N) (f : Fin n₂ ↪ Fin N)
    (a : Program N r H) (U : Sums.Universal C) (h : Setup N r μ p C η δ θ)
    (inc : MatrixCompletion.Incoherent S μ)
    (mean : 60 * Real.log N ≤ p * Fintype.card I)
    (extra : Finset (Entry N) → Prop)
    (he : probability p (fun Θ => ¬extra Θ) ≤ 1/(N:ℝ)^20) :
    ∃ E : Finset I → Set (Seed n₂ r),
      (∀ Ω, MeasurableSet (E Ω)) ∧
      (1 - 1/(N:ℝ)^10 ≤ MaskAverage.bernoulli p (fun Ω => (sequenceLaw n₂ r).real (E Ω))) ∧
      (∀ m : ℕ, m ≤ Fintype.card I → p * Fintype.card I = m →
        1 - 1/(N:ℝ)^10 ≤ fixed m (fun Ω => (sequenceLaw n₂ r).real (E Ω))) ∧
      ∀ Ω y, y ∈ E Ω → (Ω.card : ℝ) ≤ 2 * p * Fintype.card I ∧
        ∃ Θ z, z ∈ SingleMask.good a S μ p η δ Θ ∧ extra Θ ∧ mask e Θ = Ω ∧ seed f z = y := by
  have hn : 2 ≤ N := by have := h.dimension; omega
  let safe (Ω : Finset I) := (Ω.card : ℝ) ≤ 2 * p * Fintype.card I
  have hs : probability p (fun Ω => ¬safe Ω) ≤ 1/(N:ℝ)^20 := by
    simp only [safe, not_le]
    exact count_failure h.p_pos.le h.p_le (by omega) mean
  have hm (Θ : Finset (Entry N)) : MeasurableSet (SingleMask.good a S μ p η δ Θ) := by
    rw [SingleMask.good, Set.setOf_forall]
    exact MeasurableSet.iInter (a.ok_measurable Θ p S _)
  obtain ⟨F,hF,hfail,hgood⟩ := restrict_failure e f h.p_pos.le h.p_le hm
    (square_failure a U h inc) extra he safe hs
  obtain ⟨hB,hU⟩ := both_laws e hn h.rank_le h.p_pos.le h.p_le hF
    (hfail.trans_eq (by ring))
  exact ⟨F,hF,hB,hU,hgood⟩

end Square
end Fast.RectLaw
