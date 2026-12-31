import Fast.Optimal
import Fast.RuntimeTrace

/-!
# The sparse path, with the operation count of the factored trajectory

This version eliminates the fallback in estimate. On the sparse domain a
proof of readiness follows from the sampling inequality. The same event
works for any filling of the entries outside the mask, including fillings
selected after the Gaussian digits are seen.
-/
noncomputable section
namespace Fast.Optimal
open Finset Recovery Gaussian Constants Isometry SingleMask Quantized

theorem sparse_run :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (n r : ℕ) [NeZero n] (M : MatrixCompletion.Mat n n)
        (S : MatrixCompletion.CompactSVD M r) (μ p : ℝ),
        2 ≤ n → 1 ≤ r → 1 ≤ μ → MatrixCompletion.Incoherent S μ →
        p < 1 → D * μ * r * Real.log n / n ≤ p →
        ∃ (h : Ready n r) (E : Finset (Entry n) → Set (Seed n r)),
          Large p E ∧ ∀ Ω, ∀ y ∈ E Ω,
            (Ω.card : ℝ) ≤ 2*p*(n:ℝ)^2 ∧
            Runtime.words n Ω.card r ≤ 512*(Ω.card+n*r) ∧
            ∀ B : Mat n, (∀ e ∈ Ω, B e = vector M e) →
              let X := (Trajectory.factoredProgram p h).output Ω B (stream y)
              X = estimate r p Ω (observe Ω (vector M)) y ∧
              Recovers (vector M) μ r X ∧
              ∀ ε : ℝ, 0 < ε → ε < 1 →
                ‖X (iterations r ε) - vector M‖ ≤ ε * ‖vector M‖ ∧
                (Runtime.trajectoryWork h p Ω B y ε : ℝ) ≤
                  24002400 * ((Ω.card:ℝ)*r+n*(r:ℝ)^2) *
                    Real.log (2*n) * Real.log (2*r/ε) := by
  obtain ⟨C,U⟩ := Sums.universal
  refine ⟨sample C,by linarith only [sample_ge C,threshold_ge C],?_⟩
  intro n r _ M S μ p hn hr hμ inc hp hs
  have a := setup U.size hn hr hμ hp.le hs
  have h := ready a
  obtain ⟨E,hl,hg⟩ := sparse U a inc
  refine ⟨h,E,hl,?_⟩
  intro Ω y hy
  obtain ⟨hm,hx⟩ := hg Ω y hy
  refine ⟨hm,Runtime.words_bound hr (rank_le S),?_⟩
  intro B hb
  have eq : (Trajectory.factoredProgram p h).output Ω B (stream y) =
      estimate r p Ω (observe Ω (vector M)) y := by
    have hc : ∀ e ∈ Ω, B e = observe Ω (vector M) e := by
      intro e he
      simpa [observe,he] using hb e he
    rw [← observations p hc y,estimate,if_neg hp.ne,dif_pos h]
    rfl
  exact ⟨eq,eq.symm ▸ hx,fun ε he he' =>
    ⟨by rw [eq]; exact hx.2.2 ε he he',Runtime.trajectoryWork_bound h p Ω B y he he'⟩⟩

end Fast.Optimal
