import Fast.RectSpaces
import Fast.EndToEnd

/-!
# Rank, coordinatewise leverage and convergence on physical matrices
-/
noncomputable section
namespace Fast.Rect
open Module Finset Recovery Isometry Filter Topology
open MatrixCompletion (CompactSVD Incoherent)
variable {a b n r : ℕ} {M : MatrixCompletion.Mat a b} {μ ν : ℝ}

/-- The two control predicates each contain both the individual score
bound and the dimension-specific uniform leverage bound. -/
def Recovers (S : CompactSVD M r) (μ : ℝ) (X : ℕ → ArrayM a b) : Prop :=
  (∀ k : ℕ, 0 < k →
    dimension (X k) ≤ r ∧
    Control (max a b) μ S.U (space (trans (X k))) ∧
    Control (max a b) μ S.V (space (X k)) ∧
    ‖rectAction (X k - vec M)‖ ≤ 15 * (1/2 : ℝ)^k * ‖vec M‖ ∧
    ‖X k - vec M‖ ≤ 15 * Real.sqrt (2*r) * (1/2 : ℝ)^k * ‖vec M‖) ∧
  Tendsto X atTop (𝓝 (vec M)) ∧
  ∀ ε : ℝ, 0 < ε → ε < 1 → ‖X (iterations r ε) - vec M‖ ≤ ε * ‖vec M‖

theorem restrict_result {S : CompactSVD M r} (u : Fin a ↪ Fin (max a b))
    (v : Fin b ↪ Fin (max a b)) (hr : 1 ≤ r) (hμ : 1 ≤ μ) (inc : Incoherent S μ)
    {X : ℕ → ArrayM a b} {Y : ℕ → Mat (max a b)} (eq : ∀ k, Y k = pad u v (X k))
    (hy : Gaussian.Recovers (pad u v (vec M)) ν r Y)
    (hs : SharpDet.Result (padded u v S) Y) :
    Recovers S μ X := by
  have ha := hr.trans (frame_rank S.U S.orthU)
  have hb := hr.trans (frame_rank S.V S.orthV)
  obtain ⟨bound,conv,acc⟩ := hy
  refine ⟨?_,?_,?_⟩
  · intro k hk
    obtain ⟨hy,_,_,ho,hf⟩ := bound k hk
    obtain ⟨hv,hu⟩ := hs k hk
    rw [eq k] at hu hv
    rw [eq k,rank_pad] at hy
    rw [eq k,← pad_sub,op_pad,norm_pad] at ho
    rw [eq k,← pad_sub,norm_pad,norm_pad] at hf
    exact ⟨hy,control_of_pad u (le_max_left ..) ha hr hμ inc.1
      (fun _ hz => cols_mem u v _ hz) hu,control_of_pad v (le_max_right ..) hb hr hμ inc.2
      (fun _ hz => rows_mem u v _ hz) hv,ho,hf⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero] at conv ⊢
    simp only [eq,← pad_sub,norm_pad] at conv
    exact conv
  · intro ε he he'
    have h := acc ε he he'
    rwa [eq,← pad_sub,norm_pad,norm_pad] at h

theorem exact_control {A : MatrixCompletion.Mat a r} {P : Submodule ℝ (Row a)}
    (hn : a ≤ n) (ha : 0 < a) (hr : 1 ≤ r) (hμ : 1 ≤ μ)
    (inc : ∀ i, (∑ j, A i j ^ 2) ≤ μ*r/a) (ho : A.transpose * A = 1)
    (hs : P ≤ LinearMap.range (frame A).toLinearMap) : Control n μ A P := by
  refine control_of_bound hn ha hr hμ inc ?_
  intro z hz hun i
  obtain ⟨x,rfl⟩ := hs hz
  have hx : ‖x‖ = 1 := (frame_isometry _ ho x).symm.trans hun
  have ht := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun j => x j)
  have he := EuclideanSpace.norm_sq_eq x
  simp only [hx, one_pow,Real.norm_eq_abs,sq_abs] at he
  rw [← he,mul_one] at ht
  rw [sq_abs]
  refine ht.trans ?_
  have h₀ : (0:ℝ) ≤ ∑ j, A i j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  exact (le_max_right _ _).trans (le_mul_of_one_le_left (le_max_of_le_right h₀) (by norm_num))

theorem exact_result {S : CompactSVD M r} (hr : 1 ≤ r) (hμ : 1 ≤ μ)
    (inc : Incoherent S μ) : Recovers S μ (fun _ => vec M) := by
  have hl : space (trans (vec M)) ≤ LinearMap.range (frame S.U).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨WithLp.toLp 2 (fun k => (Matrix.diagonal S.σ * S.V.transpose) k j),?_⟩
    ext i
    have he := S.reconstruct.trans (Matrix.mul_assoc _ _ _)
    exact (congrArg (fun A : MatrixCompletion.Mat a b => A i j) he).symm
  have hv : space (vec M) ≤ LinearMap.range (frame S.V).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨WithLp.toLp 2 (fun k => (S.U * Matrix.diagonal S.σ) i k),?_⟩
    ext j
    change ∑ k, S.V j k * (S.U * Matrix.diagonal S.σ) i k = M i j
    rw [congrArg (fun A : MatrixCompletion.Mat a b => A i j) S.reconstruct]
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hk : dimension (vec M) ≤ r :=
    (Submodule.finrank_mono hv).trans ((frame S.V).toLinearMap.finrank_range_le.trans
      (by simp [Row,Transport.Vec]))
  refine ⟨?_,tendsto_const_nhds,?_⟩
  · intro k _
    refine ⟨hk,exact_control (le_max_left ..) (hr.trans (frame_rank S.U S.orthU))
      hr hμ inc.1 S.orthU hl, exact_control (le_max_right ..)
      (hr.trans (frame_rank S.V S.orthV)) hr hμ inc.2 S.orthV hv,?_,?_⟩
    · rw [sub_self]
      have e : rectAction (0 : ArrayM a b) = 0 := by
        ext z i
        simp [rectAction_apply]
      rw [e,norm_zero]
      positivity
    · rw [sub_self,norm_zero]
      positivity
  · intro ε he _
    rw [sub_self,norm_zero]
    positivity

end Fast.Rect
