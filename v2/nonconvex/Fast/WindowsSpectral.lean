import Fast.WindowsCases
import Fast.GevreySlope

/-!
# A spectral neighborhood for matching clean stages

We use compactness of the unit sphere times the closed gap between
cutoffs. This argument needs neither a quantitative separation nor
continuity of any particular eigenbasis. The true doubled spectrum is
computed from the target's compact SVD.
-/

open Fast.Isometry Fast.Recovery Fast.Numerics Fast.Gevrey
open Finset Filter Topology
open MatrixCompletion (CompactSVD)
open scoped Classical RealInnerProductSpace Matrix
noncomputable section
namespace Fast.Windows

variable {n r k l : ℕ} {M : MatrixCompletion.Mat n n}
    {σ : Fin r → ℝ} {a b x : ℝ}

theorem inner_halves (u v : Row (2*n)) :
    ⟪u,v⟫ = ⟪first n u, first n v⟫ + ⟪second n u, second n v⟫ := by
  rw [PiLp.inner_apply, ← (halves n).sum_comp (fun i => ⟪u i, v i⟫),
    Fintype.sum_sum_type, PiLp.inner_apply, PiLp.inner_apply]
  rfl

theorem frame_inner (A : MatrixCompletion.Mat n r) (u : Row r) (v : Row n) :
    ⟪frame A u, v⟫ = ⟪u, frame A.transpose v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change WithLp.ofLp v ⬝ᵥ (A *ᵥ WithLp.ofLp u) =
    (A.transpose *ᵥ WithLp.ofLp v) ⬝ᵥ WithLp.ofLp u
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

theorem dilation_self (M : MatrixCompletion.Mat n n) : IsSelfAdjoint (dilation M) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪dilation M u,v⟫ = ⟪u,dilation M v⟫
  rw [inner_halves, inner_halves u, first_dilation, first_dilation, second_dilation,
    second_dilation, frame_inner, frame_inner M.transpose, Matrix.transpose_transpose, add_comm]

private theorem diagonal_eval (s : Fin r → ℝ) (z : Row r) (i : Fin r) :
    frame (Matrix.diagonal s) z i = s i * z i := Matrix.mulVec_diagonal s _ i

/-- Any nonzero eigenvalue of the symmetric dilation has magnitude
equal to an actual target singular value. No sorting hypothesis. -/
theorem eigen_abs (S : CompactSVD M r) {z : Row (2*n)}
    (hz : z ≠ 0) (he : dilation M z = x • z) : x = 0 ∨ ∃ i, |x| = S.σ i := by
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  have hl := congrArg (first n) he
  have hr := congrArg (second n) he
  rw [first_dilation, map_smul] at hl
  rw [second_dilation, map_smul] at hr
  let u := frame S.U.transpose (first n z)
  let v := frame S.V.transpose (second n z)
  have hU : S.U.transpose * M = Matrix.diagonal S.σ * S.V.transpose := by
    conv_lhs => enter [2]; rw [S.reconstruct]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, S.orthU, Matrix.one_mul]
  have hV : S.V.transpose * M.transpose = Matrix.diagonal S.σ * S.U.transpose := by
    conv_lhs => enter [2,1]; rw [S.reconstruct]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
      Matrix.diagonal_transpose, ← Matrix.mul_assoc, S.orthV, Matrix.one_mul]
  have hu : frame (Matrix.diagonal S.σ) v = x • u := by
    have h := congrArg (frame S.U.transpose) hl
    rw [frame_mul, hU, map_smul] at h
    exact (frame_mul _ _ _).trans h
  have hv : frame (Matrix.diagonal S.σ) u = x • v := by
    have h := congrArg (frame S.V.transpose) hr
    rw [frame_mul, hV, map_smul] at h
    exact (frame_mul _ _ _).trans h
  by_contra! hn
  have hu₀ : u = 0 := by
    ext i
    have hi := congrArg (fun w : Row r => w i) hu
    have hj := congrArg (fun w : Row r => w i) hv
    change frame (Matrix.diagonal S.σ) v i = x * u i at hi
    change frame (Matrix.diagonal S.σ) u i = x * v i at hj
    rw [diagonal_eval] at hi hj
    have hnz : x^2 - (S.σ i)^2 ≠ 0 := by
      rw [sub_ne_zero, ne_eq, sq_eq_sq_iff_abs_eq_abs, abs_of_pos (S.positive i)]
      exact hn i
    have h : (x^2 - (S.σ i)^2) * u i = 0 := by
      linear_combination -x * hi - (S.σ i) * hj
    exact (mul_eq_zero.mp h).resolve_left hnz
  have hv₀ : v = 0 := by
    rw [hu₀, map_zero] at hv
    exact (smul_eq_zero.mp hv.symm).resolve_left hx
  have h₀ : dilation M z = 0 := by
    apply halves_ext
    · rw [first_dilation,map_zero]
      conv_lhs => enter [1,1]; rw [S.reconstruct]
      rw [← frame_mul]
      change frame _ v = 0
      rw [hv₀,map_zero]
    · rw [second_dilation,map_zero]
      conv_lhs => enter [1,1,1]; rw [S.reconstruct]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
        Matrix.diagonal_transpose, ← frame_mul, ← frame_mul]
      change frame _ (frame _ u) = 0
      rw [hu₀,map_zero,map_zero]
  exact hz ((smul_eq_zero.mp (he.symm.trans h₀)).resolve_left hx)

/-- Retained sets agree, even when singular values are repeated. -/
theorem retained_iff (ha : 0 < a) (he : retainedRank σ a k = retainedRank σ a l)
    (i : Fin r) : 2*step a k < σ i ↔ 2*step a l < σ i := by
  let s := fun j => univ.filter fun i => 2*step a j < σ i
  have hmono : Monotone s := by
    intro u v huv t ht
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (step_anti ha huv) (by norm_num)) (mem_filter.mp ht).2⟩
  have h : s k = s l := by
    rcases le_total k l with h|h
    · exact eq_of_subset_of_card_le (hmono h) he.ge
    · exact (eq_of_subset_of_card_le (hmono h) he.le).symm
  simpa only [s, mem_filter, mem_univ, true_and] using
    (show i ∈ s k ↔ i ∈ s l by rw [h])

/-- Compact annulus containing every possible disagreement between
the scalar response functions at the two scales. -/
def gap (a b : ℝ) : Set ℝ := {x | min a b ≤ |x| ∧ |x| ≤ max (2*a) (2*b)}

theorem gap_compact (a b : ℝ) : IsCompact (gap a b) := by
  apply (isCompact_Icc (a := -(max (2*a) (2*b))) (b := max (2*a) (2*b))).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const)
  · exact fun _ h => abs_le.mp h.2

theorem response_low (ha : 0 < a) (hx : |x| ≤ a) : response a x = 0 := by
  rw [response, f_zero, mul_zero]
  rwa [abs_div,abs_of_pos ha,div_le_iff₀ ha,one_mul]

theorem response_high (ha : 0 < a) (hx : 2*a ≤ |x|) : response a x = x := by
  rw [response, f_eq, mul_div_cancel₀ _ ha.ne']
  rwa [abs_div,abs_of_pos ha,le_div_iff₀ ha]

theorem response_off_gap (ha : 0 < a) (hb : 0 < b) (hx : x ∉ gap a b) :
    response a x = response b x := by
  by_cases h : min a b ≤ |x|
  · have hs := le_of_not_ge (fun he => hx ⟨h,he⟩)
    rw [response_high ha ((le_max_left _ _).trans hs),
      response_high hb ((le_max_right _ _).trans hs)]
  · have hs := le_of_not_ge h
    rw [response_low ha (hs.trans (min_le_left _ _)), response_low hb (hs.trans (min_le_right _ _))]

theorem avoids_gap (S : CompactSVD M r) (ha : 0 < a)
    (hk : ¬ Transition S.σ a k) (hl : ¬ Transition S.σ a l)
    (he : retainedRank S.σ a k = retainedRank S.σ a l) {z : Row (2*n)}
    (hz : z ≠ 0) (hv : dilation M z = x • z) : x ∉ gap (step a k) (step a l) := by
  intro hx
  rcases eigen_abs S hz hv with h|⟨i,hi⟩
  · have hmin := lt_min (step_pos ha k) (step_pos ha l)
    exact (not_le.mpr hmin) (by simpa [h] using hx.1)
  · obtain ⟨h₁,h₂⟩ := hx
    rw [hi] at h₁ h₂
    have hm := retained_iff ha he i
    by_cases h : 2*step a k < S.σ i
    · exact not_le.mpr (max_lt h (hm.mp h)) h₂
    · rcases min_le_iff.mp h₁ with h₁|h₁
      · exact hk ⟨i,h₁,le_of_not_gt h⟩
      · exact hl ⟨i,h₁,le_of_not_gt (mt hm.mpr h)⟩

/-- Absence of an eigenvalue from a compact annulus persists under
sufficiently small perturbations, uniformly over all unit vectors. -/
theorem local_gap (S : CompactSVD M r) (ha : 0 < a)
    (hk : ¬ Transition S.σ a k) (hl : ¬ Transition S.σ a l)
    (he : retainedRank S.σ a k = retainedRank S.σ a l) :
    ∀ᶠ Z in 𝓝 (0 : Sq (2*n)), ∀ (v : Row (2*n)) (x : ℝ), ‖v‖ = 1 →
      (dilation M + Z) v = x • v →
      response (step a k) x = response (step a l) x := by
  let s := gap (step a k) (step a l) ×ˢ Metric.sphere (0 : Row (2*n)) 1
  let U := {p : Sq (2*n) × ℝ × Row (2*n) |
    (dilation M + p.1) p.2.2 ≠ p.2.1 • p.2.2}
  have hc : IsCompact s := (gap_compact _ _).prod (isCompact_sphere _ _)
  have ho : IsOpen U := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hsub : {(0 : Sq (2*n))} ×ˢ s ⊆ U := by
    rintro ⟨Z,x,v⟩ ⟨rfl,hx,hv⟩ hv'
    change (dilation M + 0) v = x • v at hv'
    rw [add_zero] at hv'
    have hn : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
    exact avoids_gap S ha hk hl he (norm_ne_zero_iff.mp (by rw [hn];norm_num)) hv' hx
  obtain ⟨u,v,hu,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton hc ho hsub
  filter_upwards [hu.mem_nhds (h₁ (Set.mem_singleton _))] with Z hZ w x hw hw'
  apply response_off_gap (step_pos ha _) (step_pos ha _)
  intro hx
  have hmem : (x,w) ∈ s := ⟨hx, by simpa [Metric.mem_sphere] using hw⟩
  exact h₃ (show (Z,x,w) ∈ u ×ˢ v from ⟨hZ,h₂ hmem⟩) hw'

end Fast.Windows
