import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transport of a sampling isometry between different tangent spaces

Here `S` is the observation map divided by the square root of the sampling
probability. The centered sampling operator is `S† S - I`. Only the true
tangent `T` is required to satisfy a quadratic restricted isometry. The
other spaces can depend arbitrarily on the same sampling map.
-/

open scoped RealInnerProductSpace InnerProduct
noncomputable section

namespace Fast.Transport

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : E →L[ℝ] F} {T : Submodule ℝ E} {δ η : ℝ} {x y : E}

/-- The usual quadratic isometry on the true tangent. -/
def RIP (S : E →L[ℝ] F) (T : Submodule ℝ E) (δ : ℝ) : Prop :=
  ∀ z ∈ T, |‖S z‖ ^ 2 - ‖z‖ ^ 2| ≤ δ * ‖z‖ ^ 2

/-- One true tangent approximant must work in both metrics. -/
def Nearby (S : E →L[ℝ] F) (T : Submodule ℝ E) (η : ℝ) (x : E) : Prop :=
  ∃ z ∈ T, ‖x - z‖ ≤ η * ‖x‖ ∧ ‖S (x - z)‖ ≤ η * ‖x‖

def pairing (S : E →L[ℝ] F) (x y : E) : ℝ :=
  ⟪S x, S y⟫ - ⟪x, y⟫

private theorem polarization (hr : RIP S T δ) (hx : x ∈ T) (hy : y ∈ T) :
    2 * |pairing S x y| ≤ δ * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h₁ := abs_le.mp (hr _ (T.add_mem hx hy))
  have h₂ := abs_le.mp (hr _ (T.sub_mem hx hy))
  rw [map_add, norm_add_sq_real, norm_add_sq_real] at h₁
  rw [map_sub, norm_sub_sq_real, norm_sub_sq_real] at h₂
  unfold pairing
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

/-- Polarize after equalizing the lengths. There is no loss in the
restricted isometry constant. -/
theorem RIP.bilinear (hr : RIP S T δ) (hx : x ∈ T) (hy : y ∈ T) :
    |pairing S x y| ≤ δ * ‖x‖ * ‖y‖ := by
  by_cases h₁ : x = 0
  · simp [h₁, pairing]
  by_cases h₂ : y = 0
  · simp [h₂, pairing]
  have hp := polarization hr (T.smul_mem ‖y‖ hx) (T.smul_mem ‖x‖ hy)
  have he : pairing S (‖y‖ • x) (‖x‖ • y) = (‖x‖ * ‖y‖) * pairing S x y := by
    simp only [pairing, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ * ‖y‖)] at hp
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hp
  apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr h₁) (norm_pos_iff.mpr h₂))
  linarith only [hp]

theorem RIP.sample_norm (hr : RIP S T δ) (hδ : 0 ≤ δ) (hx : x ∈ T) :
    ‖S x‖ ≤ (1 + δ / 2) * ‖x‖ := by
  have hu := (abs_le.mp (hr x hx)).2
  have hsq : ‖S x‖ ^ 2 ≤ ((1 + δ / 2) * ‖x‖) ^ 2 := by
    linarith only [hu, sq_nonneg (δ * ‖x‖)]
  exact le_of_sq_le_sq hsq (by positivity)

private theorem cauchy (S : E →L[ℝ] F) (x y : E) :
    |pairing S x y| ≤ ‖S x‖ * ‖S y‖ + ‖x‖ * ‖y‖ :=
  (abs_sub _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))

private theorem expand (S : E →L[ℝ] F) (x y u v : E) :
    |pairing S x y| ≤ |pairing S u v| + |pairing S (x-u) v| +
      |pairing S u (y-v)| + |pairing S (x-u) (y-v)| := by
  have he : pairing S x y = pairing S u v + pairing S (x-u) v +
      pairing S u (y-v) + pairing S (x-u) (y-v) := by
    simp only [pairing, map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add_right
    ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)) _)

/-- The quantitative loss separates the ordinary error from the sampled
error. This estimate does not need smallness of either parameter. -/
theorem transfer_exact (hr : RIP S T δ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hx : Nearby S T η x) (hy : Nearby S T η y) :
    |pairing S x y| ≤ (δ + (4 + 3*δ)*η + (6 + 2*δ)*η^2) * ‖x‖ * ‖y‖ := by
  obtain ⟨u, hu, hxu, hsxu⟩ := hx
  obtain ⟨v, hv, hyv, hsyv⟩ := hy
  have hu' : ‖u‖ ≤ (1 + η) * ‖x‖ := by
    have h := norm_sub_norm_le u x
    rw [norm_sub_rev] at h
    linarith only [h, hxu]
  have hv' : ‖v‖ ≤ (1 + η) * ‖y‖ := by
    have h := norm_sub_norm_le v y
    rw [norm_sub_rev] at h
    linarith only [h, hyv]
  have hsu := (hr.sample_norm hδ hu).trans (mul_le_mul_of_nonneg_left hu' (by positivity))
  have hsv := (hr.sample_norm hδ hv).trans (mul_le_mul_of_nonneg_left hv' (by positivity))
  have h₀ := (hr.bilinear hu hv).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hu' hδ) hv' (norm_nonneg _) (by positivity))
  have h₁ := (cauchy S (x-u) v).trans (add_le_add
    (mul_le_mul hsxu hsv (norm_nonneg _) (by positivity))
    (mul_le_mul hxu hv' (norm_nonneg _) (by positivity)))
  have h₂ := (cauchy S u (y-v)).trans (add_le_add
    (mul_le_mul hsu hsyv (norm_nonneg _) (by positivity))
    (mul_le_mul hu' hyv (norm_nonneg _) (by positivity)))
  have h₃ := (cauchy S (x-u) (y-v)).trans (add_le_add
    (mul_le_mul hsxu hsyv (norm_nonneg _) (by positivity))
    (mul_le_mul hxu hyv (norm_nonneg _) (by positivity)))
  exact ((expand S x y u v).trans (add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃)).trans_eq
    (by ring)

/-- Bilinear transfer even when the two vectors belong to different spaces. -/
theorem transfer (hr : RIP S T δ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hx : Nearby S T η x) (hy : Nearby S T η y) :
    |pairing S x y| ≤ (δ + 15 * η) * ‖x‖ * ‖y‖ := by
  have hc : δ + (4 + 3*δ)*η + (6 + 2*δ)*η^2 ≤ δ + 15 * η := by
    linarith only [mul_le_mul_of_nonneg_right hδ' hη,
      mul_le_mul_of_nonneg_right hδ' (sq_nonneg η), mul_le_mul_of_nonneg_right hη' hη]
  exact (transfer_exact hr hδ hη hx hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (norm_nonneg _))

section Projection

variable [CompleteSpace E] [CompleteSpace F]
    {U V : Submodule ℝ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- For a rescaled mask this is the usual centered sampling operator. -/
def centered (S : E →L[ℝ] F) : E →L[ℝ] E :=
  S†.comp S - ContinuousLinearMap.id ℝ E

theorem centered_inner (S : E →L[ℝ] F) (x y : E) :
    ⟪centered S x, y⟫ = pairing S x y := by
  simp only [centered, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, pairing]

/-- Test against the projected output itself. The conclusion uses an
orthogonal projection and does not assume the result of this test. -/
theorem projected (hr : RIP S T δ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hx : Nearby S T η x)
    (hu : ∀ z ∈ U, Nearby S T η z) :
    ‖U.starProjection (centered S x)‖ ≤ (δ + 15 * η) * ‖x‖ := by
  let z := U.starProjection (centered S x)
  have hz : z ∈ U := U.starProjection_apply_mem _
  have he : pairing S x z = ‖z‖ ^ 2 := by
    have ho := Submodule.starProjection_inner_eq_zero (centered S x) z hz
    change ⟪centered S x - z, z⟫ = 0 at ho
    rw [inner_sub_left, centered_inner, real_inner_self_eq_norm_sq] at ho
    exact sub_eq_zero.mp ho
  have hb := transfer hr hδ hδ' hη hη' hx (hu z hz)
  rw [he, abs_of_nonneg (sq_nonneg _), sq] at hb
  change ‖z‖ ≤ _
  by_cases h : z = 0
  · rw [h, norm_zero]; positivity
  exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr h)

/-- Operator-norm transport from `V` to `U` through the centered mask. -/
theorem transport (hr : RIP S T δ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hv : ∀ z ∈ V, Nearby S T η z)
    (hu : ∀ z ∈ U, Nearby S T η z) :
    ‖U.starProjection.comp ((centered S).comp V.starProjection)‖ ≤ δ + 15 * η := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  exact (projected hr hδ hδ' hη hη' (hv _ (V.starProjection_apply_mem z)) hu).trans
    (mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le z) (by positivity))

end Projection


/-- Tangent vectors have a column-supported and a row-supported term
that can be chosen orthogonal in the ordinary metric. -/
theorem Nearby.orthogonal_sum (hη : 0 ≤ η) (hx : Nearby S T η x)
    (hy : Nearby S T η y) (ho : ⟪x, y⟫ = 0) : Nearby S T (2 * η) (x+y) := by
  obtain ⟨u, hu, hxu, hsxu⟩ := hx
  obtain ⟨v, hv, hyv, hsyv⟩ := hy
  have he : ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 := by rw [norm_add_sq_real, ho]; ring
  have h₁ : ‖x‖ ≤ ‖x+y‖ :=
    le_of_sq_le_sq (by rw [he]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
  have h₂ : ‖y‖ ≤ ‖x+y‖ :=
    le_of_sq_le_sq (by rw [he]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)
  have hs : η * ‖x‖ + η * ‖y‖ ≤ 2 * η * ‖x+y‖ := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hη, mul_le_mul_of_nonneg_left h₂ hη]
  refine ⟨u+v, T.add_mem hu hv, ?_, ?_⟩
  · rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add hxu hyv).trans hs)
  · rw [add_sub_add_comm, map_add]
    exact (norm_add_le _ _).trans ((add_le_add hsxu hsyv).trans hs)

section Frames

/-! ## From row and column estimates to tangent approximants

Model a real matrix as a Euclidean vector indexed by its entries.
An equivalence `b : I × J ≃ K` specifies the order of the coordinates.
Use the identity for fibers along rows and the product swap for fibers
along columns. All fiber weights below come from the same function `w`.
-/

abbrev Vec (K : Type*) [Fintype K] := EuclideanSpace ℝ K

variable {I J K G : Type*} [Fintype I] [Fintype J] [Fintype K]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Entrywise weighting, including the rescaled observation map. -/
def weight (w : K → ℝ) : Vec K →L[ℝ] Vec K :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun i => w i * x i)
    map_add' := by intro x y; ext i; simp [mul_add]
    map_smul' := by intro c x; ext i; simp; ring }

@[simp] theorem weight_apply (w : K → ℝ) (x : Vec K) (i : K) :
    weight w x i = w i * x i := rfl

/-- The centered map of a real diagonal sampler is diagonal. -/
theorem weight_centered (w : K → ℝ) :
    centered (weight w) = weight (fun i => (w i)^2 - 1) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [centered_inner, pairing, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [weight_apply, RCLike.inner_apply, conj_trivial]
  ring

def fiber (b : I × J ≃ K) (x : Vec K) (i : I) : Vec J :=
  WithLp.toLp 2 (fun j => x (b (i,j)))

/-- Separate the squared Frobenius norm over rows or columns. -/
theorem sum_fibers (b : I × J ≃ K) (x : Vec K) :
    ‖x‖^2 = ∑ i, ‖fiber b x i‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp b (fun k => ‖x k‖^2), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- A frame maps each coefficient vector to one row or one column. -/
def synth (b : I × J ≃ K) (L : G →L[ℝ] Vec J) (c : I → G) : Vec K :=
  WithLp.toLp 2 (fun k => L (c (b.symm k).1) (b.symm k).2)

omit [Fintype I] in
@[simp] theorem synth_fiber (b : I × J ≃ K) (L : G →L[ℝ] Vec J) (c : I → G) (i : I) :
    fiber b (synth b L c) i = L (c i) := by
  ext j
  change L (c (b.symm (b (i,j))).1) (b.symm (b (i,j))).2 = L (c i) j
  rw [Equiv.symm_apply_apply]

omit [Fintype I] in
theorem fiber_weight (b : I × J ≃ K) (w : K → ℝ) (x : Vec K) (i : I) :
    fiber b (weight w x) i = weight (fun j => w (b (i,j))) (fiber b x i) := rfl

omit [Fintype I] in
theorem fiber_sub (b : I × J ≃ K) (x y : Vec K) (i : I) :
    fiber b (x-y) i = fiber b x i - fiber b y i := rfl

private theorem fiber_bound {b : I × J ≃ K} {x y : Vec K} (hη : 0 ≤ η)
    (hf : ∀ i, ‖fiber b x i‖ ≤ η * ‖fiber b y i‖) : ‖x‖ ≤ η * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sum_fibers b x, sum_fibers b y, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hf i) 2

/-- Frame closeness in operator norm and in every weighted fiber
gives both estimates, without charging the number of fibers. -/
theorem replace_frame {b : I × J ≃ K} {L L₀ : G →L[ℝ] Vec J}
    {w : K → ℝ} {T₀ : Submodule ℝ (Vec K)} (c : I → G)
    (hη : 0 ≤ η) (hL : ∀ z, ‖L z‖ = ‖z‖)
    (ht : synth b L₀ c ∈ T₀) (ho : ‖L - L₀‖ ≤ η)
    (hs : ∀ i, ‖(weight (fun j => w (b (i,j)))).comp (L - L₀)‖ ≤ η) :
    Nearby (weight w) T₀ η (synth b L c) := by
  refine ⟨synth b L₀ c, ht, fiber_bound (b := b) hη ?_, fiber_bound (b := b) hη ?_⟩
  · intro i
    rw [fiber_sub, synth_fiber, synth_fiber, hL]
    exact ((L-L₀).le_opNorm (c i)).trans (mul_le_mul_of_nonneg_right ho (norm_nonneg _))
  · intro i
    rw [fiber_weight, fiber_sub, synth_fiber, synth_fiber, hL]
    exact (((weight (fun j => w (b (i,j)))).comp (L-L₀)).le_opNorm (c i)).trans
      (mul_le_mul_of_nonneg_right (hs i) (norm_nonneg _))


/-- The true tangent isometry already controls the weighted true frame
on every individual row or column. Test on a single nonzero fiber. -/
theorem true_frame_test {b : I × J ≃ K} {L : G →L[ℝ] Vec J}
    {w : K → ℝ} {T₀ : Submodule ℝ (Vec K)}
    (hr : RIP (weight w) T₀ δ) (hδ : 0 ≤ δ)
    (hL : ∀ z, ‖L z‖ = ‖z‖) (ht : ∀ c, synth b L c ∈ T₀) (i : I) :
    ‖(weight (fun j => w (b (i,j)))).comp L‖ ≤ 1 + δ / 2 := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  let x := synth b L (Pi.single i z)
  have hx : ‖x‖ = ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sum_fibers b x, Finset.sum_eq_single i]
    · simp only [x, synth_fiber, Pi.single_eq_same, hL]
    · intro k _ hk
      simp [x, Pi.single_eq_of_ne hk]
    · simp
  have hi : ‖fiber b (weight w x) i‖ ≤ ‖weight w x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sum_fibers b (weight w x)]
    exact Finset.single_le_sum (f := fun k => ‖fiber b (weight w x) k‖^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have hv := hi.trans (hr.sample_norm hδ (ht (Pi.single i z)))
  rw [hx, fiber_weight] at hv
  simp only [x, synth_fiber, Pi.single_eq_same] at hv
  exact hv

/-- Apply the two replacements to an orthogonal tangent decomposition.
The two fiber orders `b` and `b'` can transpose the same entries. -/
theorem tangent_replacement {I' J' H : Type*} [Fintype I'] [Fintype J']
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {b : I × J ≃ K} {b' : I' × J' ≃ K} {L L₀ : G →L[ℝ] Vec J}
    {R R₀ : H →L[ℝ] Vec J'} {w : K → ℝ} {T₀ : Submodule ℝ (Vec K)} {x : Vec K}
    (hη : 0 ≤ η) (hL : ∀ z, ‖L z‖ = ‖z‖) (hR : ∀ z, ‖R z‖ = ‖z‖)
    (ht : ∀ c, synth b L₀ c ∈ T₀) (ht' : ∀ c, synth b' R₀ c ∈ T₀)
    (ho : ‖L - L₀‖ ≤ η) (ho' : ‖R - R₀‖ ≤ η)
    (hs : ∀ i, ‖(weight (fun j => w (b (i,j)))).comp (L - L₀)‖ ≤ η)
    (hs' : ∀ i, ‖(weight (fun j => w (b' (i,j)))).comp (R - R₀)‖ ≤ η)
    (hx : ∃ c d, x = synth b L c + synth b' R d ∧ ⟪synth b L c, synth b' R d⟫ = 0) :
    Nearby (weight w) T₀ (2 * η) x := by
  obtain ⟨c, d, rfl, hcd⟩ := hx
  exact Nearby.orthogonal_sum hη
    (replace_frame c hη hL (ht c) ho hs) (replace_frame d hη hR (ht' d) ho' hs') hcd

/-- Rescaling the mask by the inverse square root gives precisely the
centered multiplier used in the matrix iteration. -/
theorem centered_mask [DecidableEq K] (Ω : Finset K) {p : ℝ} (hp : 0 < p) :
    centered (weight (fun i => if i ∈ Ω then 1 / Real.sqrt p else 0)) =
      weight (fun i => (if i ∈ Ω then 1 / p else 0) - 1) := by
  rw [weight_centered]
  congr 1
  funext i
  by_cases hi : i ∈ Ω <;> simp [hi, Real.sq_sqrt hp.le]

section Split

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Projecting the columns commutes with restricting the row space.
The projected row coefficients are linear combinations of the old ones. -/
private theorem project_exchange (P : Vec J →L[ℝ] Vec J) (R : H →L[ℝ] Vec I)
    (d : J → H) :
    ∃ d' : J → H, ∀ i : I,
      fiber (Equiv.refl (I × J)) (synth (Equiv.prodComm J I) R d') i =
      P (fiber (Equiv.refl (I × J)) (synth (Equiv.prodComm J I) R d) i) := by
  let B := EuclideanSpace.basisFun J ℝ
  refine ⟨fun j => ∑ k, (P (B k) j) • d k, ?_⟩
  intro i
  ext j
  let z := fiber (Equiv.refl (I × J)) (synth (Equiv.prodComm J I) R d) i
  change (R (∑ k, (P (B k) j) • d k)) i = P z j
  have hz : (∑ k, (R (d k) i) • B k) = z := B.sum_repr z
  rw [← hz, map_sum, map_sum]
  rw [← EuclideanSpace.basisFun_inner I ℝ (∑ k, R ((P (B k) j) • d k)) i,
    ← EuclideanSpace.basisFun_inner J ℝ (∑ k, P ((R (d k) i) • B k)) j]
  rw [inner_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, map_smul, real_inner_smul_right, real_inner_smul_right,
    EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_inner, mul_comm]

/-- Orthogonalize the sum of two one-sided frame terms. Their widths
may be different. The new terms retain the same respective frames. -/
theorem orthogonal_split (L : G →L[ℝ] Vec J) (R : H →L[ℝ] Vec I) (c : I → G) (d : J → H) :
    ∃ c' d', synth (Equiv.refl (I × J)) L c + synth (Equiv.prodComm J I) R d =
        synth (Equiv.refl (I × J)) L c' + synth (Equiv.prodComm J I) R d' ∧
      ⟪synth (Equiv.refl (I × J)) L c', synth (Equiv.prodComm J I) R d'⟫ = 0 := by
  let b := Equiv.refl (I × J)
  let b' := Equiv.prodComm J I
  let U := LinearMap.range L.toLinearMap
  let y := synth b' R d
  obtain ⟨d₀, hd₀⟩ := project_exchange U.starProjection R d
  have hp (i : I) : ∃ z : G, L z = U.starProjection (fiber b y i) :=
    U.starProjection_apply_mem _
  choose c₀ hc₀ using hp
  have hc (i : I) : fiber b (synth b L (c+c₀)) i = L (c i) + U.starProjection (fiber b y i) := by
    rw [synth_fiber, Pi.add_apply, map_add, hc₀]
  have hd (i : I) : fiber b (synth b' R (d-d₀)) i = fiber b y i - U.starProjection (fiber b y i) := by
    rw [← hd₀ i]
    ext j
    change R (d j - d₀ j) i = R (d j) i - R (d₀ j) i
    rw [map_sub, PiLp.sub_apply]
  refine ⟨c+c₀, d-d₀, ?_, ?_⟩
  · ext ⟨i,j⟩
    change (fiber b (synth b L c) i) j + (fiber b y i) j =
      (fiber b (synth b L (c+c₀)) i) j + (fiber b (synth b' R (d-d₀)) i) j
    rw [hc, hd, synth_fiber, PiLp.add_apply, PiLp.sub_apply]
    ring
  · rw [PiLp.inner_apply, Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro i _
    change ⟪fiber b (synth b L (c+c₀)) i, fiber b (synth b' R (d-d₀)) i⟫ = 0
    rw [hd, real_inner_comm, synth_fiber]
    exact Submodule.starProjection_inner_eq_zero _ _ (LinearMap.mem_range_self L.toLinearMap _)

/-- A discrepancy of two estimates can use the row space of the first
and the column space of the second. There is no equal-rank assumption. -/
theorem frame_difference {L L₀ : G →L[ℝ] Vec J} {R R₀ : H →L[ℝ] Vec I}
    {w : I × J → ℝ} {T₀ : Submodule ℝ (Vec (I × J))} (c : I → G) (d : J → H)
    (hη : 0 ≤ η) (hL : ∀ z, ‖L z‖ = ‖z‖) (hR : ∀ z, ‖R z‖ = ‖z‖)
    (ht : ∀ z, synth (Equiv.refl (I × J)) L₀ z ∈ T₀)
    (ht' : ∀ z, synth (Equiv.prodComm J I) R₀ z ∈ T₀)
    (ho : ‖L - L₀‖ ≤ η) (ho' : ‖R - R₀‖ ≤ η)
    (hs : ∀ i, ‖(weight (fun j => w (i,j))).comp (L - L₀)‖ ≤ η)
    (hs' : ∀ j, ‖(weight (fun i => w (i,j))).comp (R - R₀)‖ ≤ η) :
    Nearby (weight w) T₀ (2 * η)
      (synth (Equiv.refl (I × J)) L c - synth (Equiv.prodComm J I) R d) := by
  have hn : synth (Equiv.prodComm J I) R (-d) = -synth (Equiv.prodComm J I) R d := by
    ext ⟨i,j⟩
    change R (-d j) i = -R (d j) i
    rw [map_neg, PiLp.neg_apply]
  rw [sub_eq_add_neg, ← hn]
  exact tangent_replacement hη hL hR ht ht' ho ho' hs hs' (orthogonal_split L R c (-d))

end Split

/-- Specialization to an actual mask. The tolerance `η` here is the
individual frame tolerance, before combining the two tangent terms. -/
theorem mask_projected [DecidableEq K] (Ω : Finset K) {p : ℝ} (hp : 0 < p)
    {T₀ U : Submodule ℝ (Vec K)} {x : Vec K}
    (hr : RIP (weight (fun i => if i ∈ Ω then 1 / Real.sqrt p else 0)) T₀ δ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1/2)
    (hx : Nearby (weight (fun i => if i ∈ Ω then 1 / Real.sqrt p else 0)) T₀ (2 * η) x)
    (hu : ∀ z ∈ U,
      Nearby (weight (fun i => if i ∈ Ω then 1 / Real.sqrt p else 0)) T₀ (2 * η) z) :
    ‖U.starProjection (weight (fun i => (if i ∈ Ω then 1 / p else 0) - 1) x)‖ ≤
      (δ + 30 * η) * ‖x‖ := by
  have h := projected hr hδ hδ' (by positivity) (by linarith only [hη']) hx hu
  rw [centered_mask Ω hp] at h
  linarith only [h]

end Frames

end Fast.Transport
