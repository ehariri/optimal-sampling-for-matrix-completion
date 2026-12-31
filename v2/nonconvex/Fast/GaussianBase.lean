import Fast.NumericsFrame

/-!
# The power sketch's starting block
A draw is a family of real columns. We first give a deterministic model of
its action and a continuous right inverse from a lower singular-value bound.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Numerics
noncomputable section
namespace Fast.Gaussian

variable {n r : ℕ}

theorem rightInverse (hn : 2 ≤ n) (V G : Block n r)
    (h : ∀ x : Row r, (1/(n:ℝ)^30)*‖x‖ ≤ ‖((V†).comp G) x‖) :
    ∃ J : Block r r, ‖J‖ ≤ (n:ℝ)^30 ∧
      ((V†).comp G).comp J = ContinuousLinearMap.id ℝ (Row r) := by
  let S := (V†).comp G
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hinj : Function.Injective S.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change ((V†).comp G) x = 0 at hx
    have hx' := h x
    rw [hx, norm_zero] at hx'
    exact norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hx' (by positivity)) (norm_nonneg _))
  let e := LinearEquiv.ofBijective S.toLinearMap
    ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  let J : Block r r := e.symm.toLinearMap.toContinuousLinearMap
  have he : ∀ y, ((V†).comp G) (J y) = y := e.apply_symm_apply
  refine ⟨J, opNorm_le_bound J (by positivity) fun y => ?_, ContinuousLinearMap.ext he⟩
  have h' := h (J y)
  rw [he, one_div, inv_mul_le_iff₀ (by positivity)] at h'
  exact h'

abbrev Draw (n r : ℕ) := Fin r → Fin n → ℝ
def col (z : Fin n → ℝ) : Row n := WithLp.toLp 2 z
def block (g : Draw n r) : Block n r :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Row r) (F' := Row n)
    { toFun := fun x => ∑ j, x j • col (g j)
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [Finset.smul_sum, mul_smul] }

theorem block_apply (g : Draw n r) (x : Row r) : block g x = ∑ j, x j • col (g j) := rfl

/-- Squared Frobenius norm of the draw. -/
def energy (g : Draw n r) := ∑ j, ∑ i, (g j i)^2

theorem continuous_block : Continuous (block (n := n) (r := r)) := by
  let L : Draw n r →ₗ[ℝ] Block n r :=
    { toFun := block
      map_add' := by
        intro g h
        apply ContinuousLinearMap.ext
        intro x
        have hcol : ∀ j, col ((g+h) j) = col (g j) + col (h j) := fun _ => rfl
        simp only [add_apply, block_apply, hcol, smul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c g
        apply ContinuousLinearMap.ext
        intro x
        have hcol : ∀ j, col ((c • g) j) = c • col (g j) := fun _ => rfl
        simp only [RingHom.id_apply, smul_apply, block_apply, hcol, Finset.smul_sum]
        exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _) }
  exact L.continuous_of_finiteDimensional

theorem block_norm_le (g : Draw n r) {B : ℝ} (hB : 0 ≤ B) (hg : energy g ≤ B^2) :
    ‖block g‖ ≤ B := by
  apply opNorm_le_bound _ hB
  intro x
  rw [block_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  apply le_of_sq_le_sq _ (by positivity)
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ‖x j‖) (fun j => ‖col (g j)‖)).trans ?_
  rw [← EuclideanSpace.norm_sq_eq, mul_pow, mul_comm (B^2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  exact hg

theorem max_coord (x : Row r) (hx : 0 < ‖x‖) :
    ∃ j, 0 < |x j| ∧ ‖x‖ ≤ Real.sqrt r * |x j| := by
  have hr : r ≠ 0 := by
    intro hr
    subst r
    simp [EuclideanSpace.norm_eq] at hx
  letI : NeZero r := ⟨hr⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|) Finset.univ_nonempty
  have hb : ‖x‖ ≤ Real.sqrt r * |x j| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
    have h := Finset.sum_le_sum (s := Finset.univ) (f := fun i => ‖x i‖^2)
      (g := fun _ => |x j|^2) (fun i hi => by
        simp only [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hj i hi) _)
    simpa using h
  exact ⟨j, pos_of_mul_pos_right (hx.trans_le hb) (Real.sqrt_nonneg _), hb⟩

/-- After conditioning on the other columns, this event can be tested
against one normal to their span. -/
def smallColumn (V : Block n r) (j : Fin r) (t : ℝ) : Set (Draw n r) :=
  {g | ∃ x : Row r, x j = 1 ∧ ‖(V†) (block g x)‖ < t}

theorem smallColumn_open (V : Block n r) (j : Fin r) (t : ℝ) :
    IsOpen (smallColumn V j t) := by
  unfold smallColumn
  rw [Set.setOf_exists]
  apply isOpen_iUnion
  intro x
  by_cases hx : x j = 1
  · simp only [hx, true_and]
    exact isOpen_lt ((V†).continuous.comp (continuous_block.clm_apply continuous_const)).norm
      continuous_const
  · simp [hx]

theorem smallColumn_cover (V : Block n r) {a : ℝ} (ha : 0 ≤ a) :
    {g | ∃ x : Row r, ‖((V†).comp (block g)) x‖ < a * ‖x‖} ⊆
      ⋃ j, smallColumn V j (Real.sqrt r * a) := by
  rintro g ⟨x,hx⟩
  obtain ⟨j, hj, hj'⟩ := max_coord x (pos_of_mul_pos_right ((norm_nonneg _).trans_lt hx) ha)
  refine Set.mem_iUnion.mpr ⟨j, (x j)⁻¹ • x, ?_, ?_⟩
  · simp [inv_mul_cancel₀ (abs_pos.mp hj)]
  rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_lt_iff₀ hj]
  rw [comp_apply] at hx
  exact hx.trans_le ((mul_le_mul_of_nonneg_left hj' ha).trans_eq (by ring))

theorem unit_normal (b : Fin r → Row (r+1)) :
    ∃ u : Row (r+1), ‖u‖ = 1 ∧ ∀ i, ⟪u, b i⟫ = 0 := by
  let S := Submodule.span ℝ (Set.range b)
  have hdim : Module.finrank ℝ S ≤ r := by
    simpa using finrank_range_le_card (R := ℝ) b
  have he := S.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at he
  haveI : Nontrivial ↥Sᗮ := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ Sᗮ)
  obtain ⟨u, hu⟩ := exists_norm_eq (↥Sᗮ) (c := 1) zero_le_one
  refine ⟨u, hu, fun i => ?_⟩
  rw [real_inner_comm]
  exact (S.mem_orthogonal _).mp u.property _ (Submodule.subset_span (Set.mem_range_self i))

theorem smallColumn_slab (V : Block n (r+1)) (j : Fin (r+1)) (t : ℝ)
    (u : Row (r+1)) (hu : ‖u‖ = 1) (g : Draw n (r+1))
    (h : ∀ i, ⟪u, (V†) (col (g (j.succAbove i)))⟫ = 0)
    (hg : g ∈ smallColumn V j t) : |⟪V u, col (g j)⟫| < t := by
  obtain ⟨x,hx,hg⟩ := hg
  have he : ⟪u,(V†) (block g x)⟫ = ⟪V u, col (g j)⟫ := by
    rw [block_apply, map_sum, inner_sum, Fin.sum_univ_succAbove _ j]
    simp only [map_smul, real_inner_smul_right, h, mul_zero, Finset.sum_const_zero, hx,
      one_mul, add_zero, adjoint_inner_right]
  rw [← he]
  exact (abs_real_inner_le_norm _ _).trans_lt (by rw [hu, one_mul]; exact hg)

end Fast.Gaussian
