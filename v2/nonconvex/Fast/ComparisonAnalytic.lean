import Fast.ComparisonFilter
import Fast.WindowsCases

/-!
# Finite comparison tests and the exact Gevrey filter

Transfer the symmetric divided differences to the Euclidean matrix
model of a run. The only spectral assumptions are the representation
of the ideal filter in orthogonal coordinates and the choice of singular
block. The differential is specified by its divided-difference formula.
-/

open Fast.Recovery Fast.Numerics Fast.Gevrey Fast.Isometry
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
namespace Fast.Comparison.Spectral

variable {n K : ℕ} {d : Run n} {M : MatrixCompletion.Mat n n}
    {S : MatrixCompletion.CompactSVD M d.r} {μ η C α : ℝ}
    {s : Process n K (Row (2*n))}

/-- A universal constant, shared by all scales and dimensions. -/
def kernelConstant := Classical.choose kernel_bounds

theorem kernel_spec : 1 ≤ kernelConstant ∧ ∀ a : ℝ, 0 < a →
    (∀ x y, |kernel a x y| ≤ kernelConstant) ∧
    ∀ x y z, |kernel a x y - kernel a z y| ≤ (kernelConstant / a) * |x-z| :=
  Classical.choose_spec kernel_bounds

/-- Read the upper-right block. This is used to define the differential
without assuming the remaining blocks vanish. -/
def readBlock (n : ℕ) : Full n →ₗ[ℝ] Mat n where
  toFun H := WithLp.toLp 2 (fun ij => H (Sum.inl ij.1) (Sum.inr ij.2))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

@[simp] theorem read_dil (X : Mat n) : readBlock n (dil X) = X := rfl

theorem read_norm (H : Full n) : ‖readBlock n H‖ ≤ ‖H‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, frob_sq, Fintype.sum_sum_type]
  refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_sum_type]
  simp only [Real.norm_eq_abs]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg _)

/-- Formula for the square-matrix derivative, before any projection. -/
def dividedDifference (A : DiagData (Idx n)) (a : ℝ) (Z : Mat n) : Mat n :=
  readBlock n (A.linear a (dil Z))

theorem derivative_bound {A : DiagData (Idx n)} {a c : ℝ}
    (ha : 0 < a) (hc : 2*kernelConstant ≤ c) (Z : Mat n) :
    ‖dividedDifference A a Z‖ ≤ c * ‖Z‖ := by
  have hk : 0 ≤ kernelConstant := zero_le_one.trans kernel_spec.1
  have hd : ‖dil Z‖ ≤ 2*‖Z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [dil_norm_sq, mul_pow]
    linarith only [sq_nonneg ‖Z‖]
  calc
    _ ≤ ‖A.linear a (dil Z)‖ := read_norm _
    _ ≤ kernelConstant * ‖dil Z‖ := A.linear_norm hk (kernel_spec.2 a ha).1 _
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hd hk,
        mul_le_mul_of_nonneg_right hc (norm_nonneg Z)]

theorem quadratic_bound {A B : DiagData (Idx n)} {a c : ℝ} {X Z U V : Mat n}
    (ha : 0 < a) (hc : 2*kernelConstant ≤ c)
    (hA : A.base = dil (X+Z)) (hB : B.base = dil X)
    (hU : A.filtered a = dil U) (hV : B.filtered a = dil V) :
    ‖U - V - dividedDifference B a Z‖ ≤ c * ‖Z‖^2 / a := by
  have hk : 0 ≤ kernelConstant := zero_le_one.trans kernel_spec.1
  have h := A.quadratic B ha hk (kernel_spec.2 a ha).2
  rw [hA, hB, hU, hV, ← dil_sub (X+Z) X, add_sub_cancel_left, dil_norm_sq] at h
  have hu := (read_norm _).trans h
  rw [map_sub, map_sub, read_dil, read_dil] at hu
  exact hu.trans (div_le_div_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖Z‖)]) ha.le)

variable [NeZero n] {k : ℕ} {B : Fin K → Sq (2*n)}

/-- Exact spectral formulas for one stage. The orthogonal bases
may rotate and vary in dimension across stages. -/
structure Model (d : Run n) (M : MatrixCompletion.Mat n n)
    (B : Fin K → Sq (2*n)) (k : ℕ) where
  Y : Sq n
  normalized : action (d.u k) = d.scale (k+1) • Y
  symmetrized : symm Y = (d.scale (k+1))⁻¹ • dilation M + atOne B
  q : ℕ
  plus : Plus Y q
  space : ∀ z, z ∈ d.U k ↔ normal plus.U plus.V z = 0
  A : Mat n → DiagData (Idx n)
  input : ∀ X, (A X).base = dil X
  response : ∀ X, (A X).filtered (d.scale (k+1)) = dil (d.F k X)
  differential : ∀ Z, d.L k Z = dividedDifference (A (d.u k)) (d.scale (k+1)) Z

def Model.linearization (f : Model d M B k) (ha : 0 < d.scale (k+1))
    (hc : 2*kernelConstant ≤ d.C) : Linearization d M B k where
  Y := f.Y
  normalized := f.normalized
  symmetrized := f.symmetrized
  q := f.q
  plus := f.plus
  space := f.space
  output := response_range f.plus ha f.normalized (A := f.A (d.u k))
    (f.input _).symm (f.response _).symm
  cutoff := cutoff_bound ha (A := f.A (d.u k)) (f.input _).symm (f.response _).symm
  low := by
    intro Z
    rw [f.differential, dividedDifference,
      low_linear f.plus ha f.normalized (A := f.A (d.u k)) (f.input _).symm, map_zero]
  linear := by
    intro Z
    rw [f.differential]
    exact derivative_bound ha hc _
  quadratic := by
    intro Z
    rw [f.differential]
    exact quadratic_bound ha hc (f.input (d.u k + Z)) (f.input (d.u k))
      (f.response _) (f.response _)

/-- Deterministic constructor requiring the tree and forest bounds
only on a finite list independent of the mask. The reference history is
required only for the starting scale actually selected by the data. -/
theorem finite_event
    (h : Parameters d S μ η C α K) (g : Geometry S μ d.p d.δ d.Ω)
    (e : s.Expansion d C α) (f : ∀ k, Model d M (s.B k) k)
    (hk : 2*kernelConstant ≤ d.C)
    {D : Sq (2*n) →ₗ[ℝ] Sq (2*n)} {T : Submodule ℝ (Sq (2*n))}
    (hh : Windows.History S.σ (initial d.p d.data) s.B s.Q D T)
    (family : ℝ → ℕ → Fin K → Sq (2*n))
    (select : family (initial d.p d.data) = s.B)
    (ht : ∀ a k, (a,k) ∈ Windows.casesList d.M S.σ K →
      Coefficients S d.w d.m η (family a k))
    (z : d.X 0 = 0) (hi : Successful d η) : d.Event := by
  have ha : 0 < initial d.p d.data := by simpa [Run.scale] using h.scale_pos g 0
  have he : ∀ k ∈ Windows.tests S.σ (initial d.p d.data) K,
      Coefficients S d.w d.m η (s.B k) := by
    intro j hj
    rw [← select]
    exact ht _ _ (Windows.mem_casesList.mpr ⟨h.listed g, hj⟩)
  exact event h g e (hh.coefficients ha h.series.η_nonneg he)
    (fun j => (f j).linearization (h.scale_pos g _) hk) z hi

end Fast.Comparison.Spectral
