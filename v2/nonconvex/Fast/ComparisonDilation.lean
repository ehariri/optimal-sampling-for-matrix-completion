import Fast.ComparisonFrames
import Fast.Isometry
import Fast.NumericsPower

/-!
# One family of mask tests for the comparison and numerical frames

Use the same doubled true frame and the same left and right tests
regardless of the input to the singular block computation. The exact
eigen-equations, including the inverse of the selected block, follow
by doubling the singular equations already needed by the power method.
-/

open Fast.Recovery Fast.Transport Fast.Numerics Fast.Isometry ContinuousLinearMap
open scoped InnerProduct
noncomputable section
namespace Fast.Comparison

variable {n q r K : ℕ} {Y Y₀ : Sq n} {M : MatrixCompletion.Mat n n}
    {S : MatrixCompletion.CompactSVD M r} {B : Fin K → Sq (2*n)}
    {w : Entry n → ℝ} {m η H Δ a : ℝ}

/-- Place a pair of frames on the diagonal of the doubled space. -/
def diag (U V : Numerics.Block n q) : Numerics.Block (2*n) (2*q) :=
  stack (U.comp (first q)) (V.comp (second q))

/-- An off-diagonal action. -/
def swap (A B : Sq n) : Sq (2*n) :=
  stack (A.comp (second n)) (B.comp (first n))

def symm (A : Sq n) : Sq (2*n) := swap A (A†)

def inL (q : ℕ) : Numerics.Block (2*q) q := stack (.id ℝ _) 0
def inR (q : ℕ) : Numerics.Block (2*q) q := stack 0 (.id ℝ _)

@[simp] theorem first_diag (U V : Numerics.Block n q) (z : Row (2*q)) :
    first n (diag U V z) = U (first q z) := first_pair _ _
@[simp] theorem second_diag (U V : Numerics.Block n q) (z : Row (2*q)) :
    second n (diag U V z) = V (second q z) := second_pair _ _
@[simp] theorem first_swap (A B : Sq n) (z : Row (2*n)) :
    first n (swap A B z) = A (second n z) := first_pair _ _
@[simp] theorem second_swap (A B : Sq n) (z : Row (2*n)) :
    second n (swap A B z) = B (first n z) := second_pair _ _
@[simp] theorem first_inL (x : Row q) : first q (inL q x) = x := first_pair _ _
@[simp] theorem second_inL (x : Row q) : second q (inL q x) = 0 := second_pair _ _
@[simp] theorem first_inR (x : Row q) : first q (inR q x) = 0 := first_pair _ _
@[simp] theorem second_inR (x : Row q) : second q (inR q x) = x := second_pair _ _

theorem diag_iso {U V : Numerics.Block n q} (hu : Ortho U) (hv : Ortho V) :
    Ortho (diag U V) := by
  intro z
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_halves, norm_sq_halves z, first_diag, second_diag, hu _, hv _]

theorem inL_norm (q : ℕ) : ‖inL q‖ ≤ 1 := by
  apply Ortho.norm
  intro z
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_halves, first_inL, second_inL, norm_zero, pow_two (0:ℝ), mul_zero, add_zero]

theorem inR_norm (q : ℕ) : ‖inR q‖ ≤ 1 := by
  apply Ortho.norm
  intro z
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_halves, first_inR, second_inR, norm_zero, pow_two (0:ℝ), mul_zero, zero_add]

theorem swap_norm {A B : Sq n} {c : ℝ} (ha : ‖A‖ ≤ c) (hb : ‖B‖ ≤ c) :
    ‖swap A B‖ ≤ c := by
  have hc := (norm_nonneg _).trans ha
  apply opNorm_le_bound _ hc
  intro z
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq_halves, first_swap, second_swap, mul_pow, norm_sq_halves z, mul_add, add_comm]
  exact add_le_add
    ((pow_le_pow_left₀ (norm_nonneg _) (le_of_opNorm_le B hb _) 2).trans_eq (mul_pow _ _ 2))
    ((pow_le_pow_left₀ (norm_nonneg _) (le_of_opNorm_le A ha _) 2).trans_eq (mul_pow _ _ 2))

theorem symm_sub (A B : Sq n) : symm (A-B) = symm A - symm B := by
  apply ContinuousLinearMap.ext
  intro z
  apply halves_ext <;> simp [symm]

theorem symm_distance (A B : Sq n) : ‖symm A - symm B‖ ≤ ‖A-B‖ := by
  rw [← symm_sub]
  exact swap_norm le_rfl (adjoint.norm_map _).le

theorem doubled_equations (u : Plus Y q) :
    (symm Y).comp (diag u.U u.V) = (diag u.U u.V).comp (swap u.S u.S) := by
  apply ContinuousLinearMap.ext
  intro z
  apply halves_ext
  · simp only [symm, comp_apply, first_swap, second_diag, first_diag]
    exact congrArg (fun X : Numerics.Block n q => X (second q z)) u.forward
  · simp only [symm, comp_apply, second_swap, second_diag, first_diag]
    exact congrArg (fun X : Numerics.Block n q => X (first q z)) u.backward

theorem doubled_inverse (u : Plus Y q) :
    (swap u.S u.S).comp (swap u.R u.R) = ContinuousLinearMap.id ℝ (Row (2*q)) := by
  apply ContinuousLinearMap.ext
  intro z
  apply halves_ext
  · simp only [comp_apply, first_swap, second_swap, id_apply]
    exact congrArg (fun X : Sq q => X (first q z)) u.inv
  · simp only [comp_apply, first_swap, second_swap, id_apply]
    exact congrArg (fun X : Sq q => X (second q z)) u.inv

/-- All mask tests on one fixed side. They involve neither a numerical
basis nor a comparison basis, only the true dilation frame. -/
structure Tests (b : Entry n ≃ Entry n) (w : Entry n → ℝ) (m η : ℝ)
    (B : Fin K → Sq (2*n)) (W : Numerics.Block (2*n) (2*r))
    (P : Numerics.Block n (2*n)) : Prop where
  ordinary : Forest η B P W
  weighted : ∀ i, Forest η B ((weight (fun t => w (b (i,t)))).comp P) W
  coordinate : ∀ i, Forest η B ((1/m : ℝ) • ((coord i).comp P)) W

structure Coefficients (S : MatrixCompletion.CompactSVD M r)
    (w : Entry n → ℝ) (m η : ℝ) (B : Fin K → Sq (2*n)) : Prop where
  tree : Coeff η B
  left : Tests (cols n) w m η B (block S.U S.V) (first n)
  right : Tests (rows n) w m η B (block S.U S.V) (second n)

/-- The signal bound is intentionally absent. The identity below
puts both inputs into the same physical units. -/
structure NearbyInput (M : MatrixCompletion.Mat n n) (B : Fin K → Sq (2*n))
    (a Δ : ℝ) (Y : Sq n) : Prop where
  distance : ‖symm Y - (a⁻¹ • dilation M + atOne B)‖ ≤ Δ
  small : Δ ≤ 1/200

namespace NearbyInput

theorem of_normalized {X X₀ : Mat n} (ha : 0 < a)
    (hx : action X = a • Y) (hx₀ : action X₀ = a • Y₀)
    (hid : symm Y₀ = a⁻¹ • dilation M + atOne B)
    (hΔ : op (X-X₀) ≤ Δ*a) (hs : Δ ≤ 1/200) : NearbyInput M B a Δ Y := by
  refine ⟨?_, hs⟩
  rw [← hid]
  apply (symm_distance _ _).trans
  rw [op, action_sub, hx, hx₀, ← _root_.smul_sub a Y Y₀, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
    mul_comm Δ] at hΔ
  exact (mul_le_mul_iff_right₀ ha).mp hΔ

def doubled (hy : NearbyInput M B a Δ Y) (hc : Coefficients S w m η B)
    (h : TestBudget w m H η K) (u : Plus Y q)
    (P : Numerics.Block n (2*n)) (J : Numerics.Block (2*q) q)
    (hp : ‖P‖ ≤ 1) (hj : ‖J‖ ≤ 1) : Dilation n r q where
  W := block S.U S.V
  C := block S.U.transpose S.V.transpose
  N := a⁻¹ • dilation M
  B := symm Y - a⁻¹ • dilation M
  B₀ := atOne B
  L := diag u.U u.V
  S := swap u.S u.S
  R := swap u.R u.R
  J := J
  side := P
  true_iso := block_iso S
  selected_iso := diag_iso u.left u.right
  true_range := block_range S _
  eigen := by rw [add_sub_cancel, doubled_equations]
  inverse := doubled_inverse u
  threshold := swap_norm u.inverse_bound u.inverse_bound
  combine := hj
  restrict := hp
  small := (h.dilation_small hc.tree (Z := symm Y - a⁻¹ • dilation M)
    (by rw [sub_sub]; exact hy.distance.trans hy.small)).1
  reference := (h.dilation_small hc.tree (Z := atOne B) (by rw [sub_self, norm_zero]; norm_num)).2

def left (hy : NearbyInput M B a Δ Y) (hc : Coefficients S w m η B)
    (h : TestBudget w m H η K) (u : Plus Y q) :
    Side (cols n) w m η Δ B (frame S.U) u.U where
  d := hy.doubled hc h u (first n) (inL q) (first_contracts n) (inL_norm q)
  basis := by
    change (first n).comp ((diag u.U u.V).comp (inL q)) = u.U
    exact ContinuousLinearMap.ext fun x => by simp
  iso := u.left
  reference := rfl
  perturb := by
    change ‖symm Y - a⁻¹ • dilation M - atOne B‖ ≤ Δ
    rw [sub_sub]
    exact hy.distance
  combine := first r
  source := ContinuousLinearMap.ext (first_block S.U S.V)
  ordinary := hc.left.ordinary
  weighted := hc.left.weighted
  coordinate := hc.left.coordinate

def right (hy : NearbyInput M B a Δ Y) (hc : Coefficients S w m η B)
    (h : TestBudget w m H η K) (u : Plus Y q) :
    Side (rows n) w m η Δ B (frame S.V) u.V where
  d := hy.doubled hc h u (second n) (inR q) (second_contracts n) (inR_norm q)
  basis := by
    change (second n).comp ((diag u.U u.V).comp (inR q)) = u.V
    exact ContinuousLinearMap.ext fun x => by simp
  iso := u.right
  reference := rfl
  perturb := by
    change ‖symm Y - a⁻¹ • dilation M - atOne B‖ ≤ Δ
    rw [sub_sub]
    exact hy.distance
  combine := second r
  source := ContinuousLinearMap.ext (second_block S.U S.V)
  ordinary := hc.right.ordinary
  weighted := hc.right.weighted
  coordinate := hc.right.coordinate

end NearbyInput

end Fast.Comparison
