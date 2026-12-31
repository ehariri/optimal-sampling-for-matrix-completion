import Fast.NumericsScalar

/-!
# Implemented response in the one-mask recovery theorem

The local input consists of singular-block and basis data, a successful
starting block, the approximation tolerances of the small spectral routine,
and the comparison powers. We derive the exact numerical field expected
by Recovery.Run.Event, including both support assertions. No support or
response-accuracy assumption on the new iterate is made.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Transport
noncomputable section
namespace Fast.Numerics

variable {n q r : ℕ} {Y P : Sq n} {H : Sq n → Sq n}
    {a ρ η m ζ κ ε Δ τ K L : ℝ}

/-- Analytic properties of the ideal cutoff. It is enough to take L equal
to the Frobenius Lipschitz constant times the square root of n. -/
structure FilterLaws (H : Sq n → Sq n) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  lip : ∀ X Z, ‖H X - H Z‖ ≤ L * ‖X - Z‖
  ignores : ∀ {X : Sq n} {j : ℕ} (u : Plus X j) (Z : Sq n),
    (off u.U).comp Z = Z → Z.comp (off u.V) = Z → ‖Z‖ ≤ 1/4 →
    H (u.toBand.top + Z) = H u.toBand.top

theorem Plus.surrogate_filter (u : Plus Y q) (hp : Projection P) (h : FilterLaws H L) :
    H (u.surrogate P) = H Y := by
  have hy := h.ignores u u.toBand.rest u.toBand.low_left u.toBand.low_right u.tail
  rw [show u.toBand.top + u.toBand.rest = Y from add_sub_cancel _ _] at hy
  refine Eq.trans ?_ hy.symm
  apply h.ignores
  · rw [← comp_assoc, off_idem u.left]
  · rw [comp_assoc, comp_assoc, u.toBand.low_right]
  · exact (left_bound u.left.compl _).trans ((left_bound hp.small _).trans u.tail)

/-- Per-step norm error, in normalized coordinates. -/
def error (n : ℕ) (ζ κ L τ : ℝ) :=
  1/2 * (Real.sqrt n * (κ * ζ + ζ)) + 80 * ζ + L * (2*τ)

theorem Plus.implemented (u : Plus Y q) (hp : Projection P) (h : FilterLaws H L)
    (s : Plus.Start u P τ) (c : Core (P.comp Y) (H (P.comp Y)) ζ κ)
    (hζ : ζ ≤ 1/200) : ‖c.out - H Y‖ ≤ error n ζ κ L τ := by
  have hc := (h.lip (P.comp Y) (u.surrogate P)).trans
    (mul_le_mul_of_nonneg_left (u.compressed_error hp (u.weighted hp s)) h.nonneg)
  rw [u.surrogate_filter hp h] at hc
  rw [← sub_add_sub_cancel c.out (H (P.comp Y)) (H Y)]
  exact (norm_add_le _ _).trans (add_le_add (c.accuracy hζ) hc)

theorem scaled_accuracy {X Z : Mat n} {G F : Sq n} {δ : ℝ}
    (ha : 0 ≤ a) (hx : action X = a • G) (hz : action Z = a • F)
    (hd : ‖G-F‖ ≤ δ) (hs : Real.sqrt n * δ ≤ ρ^2) :
    ‖X-Z‖ ≤ ρ^2 * a := by
  apply (matrix_norm_bound X Z).trans
  rw [hx, hz, ← _root_.smul_sub a G F, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  calc
    _ ≤ Real.sqrt n * (a * δ) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hd ha) (by positivity)
    _ = Real.sqrt n * δ * a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs ha

/-- Numerical tolerances. K controls both the sampled tests and 1/m.
ε controls the reference power sums and Δ bounds the change of input
on passing from the reference dilation to the actual dilation. -/
structure Tolerances (n : ℕ) (w : Entry n → ℝ) (m η ρ : ℝ) where
  K : ℝ
  ε : ℝ
  Δ : ℝ
  τ : ℝ
  ζ : ℝ
  κ : ℝ
  L : ℝ
  test : 1 ≤ K
  weights : ∀ i, |w i| ≤ K
  leverage : 1 ≤ K*m
  nonneg : 0 ≤ m
  screen : ζ ≤ 1/200
  gap : 16*τ + 23*ζ < 1
  budget : (ε + 5*K*Δ) * (1 + 4/100) + K * (16*τ + 23*ζ) ≤ η
  accuracy : Real.sqrt n * error n ζ κ L τ ≤ ρ^2

/-- All spectral quantities in a step are in units of the new scale a.
X is the actual physical output, Z the ideal response to the same input.
The small-core product is padded back into ambient coordinates. -/
structure Step (w : Entry n → ℝ) (T : Submodule ℝ (Mat n))
    (r : ℕ) (m η ρ a : ℝ) (input X Z : Mat n) where
  tol : Tolerances n w m η ρ
  positive : 0 ≤ a
  Y : Sq n
  normalized : action input = a • Y
  P : Sq n
  project : Projection P
  H : Sq n → Sq n
  laws : FilterLaws H tol.L
  target : action Z = a • H Y
  q : ℕ
  k : ℕ
  plus : Plus Y q
  start : plus.Start P tol.τ
  middle : Middle (P.comp Y) k
  core : Core (P.comp Y) (H (P.comp Y)) tol.ζ tol.κ
  product : action X = a • core.out
  left : Powers (cols n) w T r tol.ε m tol.Δ plus.U
  right : Powers (rows n) w T r tol.ε m tol.Δ plus.V

namespace Step
variable {w : Entry n → ℝ} {T : Submodule ℝ (Mat n)} {input X Z : Mat n}
    (s : Step w T r m η ρ a input X Z)
include s

theorem accuracy : ‖X-Z‖ ≤ ρ^2 * a :=
  scaled_accuracy s.positive s.product s.target
    (s.plus.implemented s.project s.laws s.start s.core s.tol.screen) s.tol.accuracy

theorem leakage :
    ‖(off s.plus.U).comp s.core.L‖ ≤ 16*s.tol.τ + 23*s.tol.ζ ∧
    ‖(off s.plus.V).comp s.core.R‖ ≤ 16*s.tol.τ + 23*s.tol.ζ := by
  obtain ⟨h₁,h₂⟩ := s.plus.middle_leakage s.project (s.plus.weighted s.project s.start)
    s.middle
  obtain ⟨h₃,h₄⟩ := s.core.leakage s.middle s.tol.screen
  exact ⟨combine_leakage s.plus.left s.middle.left s.core.leftSupport.iso h₁ h₃,
    combine_leakage s.plus.right s.middle.right s.core.rightSupport.iso h₂ h₄⟩

theorem widths : s.core.l ≤ r ∧ s.core.r ≤ r :=
  ⟨(width_le s.core.leftSupport.iso (s.leakage.1.trans_lt s.tol.gap)).trans s.left.d.width,
    (width_le s.core.rightSupport.iso (s.leakage.2.trans_lt s.tol.gap)).trans s.right.d.width⟩

def leftFrame : Frame (cols n) w T r η m :=
  extendFrame (s.left.approx s.tol.test s.tol.weights s.tol.leverage le_rfl).frame
    s.core.leftSupport.iso s.leakage.1 s.tol.gap s.tol.test s.tol.weights s.tol.leverage
    s.tol.nonneg s.tol.budget

def rightFrame : Frame (rows n) w T r η m :=
  extendFrame (s.right.approx s.tol.test s.tol.weights s.tol.leverage le_rfl).frame
    s.core.rightSupport.iso s.leakage.2 s.tol.gap s.tol.test s.tol.weights s.tol.leverage
    s.tol.nonneg s.tol.budget

theorem columns : Supported (cols n) w T r η m X := by
  let K := (s.core.L†).comp (s.core.scalar.raw.comp (onto s.core.R))
  apply column_support s.leftFrame (H := a • K)
  change action X = s.core.L.comp (a • K)
  rw [s.product, Core.out, onto, comp_assoc, comp_smul]

theorem rows_supported : Supported (rows n) w T r η m X := by
  let K := (s.core.R†).comp ((s.core.scalar.raw†).comp (onto s.core.L))
  apply row_support s.rightFrame (H := a • K)
  change (action X)† = s.core.R.comp (a • K)
  rw [s.product, Core.out, map_smulₛₗ, conj_trivial, adjoint_comp, adjoint_comp,
    onto_adjoint, onto_adjoint, onto, comp_assoc, comp_assoc, comp_smul]

end Step

variable [NeZero n]

/-- Numerical data are required only at locally admissible inputs. This
is the event supplied by the successful-start and spectral calculations. -/
def Local (d : Run n) : Prop := ∀ k,
  op (d.input k - d.M) ≤ d.scale (k+1) / 100 →
  op (d.X k - d.M) ≤ 6 * d.scale (k+1) →
  op (d.input k - d.u k) ≤ d.b * d.scale (k+1) →
  Nonempty (Step d.w d.T d.r d.m d.η d.ρ (d.scale (k+1))
    (d.input k) (d.X (k+1)) (d.F k (d.input k)))

/-- This conclusion is the numerical field of Recovery.Run.Event. -/
theorem Local.numerical {d : Run n} (h : Local d) : ∀ k,
    op (d.input k - d.M) ≤ d.scale (k+1) / 100 →
    op (d.X k - d.M) ≤ 6 * d.scale (k+1) →
    op (d.input k - d.u k) ≤ d.b * d.scale (k+1) →
    d.accurateResponse k ∧ d.has (rows n) (d.X (k+1)) ∧ d.has (cols n) (d.X (k+1)) := by
  intro k h₁ h₂ h₃
  obtain ⟨s⟩ := h k h₁ h₂ h₃
  exact ⟨s.accuracy, s.rows_supported, s.columns⟩

end Fast.Numerics
