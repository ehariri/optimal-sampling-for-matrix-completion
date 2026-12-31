import Fast.Transport
import Fast.Stability
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Conditional recovery with a single concrete observation mask

A matrix is a Euclidean vector indexed by pairs. Its norm is Frobenius.
`correction` and `initial` use only the zero-filled observations. The sign of
`perturbation` is chosen for the update, so it is the negative of the
centered operator in `Fast.Transport`. The time index `k` refers to the
update from estimate `k` to estimate `k+1`.

The event hypotheses below are deterministic. They isolate the restricted
isometry, the comparison estimates, the filter estimates, and the numerical
response. No independence is required after these hypotheses are supplied.
-/

open Filter Topology
open Fast.Transport

noncomputable section
namespace Fast.Recovery

abbrev Entry (n : ℕ) := Fin n × Fin n
abbrev Mat (n : ℕ) := Vec (Entry n)

variable {n : ℕ} {Ω : Finset (Entry n)} {p δ η : ℝ} {M : Mat n}

def observe (Ω : Finset (Entry n)) : Mat n →L[ℝ] Mat n :=
  weight (fun i => if i ∈ Ω then 1 else 0)

def sampler (Ω : Finset (Entry n)) (p : ℝ) : Mat n →L[ℝ] Mat n :=
  weight (fun i => if i ∈ Ω then 1 / Real.sqrt p else 0)

def perturbation (Ω : Finset (Entry n)) (p : ℝ) : Mat n →ₗ[ℝ] Mat n :=
  -(weight (fun i => (if i ∈ Ω then 1 / p else 0) - 1)).toLinearMap

/-- Given the observed matrix `B`, apply one sparse residual correction. -/
def correction (Ω : Finset (Entry n)) (p : ℝ) (B X : Mat n) : Mat n :=
  X + (1 / p) • (B - observe Ω X)

theorem correction_difference (Ω : Finset (Entry n)) (p : ℝ) (B X Y : Mat n) :
    correction Ω p B X - correction Ω p B Y = perturbation Ω p (X - Y) := by
  ext i
  by_cases hi : i ∈ Ω <;> simp [correction, observe, perturbation, hi] <;> ring

theorem correction_identity (Ω : Finset (Entry n)) (p : ℝ) (M X : Mat n) :
    correction Ω p (observe Ω M) X = M + perturbation Ω p (X - M) := by
  have h := correction_difference Ω p (observe Ω M) X M
  have he : correction Ω p (observe Ω M) M = M := by simp [correction]
  rw [he, sub_eq_iff_eq_add'] at h
  exact h

theorem perturbation_bound (hp : 0 < p) (hp' : p ≤ 1) (hn : 1 / p ≤ n)
    (X : Mat n) : ‖perturbation Ω p X‖ ≤ (n : ℝ) * ‖X‖ := by
  have hone : 1 ≤ 1 / p := by rw [le_div_iff₀ hp]; simpa using hp'
  have hi (i : Entry n) : ‖(perturbation Ω p X) i‖ ≤ (n : ℝ) * ‖X i‖ := by
    change ‖-(((if i ∈ Ω then 1 / p else 0) - 1) * X i)‖ ≤ _
    rw [norm_neg, norm_mul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    split_ifs <;> exact abs_le.mpr (by constructor <;> linarith only [hn, hone])
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hi i) 2

theorem projected_bound {T U : Submodule ℝ (Mat n)} {X : Mat n}
    (hp : 0 < p) (hr : RIP (sampler Ω p) T δ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1/2) (hx : Nearby (sampler Ω p) T (2*η) X)
    (hu : ∀ z ∈ U, Nearby (sampler Ω p) T (2*η) z) :
    ‖U.starProjection (perturbation Ω p X)‖ ≤ (δ + 30*η) * ‖X‖ := by
  rw [perturbation, LinearMap.neg_apply, map_neg, norm_neg]
  exact mask_projected Ω hp hr hδ hδ' hη hη' hx hu

section Initialization

variable [NeZero n]

/-- Maximum magnitude among the entries of the zero-filled data. -/
def peak (B : Mat n) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => |B i|)

private theorem peak_attained (B : Mat n) : ∃ i, peak B = |B i| := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => |B i|)
  exact ⟨i, hi⟩

private theorem peak_bound (B : Mat n) : peak B ≤ ‖B‖ := by
  obtain ⟨i, hi⟩ := peak_attained B
  rw [hi, ← Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.single_le_sum (f := fun i => ‖B i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem peak_pos {B : Mat n} (h : B ≠ 0) : 0 < peak B := by
  by_contra! hle
  apply h
  ext i
  have hi : |B i| ≤ peak B := Finset.le_sup' (fun j => |B j|) (Finset.mem_univ i)
  exact abs_nonpos_iff.mp (hi.trans hle)

private theorem doubling_exists (z : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ k : ℕ, z ≤ e * 2^k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (z / e) (by norm_num : (1:ℝ) < 2)
  exact ⟨k, by rw [mul_comm]; exact ((div_lt_iff₀ he).mp hk).le⟩

/-- First doubled peak at least twice the scaled observation norm.
The zero branch makes the definition total and is ruled out below. -/
def initial (p : ℝ) (B : Mat n) : ℝ :=
  if he : 0 < peak B then
    peak B * 2 ^ Nat.find (doubling_exists (2 * (‖B‖ / Real.sqrt p)) he)
  else 0

omit [NeZero n] in
private theorem sampler_eq (Ω : Finset (Entry n)) (p : ℝ) (M : Mat n) :
    sampler Ω p M = (1 / Real.sqrt p) • observe Ω M := by
  ext i
  by_cases hi : i ∈ Ω <;> simp [sampler, observe, hi]

theorem initial_bounds {T : Submodule ℝ (Mat n)}
    (hp : 0 < p) (hp' : p ≤ 1) (hr : RIP (sampler Ω p) T δ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4) (ht : M ∈ T) (hm : M ≠ 0) :
    0 < peak (observe Ω M) ∧ ‖M‖ ≤ initial p (observe Ω M) ∧
      initial p (observe Ω M) ≤ 5 * ‖M‖ := by
  have hlo : ‖M‖ ≤ 2 * ‖sampler Ω p M‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [(abs_le.mp (hr M ht)).1, mul_le_mul_of_nonneg_right hδ' (sq_nonneg ‖M‖),
      sq_nonneg ‖M‖]
  have hhi : 4 * ‖sampler Ω p M‖ ≤ 5 * ‖M‖ := by
    linarith only [hr.sample_norm hδ ht, mul_le_mul_of_nonneg_right hδ' (norm_nonneg M),
      norm_nonneg M]
  have hn : ‖sampler Ω p M‖ = ‖observe Ω M‖ / Real.sqrt p := by
    rw [sampler_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  have hobs : observe Ω M ≠ 0 := by
    intro h
    rw [hn, h, norm_zero, zero_div, mul_zero] at hlo
    exact (norm_pos_iff.mpr hm).not_ge hlo
  have he := peak_pos hobs
  refine ⟨he, ?_⟩
  rw [initial, dif_pos he]
  rw [hn] at hlo hhi
  have hp₁ : Real.sqrt p ≤ 1 := by simpa using Real.sqrt_le_sqrt hp'
  have hbound : peak (observe Ω M) ≤ ‖observe Ω M‖ / Real.sqrt p :=
    (peak_bound _).trans (le_div_iff₀ (Real.sqrt_pos.mpr hp) |>.mpr
      (mul_le_of_le_one_right (norm_nonneg _) hp₁))
  let h := doubling_exists (2 * (‖observe Ω M‖ / Real.sqrt p)) he
  refine ⟨hlo.trans (Nat.find_spec h), ?_⟩
  change peak (observe Ω M) * 2 ^ Nat.find h ≤ _
  cases hk : Nat.find h with
  | zero =>
    rw [pow_zero, mul_one]
    linarith only [hbound, hhi, norm_nonneg M]
  | succ k =>
    have hlt : k < Nat.find h := by omega
    have hbefore := lt_of_not_ge (Nat.find_min h hlt)
    rw [pow_succ, ← mul_assoc]
    linarith only [hbefore, hhi]

end Initialization

section Geometry
open scoped RealInnerProductSpace
open Module

abbrev Row (n : ℕ) := Vec (Fin n)
def row (X : Mat n) (i : Fin n) : Row n := fiber (Equiv.refl (Entry n)) X i
def rowSpace (X : Mat n) : Submodule ℝ (Row n) := Submodule.span ℝ (Set.range (row X))
def rank (X : Mat n) : ℕ := finrank ℝ (rowSpace X)

/-- Matrix action and its induced spectral norm. -/
def action (X : Mat n) : Row n →L[ℝ] Row n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 (fun i => ⟪row X i, z⟫)
    map_add' := by intro x y; ext i; simp [inner_add_right]
    map_smul' := by intro c x; ext i; simp [real_inner_smul_right] }

def op (X : Mat n) : ℝ := ‖action X‖

theorem op_le (X : Mat n) : op X ≤ ‖X‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, sum_fibers (Equiv.refl (Entry n)) X, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) (row X i) y) 2

theorem op_add (X Y : Mat n) : op (X + Y) ≤ op X + op Y := by
  have h : action (X + Y) = action X + action Y := by
    apply ContinuousLinearMap.ext
    intro z
    ext i
    change ⟪row X i + row Y i, z⟫ = ⟪row X i, z⟫ + ⟪row Y i, z⟫
    exact inner_add_left _ _ _
  unfold op
  rw [h]
  exact norm_add_le _ _

theorem op_triangle (X Y Z : Mat n) : op (X-Z) ≤ ‖X-Y‖ + op (Y-Z) := by
  calc
    _ = op ((X-Y) + (Y-Z)) := by rw [sub_add_sub_cancel]
    _ ≤ _ := (op_add _ _).trans (add_le_add_right (op_le _) _)

/-- Frobenius-to-spectral comparison via Parseval on the row span. -/
theorem frobenius_le (X : Mat n) : ‖X‖ ≤ Real.sqrt (rank X) * op X := by
  let V := rowSpace X
  let B := stdOrthonormalBasis ℝ V
  let r : Fin n → V := fun i => ⟨row X i, Submodule.subset_span ⟨i,rfl⟩⟩
  have h : ‖X‖^2 = ∑ j, ‖action X (B j)‖^2 := by
    rw [sum_fibers (Equiv.refl (Entry n)) X]
    simp_rw [EuclideanSpace.norm_sq_eq (action X _)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (B.sum_sq_norm_inner_left (r i)).symm
  have hi (j : Fin (finrank ℝ V)) : ‖action X (B j)‖^2 ≤ (op X)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hb : ‖(B j : Row n)‖ = 1 := B.norm_eq_one j
    exact ((action X).le_opNorm _).trans (by rw [hb, mul_one]; exact le_rfl)
  unfold op
  apply le_of_sq_le_sq _ (by positivity)
  rw [h, mul_pow, Real.sq_sqrt (by positivity)]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_rfl

theorem rank_sub (X Y : Mat n) : rank (X - Y) ≤ rank X + rank Y := by
  have h : rowSpace (X - Y) ≤ rowSpace X ⊔ rowSpace Y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hx : row X i ∈ rowSpace X := Submodule.subset_span ⟨i,rfl⟩
    have hy : row Y i ∈ rowSpace Y := Submodule.subset_span ⟨i,rfl⟩
    exact (rowSpace X ⊔ rowSpace Y).sub_mem (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy)
  exact (Submodule.finrank_mono h).trans
    ((Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq _ _))

end Geometry


/-! ## Frame hypotheses and their consequences

`b` fixes the direction of a fiber. The identity uses rows and the swap
uses columns. `m` is the square root of the allowed true leverage. -/

abbrev rows (n : ℕ) := Equiv.refl (Entry n)
abbrev cols (n : ℕ) := Equiv.prodComm (Fin n) (Fin n)

def spanAt (b : Entry n ≃ Entry n) (X : Mat n) :=
  Submodule.span ℝ (Set.range (fiber b X))

/-- The leverage bound written without choosing a basis of the actual
singular space. Test each coordinate on all vectors in its unit sphere. -/
def Leverage (b : Entry n ≃ Entry n) (m : ℝ) (X : Mat n) : Prop :=
  ∀ z ∈ spanAt b X, ‖z‖ = 1 → ∀ i, |z i|^2 ≤ 4 * m^2

structure Frame (b : Entry n ≃ Entry n) (w : Entry n → ℝ)
    (T : Submodule ℝ (Mat n)) (r : ℕ) (η m : ℝ) where
  q : ℕ
  width : q ≤ r
  L : Row q →L[ℝ] Row n
  L₀ : Row q →L[ℝ] Row n
  iso : ∀ z, ‖L z‖ = ‖z‖
  tangent : ∀ c, synth b L₀ c ∈ T
  ordinary : ‖L - L₀‖ ≤ η
  weighted : ∀ i, ‖(weight (fun j => w (b (i,j)))).comp (L - L₀)‖ ≤ η
  incoherent : ∀ z i, |L₀ z i| ≤ m * ‖L₀ z‖
  coordinate : ∀ z i, |(L - L₀) z i| ≤ η * m * ‖z‖

def Supported (b : Entry n ≃ Entry n) (w : Entry n → ℝ)
    (T : Submodule ℝ (Mat n)) (r : ℕ) (η m : ℝ) (X : Mat n) : Prop :=
  ∃ (Q : Frame b w T r η m) (c : Fin n → Row Q.q), X = synth b Q.L c

section Supports
variable {b : Entry n ≃ Entry n} {w : Entry n → ℝ} {T : Submodule ℝ (Mat n)}
    {r : ℕ} {m : ℝ} {X Y : Mat n}

theorem frame_span (Q : Frame b w T r η m) (c : Fin n → Row Q.q) :
    spanAt b (synth b Q.L c) ≤ LinearMap.range Q.L.toLinearMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rw [synth_fiber]
  exact LinearMap.mem_range_self Q.L.toLinearMap _

theorem Supported.rank_le (hx : Supported (rows n) w T r η m X) : rank X ≤ r := by
  obtain ⟨Q, c, rfl⟩ := hx
  refine (Submodule.finrank_mono (frame_span Q c)).trans (Q.L.toLinearMap.finrank_range_le.trans ?_)
  simpa [Row, Vec] using Q.width

theorem Supported.leverage (hx : Supported b w T r η m X) (hm : 0 ≤ m) (hη : η ≤ 1/2) :
    Leverage b m X := by
  obtain ⟨Q, c, rfl⟩ := hx
  intro z hz hunit i
  obtain ⟨y, rfl⟩ := frame_span Q c hz
  change ‖Q.L y‖ = 1 at hunit
  have hy : ‖y‖ = 1 := (Q.iso y).symm.trans hunit
  have hdiff := ((Q.L - Q.L₀).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right Q.ordinary (norm_nonneg _))
  rw [hy, mul_one, ContinuousLinearMap.sub_apply, norm_sub_rev] at hdiff
  have ht : ‖Q.L₀ y‖ ≤ 1 + η := by
    linarith only [norm_sub_norm_le (Q.L₀ y) (Q.L y), hdiff, hunit]
  have hc := Q.coordinate y i
  rw [hy, mul_one, ContinuousLinearMap.sub_apply, PiLp.sub_apply] at hc
  have hb : |Q.L y i| ≤ 2 * m := by
    linarith only [abs_sub_abs_le_abs_sub (Q.L y i) (Q.L₀ y i), hc, Q.incoherent y i,
      mul_le_mul_of_nonneg_left ht hm, mul_le_mul_of_nonneg_right hη hm]
  change |Q.L y i| ^ 2 ≤ _
  linarith only [pow_le_pow_left₀ (abs_nonneg _) hb 2]

/-- Mix the right frame of the computed point with the left frame of the
comparison point. The widths and the output ranks may differ. -/
theorem mixed (hx : Supported (rows n) w T r η m X) (hy : Supported (cols n) w T r η m Y)
    (hη : 0 ≤ η) : Nearby (weight w) T (2*η) (X-Y) := by
  obtain ⟨P, c, rfl⟩ := hx
  obtain ⟨Q, d, rfl⟩ := hy
  exact frame_difference c d hη P.iso Q.iso P.tangent Q.tangent P.ordinary Q.ordinary
    P.weighted Q.weighted

end Supports


/-- Explicit smallness checks for the powers used in the paper.
The dimension may be taken larger than the fixed Taylor constant. -/
theorem paper_budget {N C : ℝ} (hN : 4 ≤ N) (hC : 0 ≤ C) (hc : C ≤ N)
    (hd : 0 ≤ δ) (he : 0 ≤ η) (hs : C * (δ + 30 * η) ≤ 1/8) :
    1 / N^20 ≤ 1/2 ∧ 1 / N^18 ≤ 1/200 ∧
    1 / N^70 ≤ (1 / N^20)^2 ∧ 1 / N^50 ≤ (1 / N^20)^2 ∧
    Stability.Budget N C (δ + 30*η) (1 / N^20) (1 / N^18) := by
  have hn : 1 ≤ N := by linarith only [hN]
  have hp : 0 < N := by linarith only [hN]
  have h20 : 2 ≤ N^20 := by linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hN 20]
  have h18 : 200 ≤ N^18 := by linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hN 18]
  have hρ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h20
  have hε (k : ℕ) (hk : 40 ≤ k) : 1 / N^k ≤ (1 / N^20)^2 := by
    rw [div_pow, one_pow, ← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn hk)
  refine ⟨hρ, one_div_le_one_div_of_le (by norm_num) h18, hε 70 (by decide),
    hε 50 (by decide), hp.le, hC, by positivity, by positivity, by linarith only [hρ], ?_, ?_⟩
  · field_simp
    nlinarith only [hN]
  · have hl : (2 * N + 1)^2 ≤ 9 * N^2 := by
      linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2*N + 1)
        (show 2*N + 1 ≤ 3*N by linarith only [hn]) 2]
    have htmp : C + C * (2*N+1)^2 + 1 ≤ N^20/2 := by
      have hg : 22 * N^3 ≤ N^20 := by
        have h17 : 22 ≤ N^17 := by
          linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hN 17]
        exact (mul_le_mul_of_nonneg_right h17 (by positivity : 0 ≤ N^3)).trans_eq
          (by ring)
      have hh : N ≤ N^3 := by simpa using pow_le_pow_right₀ hn (by decide : 1 ≤ 3)
      linarith only [hc, hn, hg, hh, mul_le_mul hc hl (sq_nonneg _) hp.le]
    have he' : (C + C * (2*N+1)^2 + 1) * (1 / N^20) ≤ 1/2 := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      linarith only [htmp]
    linarith only [hs, he']

/-! ## Deterministic hypotheses for one run -/

structure Run (n : ℕ) where
  Ω : Finset (Entry n)
  p : ℝ
  M : Mat n
  r : ℕ
  m : ℝ
  δ : ℝ
  η : ℝ
  ρ : ℝ
  b : ℝ
  C : ℝ
  T : Submodule ℝ (Mat n)
  U : ℕ → Submodule ℝ (Mat n)
  X : ℕ → Mat n
  A : ℕ → Mat n
  u : ℕ → Mat n
  F : ℕ → Mat n → Mat n
  L : ℕ → Mat n →ₗ[ℝ] Mat n

namespace Run

variable (d : Run n)

def data := observe d.Ω d.M
def input (k : ℕ) := correction d.Ω d.p d.data (d.X k)
def residual (k : ℕ) := correction d.Ω d.p d.data (d.A k) - d.u k
def proj (k : ℕ) := (d.U k).starProjection.toLinearMap
def w (i : Entry n) := if i ∈ d.Ω then 1 / Real.sqrt d.p else 0
def has (b : Entry n ≃ Entry n) := Supported b d.w d.T d.r d.η d.m
def near := Nearby (sampler d.Ω d.p) d.T (2 * d.η)

theorem input_identity (k : ℕ) :
    d.input k = d.u k + (perturbation d.Ω d.p (d.X k - d.A k) + d.residual k) := by
  rw [← correction_difference d.Ω d.p d.data, residual, sub_add_sub_cancel, add_sub_cancel]
  rfl

theorem proj_norm (k : ℕ) (z : Mat n) : ‖d.proj k z‖ ≤ ‖z‖ :=
  (d.U k).norm_starProjection_apply_le _

variable [NeZero n]

def scale (k : ℕ) := initial d.p d.data * (1 / 2 : ℝ)^k

theorem half (k : ℕ) : d.scale k = 2 * d.scale (k+1) := by
  unfold scale
  rw [pow_succ]
  ring

def close (k : ℕ) : Prop := ‖d.X k - d.A k‖ ≤ d.ρ * d.scale k

def accurateResponse (k : ℕ) : Prop :=
  ‖d.X (k+1) - d.F k (d.input k)‖ ≤ d.ρ^2 * d.scale (k+1)

/-- The inputs left to the probabilistic, analytic and numerical arguments.
In the paper one may take `ρ = n⁻²⁰`, `b = n⁻¹⁸`. The numerical guarantee
is needed only at inputs satisfying its three local hypotheses. -/
structure Event : Prop where
  p_pos : 0 < d.p
  p_le : d.p ≤ 1
  p_inv : 1 / d.p ≤ n
  r_pos : 1 ≤ d.r
  rank_target : rank d.M ≤ d.r
  nonzero : d.M ≠ 0
  m_nonneg : 0 ≤ d.m
  δ_lo : 0 ≤ d.δ
  δ_hi : d.δ ≤ 1/4
  η_lo : 0 ≤ d.η
  η_hi : d.η ≤ 1/2
  ρ_hi : d.ρ ≤ 1/2
  b_hi : d.b ≤ 1/200
  budget : Stability.Budget n d.C (d.δ + 30*d.η) d.ρ d.b
  rip : RIP (sampler d.Ω d.p) d.T d.δ
  tangent : d.M ∈ d.T
  initX : d.X 0 = 0
  initA : d.A 0 = 0
  reference : ∀ k, d.A (k+1) = d.F k (d.u k)
  shrink : ∀ k, op (d.u k - d.M) ≤ d.scale (k+1) / 200
  tail : ∀ k, ‖d.residual k‖ ≤ d.ρ^2 * d.scale (k+1)
  left_support : ∀ k, d.has (cols n) (d.A (k+1))
  test_space : ∀ k z, z ∈ d.U k →
    ∃ X Y, z = X - Y ∧ d.has (rows n) X ∧ d.has (cols n) Y
  cutoff : ∀ k, op (d.F k (d.u k) - d.u k) ≤ 2 * d.scale (k+1)
  annihilate : ∀ k z, d.L k (z - d.proj k z) = 0
  derivative : ∀ k z, ‖d.L k (d.proj k z)‖ ≤ d.C * ‖z‖
  taylor : ∀ k z, ‖z‖ ≤ d.b * d.scale (k+1) →
    ‖d.F k (d.u k + z) - d.F k (d.u k) - d.L k z‖ ≤ d.C * ‖z‖^2 / d.scale (k+1)
  numerical : ∀ k,
    op (d.input k - d.M) ≤ d.scale (k+1) / 100 →
    op (d.X k - d.M) ≤ 6 * d.scale (k+1) →
    op (d.input k - d.u k) ≤ d.b * d.scale (k+1) →
    d.accurateResponse k ∧ d.has (rows n) (d.X (k+1)) ∧ d.has (cols n) (d.X (k+1))

variable {d : Run n}

namespace Event

theorem scale_initial (h : d.Event) :
    ‖d.M‖ ≤ d.scale 0 ∧ d.scale 0 ≤ 5 * ‖d.M‖ := by
  simpa only [scale, data, pow_zero, mul_one] using
    (initial_bounds h.p_pos h.p_le h.rip h.δ_lo h.δ_hi h.tangent h.nonzero).2

theorem scale_pos (h : d.Event) (k : ℕ) : 0 < d.scale k := by
  have h₀ := (norm_pos_iff.mpr h.nonzero).trans_le h.scale_initial.1
  rw [Stability.scale_formula d.half k]
  positivity

omit [NeZero n] in
theorem spectral_triangle (X Y Z : Mat n) :
    op (X-Z) ≤ op (X-Y) + op (Y-Z) := by
  simpa only [sub_add_sub_cancel] using op_add (X-Y) (Y-Z)

theorem comparison_error (h : d.Event) (k : ℕ) :
    op (d.A k - d.M) ≤ 5 / 2 * d.scale k := by
  cases k with
  | zero =>
    rw [h.initA]
    have he := op_le (0 - d.M)
    rw [zero_sub, norm_neg] at he
    rw [zero_sub]
    linarith only [he, h.scale_initial.1, h.scale_pos 0]
  | succ k =>
    rw [h.reference k]
    linarith only [spectral_triangle (d.F k (d.u k)) (d.u k) d.M, h.cutoff k,
      h.shrink k, h.scale_pos (k+1)]

theorem estimate_op (h : d.Event) {k : ℕ} (hc : d.close k) :
    op (d.X k - d.M) ≤ 3 * d.scale k := by
  unfold close at hc
  linarith only [op_triangle (d.X k) (d.A k) d.M, h.comparison_error k, hc,
    mul_le_mul_of_nonneg_right h.ρ_hi (h.scale_pos k).le]

/-- The crude norm bound suffices to trigger the numerical estimates.
Only the linearized update needs the sharper projected inequality. -/
theorem response (h : d.Event) {k : ℕ} (hc : d.close k) :
    d.accurateResponse k ∧ d.has (rows n) (d.X (k+1)) ∧ d.has (cols n) (d.X (k+1)) := by
  have ha := h.scale_pos (k+1)
  have hr := h.budget.ρ_nonneg
  have hres := (h.tail k).trans
    (mul_le_mul_of_nonneg_right (show d.ρ^2 ≤ d.ρ by
      rw [sq]; exact mul_le_of_le_one_right hr h.budget.ρ_le_one) ha.le)
  have hb : ‖d.input k - d.u k‖ ≤ d.b * d.scale (k+1) := by
    rw [d.input_identity, add_sub_cancel_left]
    have hd := (perturbation_bound (Ω := d.Ω) h.p_pos h.p_le h.p_inv (d.X k - d.A k)).trans
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n))
    rw [d.half k] at hd
    have hs := (norm_add_le _ _).trans (add_le_add hd hres)
    linarith only [hs, mul_le_mul_of_nonneg_right h.budget.radius ha.le]
  apply h.numerical k
  · linarith only [op_triangle (d.input k) (d.u k) d.M, h.shrink k, hb,
      mul_le_mul_of_nonneg_right h.b_hi ha.le]
  · linarith only [h.estimate_op hc, d.half k]
  · exact (op_le _).trans hb

theorem initial_close (h : d.Event) : d.close 0 := by
  rw [close, h.initX, h.initA, sub_zero, norm_zero]
  exact mul_nonneg h.budget.ρ_nonneg (h.scale_pos 0).le

theorem test_near (h : d.Event) (k : ℕ) (z : Mat n) (hz : z ∈ d.U k) : d.near z := by
  obtain ⟨X, Y, rfl, hx, hy⟩ := h.test_space k z hz
  exact mixed hx hy h.η_lo

theorem projected (h : d.Event) {k : ℕ} (hx : d.near (d.X k - d.A k)) :
    ‖d.proj k (perturbation d.Ω d.p (d.X k - d.A k))‖ ≤
      (d.δ + 30*d.η) * ‖d.X k - d.A k‖ :=
  projected_bound h.p_pos h.rip h.δ_lo (by linarith only [h.δ_hi])
    h.η_lo h.η_hi hx (h.test_near k)

private theorem implementation (h : d.Event) (k : ℕ) (hc : d.close k) :
    ‖d.X (k+1) - d.F k (d.u k + (perturbation d.Ω d.p (d.X k - d.A k) + d.residual k))‖ ≤
      d.ρ^2 * d.scale (k+1) := by
  rw [← d.input_identity]
  exact (h.response hc).1

/-- Stability once the successive discrepancies have been represented.
This can also be used with other constructions of the nearby vectors. -/
theorem stable_of_nearby (h : d.Event)
    (hne : ∀ k, d.close k → d.near (d.X k - d.A k)) : ∀ k, d.close k :=
  Stability.dyadic_stability h.budget (h.scale_pos 0) d.half h.initial_close
    (perturbation_bound h.p_pos h.p_le h.p_inv) d.proj_norm
    (fun k hc => h.projected (hne k hc)) h.annihilate h.derivative h.taylor h.reference
    h.tail h.implementation

/-- The support estimate for step k+1 is available only after step k has
passed its accuracy test. Carry both assertions through a prefix before
using the discrepancy in a transport estimate. -/
theorem nearby (h : d.Event) (k : ℕ) : d.near (d.X k - d.A k) := by
  suffices ht : d.close k ∧ d.near (d.X k - d.A k) from ht.2
  induction k with
  | zero =>
    refine ⟨h.initial_close, ?_⟩
    rw [h.initX, h.initA, sub_zero]
    exact ⟨0, d.T.zero_mem, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨hc, hn⟩ := ih
    refine ⟨?_, mixed (h.response hc).2.1 (h.left_support k) h.η_lo⟩
    have he : ‖d.X k - d.A k‖ ≤ d.ρ * (2 * d.scale (k+1)) := by
      rw [← d.half k]
      exact hc
    rw [close, h.reference k]
    exact Stability.one_step h.budget (h.scale_pos (k+1))
      (perturbation_bound h.p_pos h.p_le h.p_inv) (d.proj_norm k)
      he (h.tail k) (h.projected hn) (h.annihilate k) (h.derivative k) (h.taylor k)
      (h.implementation k hc)

theorem stable (h : d.Event) (k : ℕ) : d.close k :=
  h.stable_of_nearby (fun j _ => h.nearby j) k

theorem supported (h : d.Event) {k : ℕ} (hk : 0 < k) :
    d.has (rows n) (d.X k) ∧ d.has (cols n) (d.X k) := by
  cases k with
  | zero => omega
  | succ k => exact (h.response (h.stable k)).2

theorem spectral (h : d.Event) (k : ℕ) :
    op (d.X k - d.M) ≤ 15 * (1 / 2 : ℝ)^k * ‖d.M‖ := by
  have he := h.estimate_op (h.stable k)
  rw [Stability.scale_formula d.half k] at he
  linarith only [he, mul_le_mul_of_nonneg_right h.scale_initial.2
    (by positivity : 0 ≤ (1 / 2 : ℝ)^k)]

theorem frobenius (h : d.Event) {k : ℕ} (hk : 0 < k) :
    ‖d.X k - d.M‖ ≤ 15 * Real.sqrt (2*d.r) * (1 / 2 : ℝ)^k * ‖d.M‖ := by
  have hr := (rank_sub (d.X k) d.M).trans (Nat.add_le_add (h.supported hk).1.rank_le h.rank_target)
  have hs : Real.sqrt (rank (d.X k - d.M)) ≤ Real.sqrt (2 * d.r) := by
    apply Real.sqrt_le_sqrt
    rw [two_mul]
    exact_mod_cast hr
  refine (frobenius_le _).trans ((mul_le_mul hs (h.spectral k) (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

theorem exact_limit (h : d.Event) : Tendsto d.X atTop (𝓝 d.M) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine squeeze_zero' (g := fun k => 15 * Real.sqrt (2*d.r) * (1 / 2 : ℝ)^k * ‖d.M‖)
    (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ?_
  · exact (eventually_gt_atTop (0 : ℕ)).mono fun _ hk => h.frobenius hk
  · simpa only [mul_zero, zero_mul] using
      (hpow.const_mul (15 * Real.sqrt (2*d.r))).mul_const ‖d.M‖

end Event
end Run

/-- Accuracy is relative to the Frobenius norm. -/
def iterations (r : ℕ) (ε : ℝ) : ℕ :=
  ⌈Real.log (24 * Real.sqrt r / ε) / Real.log 2⌉₊

theorem iterations_spec {r : ℕ} {ε : ℝ} (hr : 1 ≤ r) (he : 0 < ε) (he' : ε < 1) :
    0 < iterations r ε ∧
      15 * Real.sqrt (2 * r) * (1 / 2 : ℝ) ^ iterations r ε ≤ ε := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr₁ : 1 ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt hr'
  have h₁ : 1 < 24 * Real.sqrt r / ε := by rw [lt_div_iff₀ he]; linarith
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : Real.log (24 * Real.sqrt r / ε) / Real.log 2 ≤ (iterations r ε : ℝ) :=
    Nat.le_ceil _
  constructor
  · have ht := (div_pos (Real.log_pos h₁) hp).trans_le hb
    exact_mod_cast ht
  · rw [div_le_iff₀ hp, ← Real.log_pow] at hb
    have hq := (Real.log_le_log_iff (by linarith only [h₁] : 0 < 24 * Real.sqrt r / ε)
      (by positivity : (0:ℝ) < 2 ^ iterations r ε)).mp hb
    rw [div_le_iff₀ he, mul_comm _ ε] at hq
    have hc : 15 * Real.sqrt (2 * r) ≤ 24 * Real.sqrt r := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith only [hr']
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact hc.trans hq

variable [NeZero n]

/-- Conditional recovery on the given mask. The hypotheses concern only
the true tangent, the comparison process, the filter, and the accuracy
and supports of numerical responses at admissible inputs. In particular
the true trajectory error, convergence, and the projected contraction
are conclusions. -/
theorem conditional_recovery {d : Run n} (h : d.Event) :
    (∀ k, ‖d.X k - d.A k‖ ≤ d.ρ * d.scale k) ∧
    (∀ k : ℕ, 0 < k →
      rank (d.X k) ≤ d.r ∧
      Leverage (rows n) d.m (d.X k) ∧ Leverage (cols n) d.m (d.X k) ∧
      op (d.X k - d.M) ≤ 15 * (1/2 : ℝ)^k * ‖d.M‖ ∧
      ‖d.X k - d.M‖ ≤ 15 * Real.sqrt (2*d.r) * (1/2 : ℝ)^k * ‖d.M‖) ∧
    Tendsto d.X atTop (𝓝 d.M) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ‖d.X (iterations d.r ε) - d.M‖ ≤ ε * ‖d.M‖ := by
  refine ⟨h.stable, ?_, h.exact_limit, ?_⟩
  · intro k hk
    obtain ⟨hr, hc⟩ := h.supported hk
    exact ⟨hr.rank_le, hr.leverage h.m_nonneg h.η_hi, hc.leverage h.m_nonneg h.η_hi,
      h.spectral k, h.frobenius hk⟩
  · intro ε he he'
    obtain ⟨hk, ht⟩ := iterations_spec h.r_pos he he'
    exact (h.frobenius hk).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

omit [NeZero n] in
/-- At full observation the constant output is already exact. -/
theorem saturation (M : Mat n) :
    observe Finset.univ M = M ∧
      Tendsto (fun _ : ℕ => observe Finset.univ M) atTop (𝓝 M) := by
  have he : observe Finset.univ M = M := by ext i; simp [observe]
  exact ⟨he, by rw [he]; exact tendsto_const_nhds⟩

end Fast.Recovery
