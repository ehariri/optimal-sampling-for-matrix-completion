import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transferring singular frames without a gap at the cutoff

All maps carry operator norms. E is the dilation space. W maps the true
coordinate space R into E. L maps the selected spectral coordinates I
into E. These coordinate spaces may have different dimensions.

The test P may extract a row, restrict to sampled coordinates, or be the
identity. Each test uses the very same coefficient map D. Bounds on the
weighted powers of the reference perturbation are hypotheses.
-/

open ContinuousLinearMap Filter Topology
namespace Fast.Frames

variable {E F I R J : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup I] [NormedSpace ℝ I]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {P : E →L[ℝ] F} {B B₀ N : E →L[ℝ] E} {W : R →L[ℝ] E}
  {D : I →L[ℝ] R} {L : I →L[ℝ] E} {T S : I →L[ℝ] I} {η Δ : ℝ}

/-- The weighted series truncated after the term of order m. -/
noncomputable def mass (P : E →L[ℝ] F) (B : E →L[ℝ] E) (W : R →L[ℝ] E)
    (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (4:ℝ) ^ (j+1) * ‖P.comp ((B ^ (j+1)).comp W)‖

/-- A right factor is retained in the estimate even at exponent zero.
This also handles zero-dimensional spaces. -/
theorem power_action (hB : ‖B‖ ≤ 1 / 100) (X : I →L[ℝ] E) (m : ℕ) :
    ‖(B ^ m).comp X‖ ≤ (1 / 100 : ℝ) ^ m * ‖X‖ := by
  induction m with
  | zero => rw [pow_zero, one_def, id_comp, pow_zero, one_mul]
  | succ m ih =>
    rw [pow_succ', mul_def, comp_assoc, pow_succ', mul_assoc]
    exact (opNorm_comp_le _ _).trans (mul_le_mul hB ih (norm_nonneg _) (by norm_num))

/-- The noncommuting difference of powers costs one term per possible
location of the changed factor. -/
theorem power_difference (hB : ‖B‖ ≤ 1 / 100) (h₀ : ‖B₀‖ ≤ 1 / 100)
    (hΔ : ‖B - B₀‖ ≤ Δ) (hW : ‖W‖ ≤ 1) (j : ℕ) :
    ‖(B ^ (j+1)).comp W - (B₀ ^ (j+1)).comp W‖ ≤
      ((j:ℝ)+1) * (1 / 100 : ℝ) ^ j * Δ := by
  have step (m : ℕ) :
      ‖(B ^ (m+1)).comp W - (B₀ ^ (m+1)).comp W‖ ≤
        1 / 100 * ‖(B ^ m).comp W - (B₀ ^ m).comp W‖ +
        Δ * (1 / 100 : ℝ) ^ m := by
    let X := (B ^ m).comp W
    let Y := (B₀ ^ m).comp W
    have heq : (B ^ (m+1)).comp W - (B₀ ^ (m+1)).comp W =
        B.comp (X - Y) + (B - B₀).comp Y := by
      rw [pow_succ', pow_succ', mul_def, mul_def, comp_assoc, comp_assoc,
        comp_sub, sub_comp, sub_add_sub_cancel]
    have hy : ‖Y‖ ≤ (1 / 100 : ℝ) ^ m :=
      (power_action h₀ W m).trans (mul_le_of_le_one_right (by positivity) hW)
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add
      ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))
      ((opNorm_comp_le _ _).trans (mul_le_mul hΔ hy (norm_nonneg _) ((norm_nonneg _).trans hΔ))))
  induction j with
  | zero => simpa only [pow_zero, one_def, id_comp, sub_self, norm_zero,
      mul_zero, zero_add, mul_one, Nat.cast_zero, one_mul] using step 0
  | succ j ih =>
    apply (step (j+1)).trans
    rw [Nat.cast_succ, pow_succ (1/100:ℝ) j]
    linarith only [ih]

private theorem weight_sum (m : ℕ) :
    ∑ j ∈ Finset.range m, (4:ℝ) ^ (j+1) * ((j:ℝ)+1) * (1/100:ℝ) ^ j ≤ 5 := by
  have h : ∑ j ∈ Finset.range m, (4:ℝ) ^ (j+1) * ((j:ℝ)+1) * (1/100:ℝ) ^ j
      ≤ 5 - 5 * ((m:ℝ)+1) * 4 ^ m * (1/100:ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, pow_succ 4 m, pow_succ (1/100:ℝ)]
      linarith only [ih, show 0 ≤ (m:ℝ) * 4 ^ m * (1/100:ℝ) ^ m by positivity,
        show 0 ≤ (4:ℝ) ^ m * (1/100:ℝ) ^ m by positivity]
  exact h.trans (sub_le_self _ (by positivity))

/-- The test norm appears only in the price of changing perturbations. -/
theorem mass_change (hB : ‖B‖ ≤ 1 / 100) (h₀ : ‖B₀‖ ≤ 1 / 100)
    (hΔ : ‖B - B₀‖ ≤ Δ) (hW : ‖W‖ ≤ 1) (P : E →L[ℝ] F) (m : ℕ) :
    mass P B W m ≤ mass P B₀ W m + 5 * ‖P‖ * Δ := by
  have hd := (norm_nonneg _).trans hΔ
  let c (j : ℕ) := (4:ℝ) ^ (j+1) * ((j:ℝ)+1) * (1/100:ℝ) ^ j
  have hs : ∑ j ∈ Finset.range m, c j ≤ 5 := weight_sum m
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (norm_nonneg P)) hd))
  unfold mass
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  let X := (B ^ (j+1)).comp W
  let Y := (B₀ ^ (j+1)).comp W
  have he : ‖P.comp X‖ - ‖P.comp Y‖ ≤
      ‖P‖ * (((j:ℝ)+1) * (1/100:ℝ) ^ j * Δ) := by
    apply (norm_sub_norm_le _ _).trans
    rw [← comp_sub]
    exact (opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (power_difference hB h₀ hΔ hW j) (norm_nonneg _))
  change (4:ℝ) ^ (j+1) * ‖P.comp X‖ ≤ (4:ℝ) ^ (j+1) * ‖P.comp Y‖ + c j * ‖P‖ * Δ
  unfold c
  linarith only [mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 4 ^ (j+1) by positivity)]

/-- Expand to finite depth with the error L − WD as the last right factor. -/
theorem finite_transfer
    (heq : L = W.comp D + B.comp (L.comp T)) (hT : ‖T‖ ≤ 4)
    (P : E →L[ℝ] F) (m : ℕ) :
    ‖P.comp (L - W.comp D)‖ ≤ mass P B W m * ‖D‖ +
      (4:ℝ) ^ m * ‖P.comp ((B ^ m).comp (L - W.comp D))‖ := by
  let C := L - W.comp D
  have hC : C = B.comp ((W.comp D + C).comp T) := by
    have hfix : W.comp D + C = L := by unfold C; exact add_sub_cancel _ _
    rw [hfix]
    exact sub_eq_of_eq_add' heq
  have step (j : ℕ) :
      ‖P.comp ((B ^ j).comp C)‖ ≤
        (‖P.comp ((B ^ (j+1)).comp W)‖ * ‖D‖ + ‖P.comp ((B ^ (j+1)).comp C)‖) * 4 := by
    have hsplit : P.comp ((B ^ j).comp C) =
        ((P.comp ((B ^ (j+1)).comp W)).comp D +
          P.comp ((B ^ (j+1)).comp C)).comp T := by
      calc
        _ = P.comp ((B ^ j).comp (B.comp ((W.comp D + C).comp T))) :=
          congrArg (fun Z => P.comp ((B ^ j).comp Z)) hC
        _ = _ := by simp only [pow_succ, mul_def, comp_assoc, comp_add, add_comp]
    rw [hsplit]
    refine (opNorm_comp_le _ _).trans (mul_le_mul ?_ hT (norm_nonneg _) (by positivity))
    exact (norm_add_le _ _).trans (add_le_add (opNorm_comp_le _ _) le_rfl)
  induction m with
  | zero => simp [mass, one_def]
  | succ m ih =>
    have hmass : mass P B W (m+1) = mass P B W m +
        (4:ℝ) ^ (m+1) * ‖P.comp ((B ^ (m+1)).comp W)‖ := by
      rw [mass, Finset.sum_range_succ, mass]
    rw [hmass, pow_succ 4 m]
    have hstep := mul_le_mul_of_nonneg_left (step m)
      (show (0:ℝ) ≤ 4 ^ m by positivity)
    unfold C at hstep
    linarith only [ih, hstep]

/-- Taking the limit removes the last factor. Only partial sums of
nonnegative scalars need bounding. -/
theorem transfer (heq : L = W.comp D + B.comp (L.comp T)) (hT : ‖T‖ ≤ 4)
    (hB : ‖B‖ ≤ 1 / 100) (hmass : ∀ m, mass P B W m ≤ η) :
    ‖P.comp (L - W.comp D)‖ ≤ η * ‖D‖ := by
  let C := L - W.comp D
  have hbound (m : ℕ) :
      ‖P.comp C‖ ≤ η * ‖D‖ + (4 * (1/100:ℝ)) ^ m * (‖P‖ * ‖C‖) := by
    apply (finite_transfer heq hT P m).trans
    apply add_le_add (mul_le_mul_of_nonneg_right (hmass m) (norm_nonneg _))
    calc
      _ ≤ (4:ℝ) ^ m * (‖P‖ * ((1/100:ℝ) ^ m * ‖C‖)) :=
        mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (power_action hB C m) (norm_nonneg _))) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 4 * (1/100:ℝ) by norm_num) (by norm_num)).mul_const (‖P‖ * ‖C‖)
  have hsum := hlim.const_add (η * ‖D‖)
  rw [zero_mul, add_zero] at hsum
  exact ge_of_tendsto hsum (Eventually.of_forall hbound)

/-- The right factor C is the analysis map for W. In a dilation one
takes C = Wᵀ. Only the range condition WCN = N is needed here. -/
noncomputable def coeff (C : E →L[ℝ] R) (N : E →L[ℝ] E) (L : I →L[ℝ] E)
    (T : I →L[ℝ] I) : I →L[ℝ] R := (C.comp N).comp (L.comp T)

theorem representation {C : E →L[ℝ] R}
    (hN : W.comp (C.comp N) = N)
    (heig : (N + B).comp L = L.comp S) (hinv : S.comp T = ContinuousLinearMap.id ℝ I) :
    L = W.comp (coeff C N L T) + B.comp (L.comp T) := by
  rw [coeff, ← comp_assoc W, hN, ← add_comp, ← comp_assoc, heig, comp_assoc,
    hinv, comp_id]

private theorem contract_isometry {X : R →L[ℝ] E} (hX : ∀ x, ‖X x‖ = ‖x‖) :
    ‖X‖ ≤ 1 :=
  opNorm_le_bound X (by norm_num) fun x => by rw [hX x, one_mul]

/-- The coefficient map is bounded independently of the size of N. -/
theorem coefficient_bound (heq : L = W.comp D + B.comp (L.comp T))
    (hW : ∀ x, ‖W x‖ = ‖x‖) (hL : ‖L‖ ≤ 1) (hT : ‖T‖ ≤ 4) :
    ‖D‖ ≤ 1 + 4 * ‖B‖ := by
  have h₁ : ‖D‖ ≤ ‖W.comp D‖ := by
    apply opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [← hW (D x)]
    exact (W.comp D).le_opNorm x
  have h₂ : ‖B.comp (L.comp T)‖ ≤ ‖B‖ * 4 := by
    refine (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans hT)
  have h₃ : W.comp D = L - B.comp (L.comp T) := eq_sub_of_add_eq heq.symm
  have h₄ := h₁.trans (h₃ ▸ norm_sub_le L (B.comp (L.comp T)))
  linarith only [h₄, hL, h₂]

/-- Dimension control uses only the perturbation norm, with no comparison
of individual true and perturbed eigenvalues. -/
theorem coefficient_injective (heq : L = W.comp D + B.comp (L.comp T))
    (hL : ∀ x, ‖L x‖ = ‖x‖) (hT : ‖T‖ ≤ 4) (hB : ‖B‖ ≤ 1/100) :
    Function.Injective D := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h₁ : L x = B (L (T x)) := by
    have h := congrArg (fun Z : I →L[ℝ] E => Z x) heq
    simpa only [add_apply, comp_apply, hx, map_zero, zero_add] using h
  have h₂ : ‖x‖ ≤ (1/100:ℝ) * (4 * ‖x‖) := by
    calc
      ‖x‖ = ‖B (L (T x))‖ := by rw [← h₁, hL]
      _ ≤ 1 / 100 * ‖L (T x)‖ := B.le_of_opNorm_le hB _
      _ ≤ _ := by
        rw [hL]
        exact mul_le_mul_of_nonneg_left (T.le_of_opNorm_le hT x) (by norm_num)
  exact norm_eq_zero.mp (by linarith only [h₂, norm_nonneg x])

theorem dimension_le [FiniteDimensional ℝ R]
    (heq : L = W.comp D + B.comp (L.comp T))
    (hL : ∀ x, ‖L x‖ = ‖x‖) (hT : ‖T‖ ≤ 4) (hB : ‖B‖ ≤ 1/100) :
    Module.finrank ℝ I ≤ Module.finrank ℝ R :=
  LinearMap.finrank_le_finrank_of_injective (f := D.toLinearMap)
    (coefficient_injective heq hL hT hB)

/-- Test-wise transfer. The mass is supplied for the reference B₀,
and the selected frame L may come from a nearby perturbation B. -/
theorem robust_transfer (heq : L = W.comp D + B.comp (L.comp T))
    (hW : ∀ x, ‖W x‖ = ‖x‖) (hL : ‖L‖ ≤ 1) (hT : ‖T‖ ≤ 4)
    (hB : ‖B‖ ≤ 1 / 100) (h₀ : ‖B₀‖ ≤ 1 / 100) (hΔ : ‖B - B₀‖ ≤ Δ)
    (hmass : ∀ m, mass P B₀ W m ≤ η) :
    ‖P.comp (L - W.comp D)‖ ≤ (η + 5 * ‖P‖ * Δ) * (1 + 4 * ‖B‖) := by
  have hactual (m : ℕ) : mass P B W m ≤ η + 5 * ‖P‖ * Δ :=
    (mass_change hB h₀ hΔ (contract_isometry hW) P m).trans
      (add_le_add (hmass m) le_rfl)
  have hpos : 0 ≤ η + 5 * ‖P‖ * Δ := by simpa [mass] using hactual 0
  exact (transfer heq hT hB hactual).trans
    (mul_le_mul_of_nonneg_left (coefficient_bound heq hW hL hT) hpos)

/-- The same D works for all tests and for any isometric combination of
the selected columns. The hypothesis on A only needs contraction. -/
theorem eigenframe_transfer {C : E →L[ℝ] R}
    (hN : W.comp (C.comp N) = N)
    (heig : (N + B).comp L = L.comp S) (hinv : S.comp T = ContinuousLinearMap.id ℝ I)
    (hW : ∀ x, ‖W x‖ = ‖x‖) (hL : ∀ x, ‖L x‖ = ‖x‖) (hT : ‖T‖ ≤ 4)
    (hB : ‖B‖ ≤ 1 / 100) (h₀ : ‖B₀‖ ≤ 1 / 100) (hΔ : ‖B - B₀‖ ≤ Δ)
    (hmass : ∀ m, mass P B₀ W m ≤ η) {A : J →L[ℝ] I} (hA : ‖A‖ ≤ 1) :
    ‖P.comp (L.comp A - W.comp ((coeff C N L T).comp A))‖ ≤
      (η + 5 * ‖P‖ * Δ) * (1 + 4 * ‖B‖) := by
  have ht := robust_transfer (representation hN heig hinv) hW (contract_isometry hL)
    hT hB h₀ hΔ hmass
  rw [← comp_assoc W, ← sub_comp, ← comp_assoc]
  exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hA).trans ht)

/-- Row norms from the ordinary and normalized row errors, with g
equal to the square root of the true leverage bound. -/
theorem row_control {ε g : ℝ}
    (hW : ∀ x, ‖W x‖ = ‖x‖) (hL : ‖L‖ ≤ 1)
    (hrow : ‖P.comp W‖ ≤ g) (hop : ‖L - W.comp D‖ ≤ ε)
    (htest : ‖P.comp (L - W.comp D)‖ ≤ ε * g) :
    ‖P.comp L‖ ≤ (1 + 2 * ε) * g := by
  have hd : ‖D‖ ≤ 1 + ε := by
    calc
      ‖D‖ ≤ ‖W.comp D‖ := by
        apply opNorm_le_bound _ (norm_nonneg _)
        intro x
        rw [← hW (D x)]
        exact (W.comp D).le_opNorm x
      _ ≤ ‖W.comp D - L‖ + ‖L‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by rw [norm_sub_rev]; linarith only [hop, hL]
  have hwd : ‖P.comp (W.comp D)‖ ≤ g * (1 + ε) := by
    rw [← comp_assoc]
    exact (opNorm_comp_le _ _).trans
      (mul_le_mul hrow hd (norm_nonneg _) ((norm_nonneg _).trans hrow))
  rw [comp_sub] at htest
  linarith only [norm_le_norm_sub_add (P.comp L) (P.comp (W.comp D)), hwd, htest]

end Fast.Frames
