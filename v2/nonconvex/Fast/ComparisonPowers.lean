import Fast.ComparisonSeries
import Fast.Frames

/-!
# Weighted powers of the reference perturbation

The coefficient hypothesis is imposed on the ordered products tested
by P. The bound holds simultaneously at all finite depths and plugs
directly into the zero-gap frame comparison in `Fast.Frames`.
-/

open Finset ContinuousLinearMap
noncomputable section
namespace Fast.Comparison

variable {E F R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup R] [NormedSpace ℝ R]

def test (P : E →L[ℝ] F) (W : R →L[ℝ] E) :
    (E →L[ℝ] E) →L[ℝ] (R →L[ℝ] F) :=
  (compL ℝ R E F P).comp ((compL ℝ R E E).flip W)

theorem test_norm (P : E →L[ℝ] F) {W : R →L[ℝ] E} (hw : ‖W‖ ≤ 1) :
    ‖test P W‖ ≤ ‖P‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro Z
  exact (opNorm_comp_le P (Z.comp W)).trans
    (mul_le_mul_of_nonneg_left ((opNorm_comp_le Z W).trans
      (mul_le_of_le_one_right (norm_nonneg _) hw)) (norm_nonneg _))

/-- An ordered product of j perturbations followed by the frame and test. -/
def productTest (P : E →L[ℝ] F) (W : R →L[ℝ] E) (j : ℕ) :
    (E →L[ℝ] E)[×j]→L[ℝ] (R →L[ℝ] F) :=
  (test P W).compContinuousMultilinearMap
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ j (E →L[ℝ] E))

theorem productTest_diag (P : E →L[ℝ] F) (W : R →L[ℝ] E)
    (j : ℕ) (B : E →L[ℝ] E) :
    productTest P W j (fun _ => B) = P.comp ((B^j).comp W) := by
  have he : ContinuousMultilinearMap.mkPiAlgebraFin ℝ j (E →L[ℝ] E) (fun _ => B) = B^j :=
    MultilinearMap.mkPiAlgebraFin_apply_const (R := ℝ) (n := j) B
  change test P W (ContinuousMultilinearMap.mkPiAlgebraFin ℝ j (E →L[ℝ] E) (fun _ => B)) = _
  rw [he]
  rfl

theorem productTest_norm (P : E →L[ℝ] F) {W : R →L[ℝ] E} (hw : ‖W‖ ≤ 1)
    {j : ℕ} (hj : 0 < j) : ‖productTest P W j‖ ≤ ‖P‖ := by
  apply (norm_compContinuousMultilinearMap_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _)
    (ContinuousMultilinearMap.norm_mkPiAlgebraFin_le_of_pos hj)).trans
  exact test_norm P hw

variable {K : ℕ} {η : ℝ} {B : Fin K → (E →L[ℝ] E)} {P : E →L[ℝ] F} {W : R →L[ℝ] E}

/-- Test-specific bound on the retained coefficients. This is the forest
part of the simultaneous mask event, not an independent event per factor. -/
def Forest (η : ℝ) (B : Fin K → (E →L[ℝ] E)) (P : E →L[ℝ] F) (W : R →L[ℝ] E) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ d : ℕ, j ≤ d → d ≤ K →
    ‖coefficient (productTest P W j) B d‖ ≤ η^d

private theorem low_degrees (hf : Forest η B P W) (he : 0 ≤ η)
    (he' : η ≤ 1/2) {j : ℕ} (hj : 0 < j) :
    ‖∑ d ∈ range K, coefficient (productTest P W j) B d‖ ≤ 2*η^j := by
  have hzero (m : ℕ) (hm : m ≤ j) :
      ∑ d ∈ range m, coefficient (productTest P W j) B d = 0 :=
    sum_eq_zero fun d hd => coefficient_zero (lt_of_lt_of_le (mem_range.mp hd) hm) _ _
  rcases le_total K j with h | h
  · rw [hzero K h, norm_zero]; positivity
  have hsplit := sum_range_add (fun d => coefficient (productTest P W j) B d) j (K-j)
  rw [Nat.add_sub_of_le h, hzero j le_rfl, zero_add] at hsplit
  rw [hsplit]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (geom_from he he' j (K-j)))
  intro i hi
  have := mem_range.mp hi
  exact hf j hj (j+i) (by omega) (by omega)

/-- A single bound tracks even the powers beyond K. For those powers
the retained part is identically zero. -/
theorem tested_power (hb : Coeff η B) (hf : Forest η B P W)
    (hw : ‖W‖ ≤ 1) (he : 0 ≤ η) (he' : η ≤ 1/3200) {j : ℕ} (hj : 0 < j) :
    ‖P.comp (((atOne B)^j).comp W)‖ ≤
      2*η^j + ‖P‖ * (1/200 : ℝ)^j / 2^K := by
  have hr : radius B ≤ 1/200 :=
    (hb.radius_le he (by linarith only [he'])).trans (by linarith only [he'])
  have ht := multilinear_tail (productTest P W j) B K
  rw [productTest_diag] at ht
  have hu := ht.trans (div_le_div_of_nonneg_right
    (mul_le_mul (productTest_norm P hw hj) (pow_le_pow_left₀ (radius_nonneg B) hr j)
      (by have := radius_nonneg B; positivity) (norm_nonneg _)) (by positivity))
  have hl := low_degrees hf he (by linarith only [he']) hj
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hu hl).trans_eq (add_comm _ _))

/-- The full test norm is charged only on the exponentially small tail. -/
theorem weighted_mass (hb : Coeff η B) (hf : Forest η B P W)
    (hw : ‖W‖ ≤ 1) (he : 0 ≤ η) (he' : η ≤ 1/3200) (m : ℕ) :
    Frames.mass P (atOne B) W m ≤ 16*η + ‖P‖ / 2^K := by
  have hterm (i : ℕ) :
      4^(i+1) * ‖P.comp (((atOne B)^(i+1)).comp W)‖ ≤
        2 * (4*η)^(i+1) + ‖P‖ / 2^K * (4 * (1/200:ℝ))^(i+1) := by
    apply (mul_le_mul_of_nonneg_left (tested_power hb hf hw he he' (Nat.succ_pos i))
      (by positivity : 0 ≤ (4:ℝ)^(i+1))).trans_eq
    simp only [Nat.succ_eq_add_one, mul_pow]
    ring
  unfold Frames.mass
  refine (sum_le_sum (fun i _ => hterm i)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  apply add_le_add
  · linarith only [geom_pos (by positivity : 0 ≤ 4*η) (by linarith only [he']) m]
  · apply mul_le_of_le_one_right (by positivity)
    exact (geom_pos (by norm_num : (0:ℝ) ≤ 4*(1/200:ℝ)) (by norm_num) m).trans (by norm_num)

theorem weighted_mass_small (hb : Coeff η B) (hf : Forest η B P W)
    (hw : ‖W‖ ≤ 1) (he : 0 ≤ η) (he' : η ≤ 1/3200) (ht : ‖P‖ / 2^K ≤ η) (m : ℕ) :
    Frames.mass P (atOne B) W m ≤ 17*η := by
  linarith only [weighted_mass hb hf hw he he' m, ht]

variable {I J : Type*} [NormedAddCommGroup I] [NormedSpace ℝ I]
    [NormedAddCommGroup J] [NormedSpace ℝ J]

/-- The same coefficient map works for all tests. The input perturbation
is the physical one at the current scale, not the reference polynomial.
The assumed eigenspace equation and singular-value floor are the spectral
inputs to this implication. -/
theorem tested_frame (hb : Coeff η B) (hf : Forest η B P W)
    (hw : ∀ x, ‖W x‖ = ‖x‖) (he : 0 ≤ η) (he' : η ≤ 1/3200)
    {H N : E →L[ℝ] E} {C : E →L[ℝ] R} {L : I →L[ℝ] E} {S T : I →L[ℝ] I}
    {U : J →L[ℝ] I} {Δ : ℝ}
    (hn : W.comp (C.comp N) = N) (heig : (N + H).comp L = L.comp S)
    (hinv : S.comp T = ContinuousLinearMap.id ℝ I)
    (hL : ∀ x, ‖L x‖ = ‖x‖) (hT : ‖T‖ ≤ 4) (hU : ‖U‖ ≤ 1)
    (hΔ : ‖H - atOne B‖ ≤ Δ) (hΔ' : Δ ≤ 1/200) :
    ‖P.comp (L.comp U - W.comp ((Frames.coeff C N L T).comp U))‖ ≤
      (16*η + ‖P‖ / 2^K + 5*‖P‖*Δ) * (1 + 4 * ‖H‖) := by
  have h₀ : ‖atOne B‖ ≤ 1/200 := (atOne_le B).trans
    ((hb.radius_le he (by linarith only [he'])).trans (by linarith only [he']))
  have hH : ‖H‖ ≤ 1/100 := by
    linarith only [norm_le_norm_sub_add H (atOne B), h₀, hΔ, hΔ']
  have hW : ‖W‖ ≤ 1 := opNorm_le_bound W (by norm_num) (fun x => by rw [hw, one_mul])
  exact Frames.eigenframe_transfer hn heig hinv hw hL hT hH
    (by linarith only [h₀]) hΔ (weighted_mass hb hf hW he he') hU

end Fast.Comparison
