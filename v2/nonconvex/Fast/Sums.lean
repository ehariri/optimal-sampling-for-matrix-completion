import Fast.ComparisonCanonical
import Fast.CoeffInputs
import Fast.WindowsJet

/-!
# Why the symmetric update uses the same masks as the ordered words

Ordered Taylor products can fail to be symmetric. We first sum all
products of each retained degree. On the curve of symmetric dilations
the Taylor error is O(x^(K+1)), so every retained coefficient is itself
a dilation. This justifies using the full entrywise mask on each ordered
word even when the algorithm extracts a single off-diagonal block.
-/
noncomputable section
namespace Fast.Sums
open Finset Filter Topology Comparison Windows Numerics Recovery Coefficients
open Comparison.Canonical
open scoped Classical

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {n d K : ℕ} {M : MatrixCompletion.Mat n n} {Q : Jets n} {C α p a : ℝ}

theorem invariant {T : Submodule ℝ A} {X : Fin K → A}
    {R : ∀ q, A[×q]→L[ℝ] A} {F : A → A} (L : A →ₗ[ℝ] A)
    (h : TaylorOn T K R F) (hF : ∀ y ∈ T, L (F y) = 0)
    (hm : ∀ i, X i ∈ T) (hd : d ≤ K) : L (composed R X d) = 0 := by
  obtain ⟨b,hb,hf⟩ := h
  let P := L.toContinuousLinearMap
  have hu : 0 ≤ ‖P‖ * b * (∑ i, ‖X i‖)^(K+1) := by positivity
  refine polynomial_unique (s := range (K*K+1)) (K := K)
    (f := fun j => L (composed R X j)) hu ?_ hd ?_
  · have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    have hone : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
    filter_upwards [(curve_small X).eventually hf,hpos,hone] with x h₁ hp hx
    have hx' := curve_mem hm x
    have hv := h₁ hx'
    have he : (∑ j ∈ range (K*K+1), x^j • L (composed R X j)) =
        P (full R K (curve X x) - F (curve X x)) := by
      change _ = L _
      rw [map_sub,hF _ hx',sub_zero,curve_full,map_sum]
      simp only [map_smul]
    rw [he]
    refine (P.le_opNorm _).trans ?_
    rw [norm_sub_rev]
    have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (curve_norm X hp.le hx.le) (K+1)) hb
    exact (mul_le_mul_of_nonneg_left (hv.trans l) (norm_nonneg P)).trans_eq
      (by rw [mul_pow]; ring)
  · apply mem_range.mpr
    nlinarith only [hd, Nat.le_self_pow (by decide : 2 ≠ 0) K]

theorem composed_double (t : Taylor M Q K C α) (hc : 0 ≤ C) (ha : 0 < a)
    {X : Fin K → Sq (2*n)} (hm : ∀ i, X i ∈ LinearMap.range (double n)) (hd : d ≤ K) :
    double n ((upperRight n).extract (composed (Q a) X d)) = composed (Q a) X d := by
  have ht : TaylorOn (LinearMap.range (double n)) K (Q a) (centered M a) :=
    ⟨_,show 0 ≤ C^(K+2) * ((K+1).factorial : ℝ)^α by positivity,
      Eventually.of_forall (t.remainder a ha)⟩
  let L := (double n).comp (upperRight n).extract - LinearMap.id
  have hf (Z : Sq (2*n)) (_ : Z ∈ LinearMap.range (double n)) :
      L (centered M a Z) = 0 := by
    simp [L, centered]
  exact sub_eq_zero.mp (invariant L ht hf hm hd)
end Fast.Sums
