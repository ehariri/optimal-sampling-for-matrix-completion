import MatrixCompletion.NAApprox
import MatrixCompletion.NAAmplify

/-! # Confidence amplification for the approximate-score product sampler -/

namespace MatrixCompletion.Nonadaptive
open Finset Classical Leverage

open private fail fail_eq batch_counts pooled from MatrixCompletion.NAAmplify in
/-- Repeated independent batches use the same rounded product distribution.
The extra mass factor α enters only linearly, for every requested confidence. -/
theorem approximate_iid_confidence {n m r k : ℕ} {α δ : ℝ} {X : Mat n m}
    (S : CompactSVD X r) (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (tall : m ≤ n) (ha : 1 ≤ α) (u : Fin n → ℝ) (v : Fin m → ℝ)
    (hu : ∀ i, (scores S).1 i ≤ u i) (hv : ∀ j, (scores S).2 j ≤ v j)
    (su : ∑ i, u i ≤ α*r) (sv : ∑ j, v j ≤ α*r)
    (hp : 0 < δ) (hd : δ ≤ 1/10)
    (rate : 2^44 * (α * dimRate n m r δ) ≤ (k:ℝ)) :
    1 - δ ≤ ∑ x : Fin k → Entry n m, if UniqueRecovery (univ.image x) X then
      ∏ t, (productPlan hn hm r (fun i => u i/α, fun j => v j/α)).prob (x t) else 0 := by
  have two : (2:ℝ) ≤ (n:ℝ)+m := by exact_mod_cast (show 2 ≤ n+m by omega)
  have one : 1 ≤ α * ↑(r*n) :=
    one_le_mul_of_one_le_of_one_le ha (by exact_mod_cast (show 1 ≤ r*n from Nat.mul_pos hr hn))
  rw [dimRate, ← mul_assoc α] at rate
  obtain ⟨b,T,base,count,tail⟩ := batch_counts two one hp hd rate
  have bnd : (2:ℝ)^43 * α * r * n * Real.log ((n:ℝ)+m) ≤ b := by
    simpa only [Nat.cast_mul, mul_assoc] using base
  let p := productPlan hn hm r (fun i => u i/α, fun j => v j/α)
  let E (Ω : Sample n m) := UniqueRecovery Ω X
  have prob : fail p E b ≤ ((n:ℝ)+m)⁻¹^3 := by
    rw [fail_eq,sub_le_comm]
    exact approximate_product_recovery S hn hm hr tall ha u v hu hv su sv bnd
  have h := (pooled p E (Sampling.uniqueRecovery_monotone X) b T _ (by positivity)
    prob count).trans tail
  rw [fail_eq,sub_le_comm] at h
  exact h

end MatrixCompletion.Nonadaptive
