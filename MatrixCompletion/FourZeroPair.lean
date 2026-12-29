import MatrixCompletion.FrProjectBase

/-! # Ratios on rows missed by one column of a rank-two matrix

At every row where one column vanishes, the square of the other entry is
proportional to the left leverage score with one common proportionality
constant. This also handles rows where both entries are zero. -/

namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Finset Matrix Leverage Projective

private theorem zero_scale {n : ℕ} {X : Mat n 2} (S : CompactSVD X 2)
    {j k : Fin 2} (ne : j ≠ k) :
    ∃ c : ℝ, ∀ i, X i j = 0 → X i k ^ 2 = c * (scores S).1 i := by
  let L := ∑ l, (S.V k l / S.σ l)^2
  have nn : L ≠ 0 := by
    intro e
    have all := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun l _ => sq_nonneg (S.V k l / S.σ l))).mp e
    have nz (l : Fin 2) : S.V k l = 0 :=
      (div_eq_zero_iff.mp (sq_eq_zero_iff.mp (all l (mem_univ l)))).resolve_right
        (S.positive l).ne'
    have vs := congrFun (saturated_right S) k
    simp [scores, nz] at vs
  have xv : X * S.V = S.U * diagonal S.σ := by
    conv_lhs => lhs; rw [S.reconstruct]
    rw [Matrix.mul_assoc, S.orthV, Matrix.mul_one]
  refine ⟨L⁻¹,fun i h => ?_⟩
  have comp (l : Fin 2) : S.U i l = X i k * (S.V k l / S.σ l) := by
    rw [← mul_div_assoc, eq_div_iff (S.positive l).ne', ← Matrix.mul_diagonal, ← xv,
      Matrix.mul_apply]
    rw [sum_eq_single k]
    · intro z _ zk
      have zj : z = j := by omega
      rw [zj,h,zero_mul]
    · simp
  change X i k ^ 2 = L⁻¹ * ∑ l, (S.U i l)^2
  simp only [comp,mul_pow,← Finset.mul_sum]
  exact (inv_mul_cancel_left₀ nn _).symm.trans (by ring)

/-- At two rows missed by the same column the other-column projective
ratio is fixed up to sign by the scores. No division at a zero is needed. -/
theorem zero_pair {n : ℕ} {X Y : Mat n 2} (S : CompactSVD X 2) (T : CompactSVD Y 2)
    (same : scores S = scores T) {a b : Fin n} {j k : Fin 2} (ne : j ≠ k)
    (xa : X a j = 0) (xb : X b j = 0) (ya : Y a j = 0) (yb : Y b j = 0) :
    (X a k * Y b k)^2 = (Y a k * X b k)^2 := by
  obtain ⟨c,h⟩ := zero_scale S ne
  obtain ⟨d,g⟩ := zero_scale T ne
  rw [mul_pow,mul_pow,h a xa,h b xb,g a ya,g b yb,same]
  ring

end
end MatrixCompletion.Nonadaptive.Four
