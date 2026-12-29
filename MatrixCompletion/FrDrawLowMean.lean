import MatrixCompletion.FrCoverBase

/-! # Cyclic column shifts for a common coverage experiment -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical

variable {n m h w : ℕ}

open scoped Fin.CommRing in
theorem FrCover.shift_mass (F : FrCover m h w) (hm : 0 < m)
    (p : Entry n m → ℝ) (nn : ∀ e, 0 ≤ p e) :
    ∃ σ : Equiv.Perm (Fin m), (∑ i, ∑ e ∈ F.cell σ i, p e) ≤
      (h:ℝ)*w*(∑ e, p e)/m := by
  letI : NeZero m := ⟨hm.ne'⟩
  let mass (i : Fin n) := ∑ j, p (i,j)
  let cost (t : Fin m) := ∑ i, ∑ e ∈ F.cell (Equiv.addLeft t) i, p e
  have sum : ∑ t, cost t ≤ (h:ℝ)*w*(∑ e, p e) := by
    unfold cost
    rw [sum_comm,Fintype.sum_prod_type,Fintype.sum_prod_type p,mul_sum]
    refine sum_le_sum fun i _ => ?_
    calc
      _ ≤ ∑ _ : Fin h, (w:ℝ)*mass i := by
        refine sum_le_sum fun j _ => ?_
        simp only [cell,sum_product,sum_singleton,sum_map,Equiv.coe_toEmbedding]
        rw [sum_comm]
        have one (u : Fin m) : (∑ t, p (i,Equiv.addLeft t u)) = mass i :=
          Equiv.sum_comp (Equiv.addRight u) (fun l => p (i,l))
        simp only [one,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (F.width j))
          (sum_nonneg fun _ _ => nn _)
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc,mass]
  let a := (h:ℝ)*w*(∑ e, p e)/m
  have avg : ∑ t, cost t ≤ ∑ _ : Fin m, a := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact sum.trans_eq (mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)).symm
  obtain ⟨t,_,ht⟩ := exists_le_of_sum_le univ_nonempty avg
  exact ⟨Equiv.addLeft t,ht⟩

end
end MatrixCompletion.Nonadaptive
