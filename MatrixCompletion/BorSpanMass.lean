import MatrixCompletion.BorModel
import MatrixCompletion.LevSplit

/-! # Probability of decreasing the unresolved tangent dimension -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage Module SampleReuse
variable {n m r : ℕ} {M : Mat n m}

/-- A direction still unseen by the observations is detected by this entry. -/
def detects (W : Submodule ℝ (Mat n m)) (e : Entry n m) : Prop :=
  ∃ Z ∈ W, Z e.1 e.2 ≠ 0

private def vectorize : Mat n m ≃ₗ[ℝ] EuclideanSpace ℝ (Entry n m) :=
  let flatten : Mat n m ≃ₗ[ℝ] (Entry n m → ℝ) :=
    { toFun := fun A e => A e.1 e.2
      invFun := fun z i j => z (i,j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  flatten.trans (WithLp.linearEquiv 2 ℝ (Entry n m → ℝ)).symm

private theorem vector_pair (X Y : Mat n m) :
    inner ℝ (vectorize X) (vectorize Y) = frobeniusInner Y X := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_prod_type]
  rfl

/-- Bessel's inequality bounds the total energy of an orthonormal family of
tangent directions at each entry by the sum of its two leverage scores. -/
private theorem tangent_diagonal (S : CompactSVD M r) (e : Entry n m) :
    ‖vectorize (tangentProj S (Matrix.single e.1 e.2 1))‖^2 ≤
      lev S.U e.1 + lev S.V e.2 := by
  rw [← real_inner_self_eq_norm_sq, vector_pair, projectedEntry_pairing, tangentProj_idem]
  have key : tangentProj S (Matrix.single e.1 e.2 1) e.1 e.2 =
      lev S.U e.1 + lev S.V e.2 - lev S.U e.1 * lev S.V e.2 := by
    simp [lev, tangentProj, Matrix.mul_apply, Matrix.single, ite_and, pow_two]
  rw [key]
  exact sub_le_self _ (mul_nonneg (lev_nonneg _ _) (lev_nonneg _ _))

theorem tangent_detects (S : CompactSVD M r) (W : Submodule ℝ (Mat n m))
    (sub : W ≤ tangentSpace S) :
    (finrank ℝ W : ℝ) ≤ ∑ e : Entry n m,
      if detects W e then lev S.U e.1 + lev S.V e.2 else 0 := by
  let T := W.map vectorize.toLinearMap
  let b := stdOrthonormalBasis ℝ T
  let v (k : Fin (finrank ℝ T)) : EuclideanSpace ℝ (Entry n m) := b k
  have orth : Orthonormal ℝ v := b.orthonormal
  have total (k) : ∑ e, (v k e)^2 = 1 := by
    have unit : ‖v k‖ = 1 := b.norm_eq_one k
    simpa [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs] using
      (show ‖v k‖^2 = 1 by rw [unit,one_pow])
  calc
    _ = (finrank ℝ T : ℝ) := by rw [show finrank ℝ T = finrank ℝ W from vectorize.finrank_map_eq W]
    _ = ∑ k, ∑ e, (v k e)^2 := by simp [total]
    _ = ∑ e, ∑ k, (v k e)^2 := sum_comm
    _ ≤ _ := by
      refine sum_le_sum fun e _ => ?_
      by_cases h : detects W e
      · rw [if_pos h]
        let Y := tangentProj S (Matrix.single e.1 e.2 1)
        have eq (k) : inner ℝ (v k) (vectorize Y) = v k e := by
          obtain ⟨Z,mem,eq⟩ := (b k).property
          have rep : vectorize Z = v k := eq
          rw [← rep, vector_pair, projectedEntry_pairing, show tangentProj S Z = Z from sub mem]
          rfl
        have bel := orth.sum_inner_products_le (s:=univ) (vectorize Y)
        simp only [eq, Real.norm_eq_abs, sq_abs] at bel
        exact bel.trans (tangent_diagonal S e)
      · rw [if_neg h]
        apply le_of_eq
        refine sum_eq_zero fun k _ => ?_
        obtain ⟨Z,mem,eq⟩ := (b k).property
        have rep : vectorize Z = v k := eq
        have zero : Z e.1 e.2 = 0 := by_contra fun ne => h ⟨Z,mem,ne⟩
        rw [← rep, show vectorize Z e = 0 from zero]
        norm_num

/-- One draw law from the reported scores gives the same detection bound
for every compatible target and every subspace of its tangent space. -/
theorem tangent_law {z : Scores n m} (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hz : Realized r z) :
    ∃ π : Law n m,
      (∀ e, π.prob e = (z.1 e.1 + z.2 e.2) / (r * ((n:ℝ)+m))) ∧
      ∀ X : Mat n m, ∀ S : CompactSVD X r, scores S = z →
      ∀ W : Submodule ℝ (Mat n m), W ≤ tangentSpace S →
        (finrank ℝ W : ℝ) ≤ 2 * (r * (n:ℝ)) *
           ∑ e, if detects W e then π.prob e else 0 := by
  obtain ⟨M,S,rfl⟩ := hz
  let K := (r:ℝ) * ((n:ℝ)+m)
  have hm := hr.trans_le hrm
  have kp : 0 < K := by unfold K; positivity
  let p (e : Entry n m) := (lev S.U e.1 + lev S.V e.2) / K
  have nn (e) : 0 ≤ p e := div_nonneg (add_nonneg (lev_nonneg _ _) (lev_nonneg _ _)) kp.le
  have tot : ∑ e, p e = 1 := by
    unfold p
    rw [← sum_div, div_eq_iff kp.ne', sum_add_distrib]
    rw [Fintype.sum_prod_type_right (fun e : Entry n m => lev S.U e.1),
      Fintype.sum_prod_type (fun e : Entry n m => lev S.V e.2)]
    simp only [sum_lev S.U S.orthU, sum_lev S.V S.orthV, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold K
    ring
  refine ⟨⟨p,nn,tot⟩,fun _ => rfl,?_⟩
  intro X T eq W sub
  have cap : K ≤ 2 * (r * (n:ℝ)) := by
    unfold K
    linarith only [mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ n by exact_mod_cast hmn)
      (Nat.cast_nonneg (α:=ℝ) r)]
  refine (tangent_detects T W sub).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  by_cases hit : detects W e
  · rw [if_pos hit,if_pos hit]
    change (scores T).1 e.1 + (scores T).2 e.2 ≤ 2 * (r * (n:ℝ)) * p e
    rw [eq]
    exact le_trans (le_of_eq (mul_div_cancel₀ _ kp.ne').symm)
      (mul_le_mul_of_nonneg_right cap (nn e))
  · rw [if_neg hit,if_neg hit,mul_zero]

end
end MatrixCompletion.Nonadaptive
