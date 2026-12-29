import MatrixCompletion.FrTreeBase
import MatrixCompletion.FrCross

/-! # Mixing the clipped score law with the uniform law -/

namespace MatrixCompletion.Nonadaptive.FrUpper
noncomputable section
open Finset Classical Leverage

variable {n m r : ℕ} {α : ℝ}

private theorem clip_totals (U : Mat n r) (gram : U.transpose * U = 1)
    (u : Fin n → ℝ) (hu : ∀ i, lev U i ≤ u i) (su : ∑ i, u i ≤ α*r) :
    (r:ℝ) ≤ ∑ i, min (u i) 1 ∧ (∑ i, min (u i) 1) ≤ min (α*r) (n:ℝ) := by
  constructor
  · exact (sum_lev U gram).symm.le.trans
      (sum_le_sum fun i _ => le_min (hu i) (fr_lev_cap U gram i))
  · refine le_min ((sum_le_sum fun i _ => min_le_left (u i) (1:ℝ)).trans su) ?_
    simpa using (sum_le_sum (s:=univ) fun i _ => min_le_right (u i) (1:ℝ))

/-- A common law controls the clipped scores while assigning at least half
the uniform mass at each entry. The entire law is fixed by the bounds. -/
theorem ordered_law (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (u : Fin n → ℝ) (v : Fin m → ℝ) (su : ∑ i, u i ≤ α*r) (sv : ∑ j, v j ≤ α*r)
    (real : EnvelopeRealized r u v) :
    ∃ π : Law n m,
      (∀ e : Entry n m, min (u e.1) 1 + min (v e.2) 1 ≤ 4*B n m r α * π.prob e) ∧
      ∀ e : Entry n m, 1/(2*(n:ℝ)*m) ≤ π.prob e := by
  obtain ⟨X,S,hu,hv⟩ := real
  have hm := hr.trans_le hrm
  have hn := hm.trans_le hmn
  have hp := zero_lt_one.trans_le ha
  obtain ⟨ul,uh⟩ := clip_totals S.U S.orthU u hu su
  obtain ⟨vl,vh⟩ := clip_totals S.V S.orthV v hv sv
  let w (e : Entry n m) := min (u e.1) 1 + min (v e.2) 1
  have nn (e) : 0 ≤ w e :=
    add_nonneg (le_min ((lev_nonneg S.U e.1).trans (hu _)) zero_le_one)
      (le_min ((lev_nonneg S.V e.2).trans (hv _)) zero_le_one)
  let t := ∑ e, w e
  have tot : t = m*(∑ i, min (u i) 1) + n*(∑ j, min (v j) 1) := by
    unfold t w
    rw [sum_add_distrib,Fintype.sum_prod_type_right (fun e : Entry n m => min (u e.1) 1),
      Fintype.sum_prod_type (fun e : Entry n m => min (v e.2) 1)]
    simp
  have tp : 0 < t := by
    rw [tot]
    have up : 0 < ∑ i, min (u i) 1 := lt_of_lt_of_le (by positivity) ul
    have vp : 0 < ∑ i, min (v i) 1 := lt_of_lt_of_le (by positivity) vl
    positivity
  have bound : t ≤ 2*B n m r α := by
    rw [tot,two_mul,B]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left vh (Nat.cast_nonneg n))
    refine (mul_le_mul_of_nonneg_left uh (Nat.cast_nonneg m)).trans ?_
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg (α:=ℝ) n)]
    refine le_min ?_ ?_
    · exact mul_le_mul (by exact_mod_cast hmn) (min_le_left _ _) (by positivity) (by positivity)
    · rw [mul_comm (n:ℝ)]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg m)
  let p (e) := 1/(2*(n:ℝ)*m) + w e / (2*t)
  have uniform (e) : 1/(2*(n:ℝ)*m) ≤ p e :=
    le_add_of_nonneg_right (div_nonneg (nn e) (by positivity))
  have nonneg (e) : 0 ≤ p e := le_trans (by positivity) (uniform e)
  have mass : ∑ e, p e = 1 := by
    unfold p
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div]
    change (Fintype.card (Fin n × Fin m):ℝ) * _ + t / (2*t) = 1
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
    field_simp
    ring
  refine ⟨⟨p,nonneg,mass⟩,fun e => ?_,uniform⟩
  have le : w e / (2*t) ≤ p e := le_add_of_nonneg_left (by positivity)
  have cost : 2*t ≤ 4*B n m r α := by linarith only [bound]
  exact ((div_le_iff₀' (show 0 < 2*t by positivity)).mp le).trans
    (mul_le_mul_of_nonneg_right cost (nonneg e))

end
end MatrixCompletion.Nonadaptive.FrUpper
