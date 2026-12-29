import MatrixCompletion.FrCover
import MatrixCompletion.HigherEntrySigns
import MatrixCompletion.ImpRows

/-! # The mean number of missed cells after a column permutation -/
namespace MatrixCompletion.Nonadaptive.FrEntry
noncomputable section
open Finset Classical
variable {n m h w : ℕ} {v : Weight n m} {b β : ℝ}

private def idx (n h : ℕ) : Fin (n*h) ≃ Fin n × Fin h := finProdFinEquiv.symm

open private average_power from MatrixCompletion.NAIndependent in
private theorem avg_miss (hn : 0 < n) (hm : 0 < m) (hh : 0 < h)
    (hv : IsLaw v) (hb : cost v ≤ b) (cap : 4*b ≤ (n:ℝ)*m) :
    (↑(n*h):ℝ) * (1-2*b/((n:ℝ)*m))^w ≤ ∑ Ω, v Ω * ∑ i : Fin (n*h),
      (max 0 (1-2*((observed Ω {(idx n h i).1}).card:ℝ)/m))^w := by
  let u (Ω : Sample n m) (i : Fin (n*h)) := ((observed Ω {(idx n h i).1}).card:ℝ)
  have kp : (0:ℝ) < ↑(n*h) := by positivity
  have pos : 0 ≤ 1-2*b/((n:ℝ)*m) := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith only [cap,show 0 ≤ (n:ℝ)*m by positivity]
  refine average_power hv kp pos (fun Ω i => max 0 (1-2*u Ω i/m))
    (fun _ _ => le_max_left _ _) ?_
  have rows (Ω : Sample n m) : ∑ i, u Ω i = (h:ℝ)*Ω.card := by
    unfold u
    rw [(idx n h).sum_comp (fun z => ((observed Ω {z.1}).card:ℝ)),
      Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,imp_row_sum]
  have total : ∑ Ω, v Ω * ∑ i, u Ω i ≤ (h:ℝ)*b := by
    simp_rw [rows,mul_left_comm (v _) (h:ℝ),← mul_sum]
    exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg h)

  have cmp : (2/(m:ℝ))*(h*b) = (↑(n*h):ℝ)*(2*b/((n:ℝ)*m)) := by
    push_cast
    field_simp
  calc
    _ ≤ (↑(n*h):ℝ) - (2/m:ℝ)*(∑ Ω, v Ω * (∑ i, u Ω i)) := by
      rw [mul_sub,mul_one,← cmp]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left total (by positivity)) _
    _ = ∑ Ω, v Ω * ∑ i, (1-2*u Ω i/m) := by
      simp_rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
        ← sum_div,← mul_sum,mul_sub]
      rw [sum_sub_distrib,← sum_mul,hv.2,one_mul,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := sum_le_sum fun Ω _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun _ _ => le_max_right _ _) (hv.1 Ω)

private def block (F : FrCover m h w) (σ : Equiv.Perm (Fin m)) (i : Fin (n*h)) :
    Sample n m := F.cell σ (idx n h i)

open private miss_exp from MatrixCompletion.HigherEntrySigns in
private theorem perm_misses (hn : 0 < n) (hm : 0 < m) (hh : 0 < h)
    (hv : IsLaw v) (hb : cost v ≤ b) (cap : 4*b ≤ (n:ℝ)*m)
    (hp : 0 < β) (width : (w:ℝ) ≤ 2*m/β) (room : 2*w ≤ m+2) (F : FrCover m h w) :
    ∃ σ, (↑(n*h):ℝ)*Real.exp (-(8*b/((n:ℝ)*β))) ≤
      ∑ i, chance v (fun Ω => Disjoint Ω (block F σ i)) := by
  have nn : 0 ≤ b :=
    (sum_nonneg fun Ω _ => mul_nonneg (hv.1 Ω) (Nat.cast_nonneg Ω.card)).trans hb
  have pow := miss_exp (k:=w) (x:=2*b/((n:ℝ)*m)) (y:=8*b/((n:ℝ)*β))
    (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith only [cap])) (by
      refine (mul_le_mul_of_nonneg_right width (by positivity)).trans_eq ?_
      field_simp
      ring)
  let M := Fintype.card (Equiv.Perm (Fin m))
  have pos : (0:ℝ) < M := by exact_mod_cast Fintype.card_pos
  let q (σ : Equiv.Perm (Fin m)) := ∑ i, chance v (fun Ω => Disjoint Ω (block F σ i))
  let a := (↑(n*h):ℝ)*Real.exp (-(8*b/((n:ℝ)*β)))
  have mean : a ≤ (∑ σ, q σ)/M := by
    refine (mul_le_mul_of_nonneg_left pow (Nat.cast_nonneg _)).trans
      ((avg_miss hn hm hh hv hb cap).trans ?_)
    let Y (Ω : Sample n m) (i : Fin (n*h)) (σ : Equiv.Perm (Fin m)) : ℝ :=
      if Disjoint ((F.blocks (idx n h i).2).map σ.toEmbedding)
        (observed Ω {(idx n h i).1}) then 1 else 0
    calc
      _ ≤ ∑ Ω, v Ω * ∑ i, ((∑ σ, Y Ω i σ) / M) :=
        sum_le_sum fun Ω _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
          perm_avoid hm _ _ (F.width _) room) (hv.1 Ω)
      _ = _ := by
        simp_rw [← sum_div,← mul_div_assoc]
        rw [← sum_div]
        congr 1
        simp_rw [mul_sum]
        rw [sum_comm]
        unfold q
        rw [sum_comm (f := fun σ i => chance v (fun Ω => Disjoint Ω (block F σ i)))]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        simp only [chance,block,FrCover.cell,disjoint_observed,Y,mul_ite,mul_one,mul_zero]
  have avg : (∑ _ : Equiv.Perm (Fin m), a) ≤ ∑ σ, q σ := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    exact (le_div_iff₀ pos).mp mean
  obtain ⟨σ, _, hσ⟩ := exists_le_of_sum_le univ_nonempty avg
  exact ⟨σ,hσ⟩

theorem miss_bound (hn : 0 < n) (hm : 0 < m) (hh : 0 < h)
    (hv : IsLaw v) (hi : Independent v) (hb : cost v ≤ b) (cap : 4*b ≤ (n:ℝ)*m)
    (hp : 0 < β) (width : (w:ℝ) ≤ 2*m/β) (room : 2*w ≤ m+2) (F : FrCover m h w)
    {q : ℝ} (ok : ∀ σ, q ≤ chance v (F.hits σ)) :
    q ≤ Real.exp (-(↑(n*h):ℝ)/2 * Real.exp (-(8*b/((n:ℝ)*β)))) := by
  obtain ⟨σ,mean⟩ := perm_misses hn hm hh hv hb cap hp width room F
  have ds : ∀ i j : Fin (n*h), i ≠ j → Disjoint
      (block (n:=n) F σ i) (block F σ j) :=
    fun i j ne => F.cell_disjoint σ _ _ (fun eq => ne ((idx n h).injective eq))
  refine (ok σ).trans (le_trans ?_ ((independent_survival hv hi _ ds).trans
    (Real.exp_le_exp.mpr (by linarith only [mean]))))
  refine sum_le_sum fun Ω _ => ?_
  by_cases hit : F.hits σ Ω
  · have every (i : Fin (n*h)) : ¬ Disjoint Ω (block F σ i) := hit (idx n h i)
    simp only [if_pos hit,survival,if_neg (every _),prod_const_one,mul_one,le_refl]
  rw [if_neg hit]
  exact mul_nonneg (hv.1 Ω) (prod_nonneg fun _ _ => ite_nonneg (by norm_num) zero_le_one)

end
end MatrixCompletion.Nonadaptive.FrEntry

