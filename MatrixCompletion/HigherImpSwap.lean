import MatrixCompletion.DeltaPerm

/-! # Swapping two labels to estimate the weighted number of hit blocks -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical
variable {m K : ℕ}

private abbrev P (m : ℕ) := Equiv.Perm (Fin m)

def signWeight (J : Finset (Fin K)) (B S : Fin K → Finset (Fin m)) (σ : P m) : ℝ :=
  ∏ i ∈ J, if Disjoint ((B i).map σ.toEmbedding) (S i) then (1/2 : ℝ) else 1

theorem signWeight_nonneg (J : Finset (Fin K)) (B S : Fin K → Finset (Fin m)) (σ : P m) :
    0 ≤ signWeight J B S σ := prod_nonneg fun _ _ => by split <;> norm_num

/-- A transposition affects at most two factors in the selected product. -/
private theorem swap_weight (J : Finset (Fin K)) (B S : Fin K → Finset (Fin m))
    (ds : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j))
    (σ : P m) (x y : Fin m) :
    signWeight J B S (σ * Equiv.swap x y) ≤ 4 * signWeight J B S σ := by
  let A := J.filter fun i => x ∈ B i ∨ y ∈ B i
  have one (z : Fin m) : (J.filter fun i => z ∈ B i).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    obtain ⟨u,h⟩ := mem_filter.mp hi
    obtain ⟨v,g⟩ := mem_filter.mp hj
    exact by_contra fun ne => disjoint_left.mp (ds i u j v ne) h g
  have small : A.card ≤ 2 := by
    unfold A
    rw [filter_or]
    exact (card_union_le _ _).trans (Nat.add_le_add (one x) (one y))
  let f (τ : P m) (i : Fin K) : ℝ :=
    if Disjoint ((B i).map τ.toEmbedding) (S i) then (1/2 : ℝ) else 1
  have nn (τ i) : 0 ≤ f τ i := by unfold f; split <;> norm_num
  have eq : (∏ i ∈ J \ A, f (σ * Equiv.swap x y) i) = ∏ i ∈ J \ A, f σ i := by
    refine prod_congr rfl fun i hi => ?_
    have outside : ¬(x ∈ B i ∨ y ∈ B i) :=
      fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
    have labels : (B i).map (σ * Equiv.swap x y).toEmbedding = (B i).map σ.toEmbedding := by
      rw [map_eq_image,map_eq_image]
      refine image_congr fun z hz => ?_
      have zx : z ≠ x := by rintro rfl; exact outside (.inl hz)
      have zy : z ≠ y := by rintro rfl; exact outside (.inr hz)
      change (σ * Equiv.swap x y) z = σ z
      rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne zx zy]
    unfold f
    rw [labels]
  have cap : (∏ i ∈ A, f (σ * Equiv.swap x y) i) ≤ 1 :=
    prod_le_one (fun i _ => nn _ i) (fun _ _ => by unfold f; split <;> norm_num)
  have low : (1:ℝ)/4 ≤ ∏ i ∈ A, f σ i := by
    calc
      _ = (1/2:ℝ)^2 := by norm_num
      _ ≤ (1/2:ℝ)^A.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) small
      _ = ∏ _i ∈ A, (1/2:ℝ) := (prod_const _).symm
      _ ≤ _ := prod_le_prod (fun _ _ => by norm_num)
        (fun _ _ => by unfold f; split <;> norm_num)
  have sub : A ⊆ J := filter_subset _ _
  change (∏ i ∈ J, f (σ * Equiv.swap x y) i) ≤ 4 * ∏ i ∈ J, f σ i
  rw [← prod_sdiff sub, ← prod_sdiff (f := f σ) sub, eq, mul_left_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [low,cap]) (prod_nonneg fun i _ => nn _ i)

private theorem label_weight (hm : 0 < m) (W : P m → ℝ)
    (swap : ∀ σ x y, W (σ * Equiv.swap x y) ≤ 4 * W σ)
    (x : Fin m) (S : Finset (Fin m)) :
    (∑ σ, if σ x ∈ S then W σ else 0) ≤ S.card * (4 * ∑ σ, W σ) / m := by
  let g (σ : P m) := if σ x ∈ S then W σ else 0
  have bound (σ : P m) : (∑ y, g (σ * Equiv.swap x y)) ≤ S.card * (4 * W σ) := by
    calc
      _ ≤ ∑ y, if σ y ∈ S then 4 * W σ else 0 := by
        refine sum_le_sum fun y _ => ?_
        simp only [g, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        split
        · exact swap _ _ _
        · exact le_rfl
      _ = _ := by
        rw [Equiv.sum_comp σ (fun z => if z ∈ S then 4 * W σ else 0),
          ← sum_filter, filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have h := sum_le_sum (s := univ) fun σ _ => bound σ
  have perm (y : Fin m) : (∑ σ, g (σ * Equiv.swap x y)) = ∑ σ, g σ :=
    Equiv.sum_comp (Equiv.mulRight (Equiv.swap x y)) g
  rw [sum_comm] at h
  simp_rw [perm] at h
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,← mul_sum] at h
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact h

/-- A weighted union bound over source labels, followed by a sum over
the disjoint row sets. The column sets need only be disjoint inside J. -/
theorem signWeight_hits (hm : 0 < m) (J : Finset (Fin K)) (B S : Fin K → Finset (Fin m))
    (ds : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j))
    {ρ a : ℝ} (hp : 0 < ρ) (width : ∀ i, ((B i).card:ℝ) ≤ 2*m/ρ)
    (cost : ∑ i, ((S i).card:ℝ) ≤ a) :
    (∑ σ, signWeight J B S σ *
        ∑ i, if Disjoint ((B i).map σ.toEmbedding) (S i) then (0:ℝ) else 1) ≤
      8 * a / ρ * ∑ σ, signWeight J B S σ := by
  let W := signWeight J B S
  have nn (σ) : 0 ≤ W σ := signWeight_nonneg _ _ _ _
  have tot : 0 ≤ ∑ σ, W σ := sum_nonneg fun σ _ => nn σ
  have each (i : Fin K) :
      (∑ σ, W σ * (if Disjoint ((B i).map σ.toEmbedding) (S i) then (0:ℝ) else 1)) ≤
      ((S i).card:ℝ) * (8 / ρ * ∑ σ, W σ) := by
    calc
      _ ≤ ∑ σ, ∑ x ∈ B i, if σ x ∈ S i then W σ else 0 := by
        refine sum_le_sum fun σ _ => ?_
        have pos (x : Fin m) (_ : x ∈ B i) : 0 ≤ if σ x ∈ S i then W σ else 0 :=
          ite_nonneg (nn σ) le_rfl
        split
        · rw [mul_zero]
          exact sum_nonneg pos
        next h =>
          obtain ⟨z,hb,hs⟩ := not_disjoint_iff.mp h
          obtain ⟨x,hx,rfl⟩ := mem_map.mp hb
          rw [mul_one]
          exact le_trans (le_of_eq (if_pos (show σ x ∈ S i from hs)).symm) (single_le_sum pos hx)
      _ ≤ ∑ _x ∈ B i, (S i).card * (4 * ∑ σ, W σ) / m := by
        rw [sum_comm]
        exact sum_le_sum fun x _ => label_weight hm W (swap_weight J B S ds) x _
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (width i) (by positivity)).trans_eq ?_
        field_simp
        ring
  conv_lhs => simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (fun i _ => each i)).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right cost (by positivity)).trans_eq ?_
  unfold W
  ring

end
end MatrixCompletion.Nonadaptive
