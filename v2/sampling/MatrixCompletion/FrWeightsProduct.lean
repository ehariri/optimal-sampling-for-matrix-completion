import MatrixCompletion.FrWeightsScalar

/-! # Products of symmetric cutoffs

Maximize the total weight of a translated box on a discrete additive
group. Every translated box can be recentered at a point of its support.
Thus the maximum on a single compact parameter cube controls all shifts.
-/
namespace MatrixCompletion.Nonadaptive.FrWeight
noncomputable section
open Finset Classical

variable {D Γ : Type} [Fintype D]

def box (z : D → ℝ) : ℝ := ∏ i, bump (z i)
def enlarged (ε : ℝ) (z : D → ℝ) : ℝ := ∏ i, wide ε (z i)

theorem box_nn (z : D → ℝ) : 0 ≤ box z := prod_nonneg fun _ _ => bump_nn _
theorem enlarged_nn (ε : ℝ) (z : D → ℝ) : 0 ≤ enlarged ε z :=
  prod_nonneg fun _ _ => wide_nn _ _

theorem box_bound {z : D → ℝ} (hn : box z ≠ 0) (i : D) : |z i| ≤ 1 := by
  by_contra! big
  exact hn (prod_eq_zero_iff.mpr ⟨i,mem_univ _,bump_off big.le⟩)

theorem enlarged_bound {ε : ℝ} {z : D → ℝ} (hn : enlarged ε z ≠ 0) (i : D) : |z i| ≤ 3 := by
  by_contra! big
  exact hn (prod_eq_zero_iff.mpr ⟨i,mem_univ _,wide_off ε big.le⟩)

theorem symmetric_product {ε : ℝ} (he : ε ≤ 1) (z y : D → ℝ) (hy : ∀ i, |y i| ≤ ε) :
    2*box z ≤ enlarged ε (z+y) + enlarged ε (z-y) := by
  have prod : (box z)^2 ≤ enlarged ε (z+y)*enlarged ε (z-y) := by
    rw [box,← prod_pow,enlarged,enlarged,← prod_mul_distrib]
    exact prod_le_prod (fun i _ => sq_nonneg _) fun i _ => symmetric he (hy i)
  apply le_of_sq_le_sq _ (add_nonneg (enlarged_nn _ _) (enlarged_nn _ _))
  linarith only [prod,sq_nonneg (enlarged ε (z+y) - enlarged ε (z-y))]

private theorem enlarged_eq (ε : ℝ) (z : D → ℝ) :
    enlarged ε z = ∑ u : D → Fin 5, (∏ i, coeff ε (u i))*box (z - centre ∘ u) := by
  unfold enlarged wide
  rw [Fintype.prod_sum (κ:=fun _ => Fin 5) (fun i j => coeff ε j * bump (z i - centre j))]
  exact sum_congr rfl fun _ _ => prod_mul_distrib

theorem enlarged_mass (ε : ℝ) (a : Γ → D → ℝ) (A : Finset Γ)
    {M : ℝ} (nn : 0 ≤ M) (bound : ∀ z : D → ℝ, (∑ x ∈ A, box (a x + z)) ≤ M)
    (z : D → ℝ) :
    (∑ x ∈ A, enlarged ε (a x + z)) ≤ Real.exp (40*ε^2*Fintype.card D) * M := by
  simp_rw [enlarged_eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ u : D → Fin 5, (∏ i, coeff ε (u i))*M := by
      refine sum_le_sum fun u _ => ?_
      rw [← mul_sum]
      simp only [add_sub_assoc]
      exact mul_le_mul_of_nonneg_left (bound _) (prod_nonneg fun i _ => coeff_nn _ _)
    _ ≤ _ := by
      rw [← sum_mul, ← Fintype.prod_sum (κ:=fun _ => Fin 5)
        (fun _ : D => fun i => coeff ε i)]
      simp only [total_coeff,prod_const,card_univ]
      apply mul_le_mul_of_nonneg_right _ nn
      rw [mul_comm _ (Fintype.card D:ℝ),Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity)
        (by linarith only [Real.add_one_le_exp (40*ε^2)]) _

variable [AddCommGroup Γ]

private theorem recenter (a : Γ →+ (D → ℝ)) (G : Finset Γ)
    (full : ∀ x, (∀ i, |a x i| ≤ 2) → x ∈ G) (S : Finset Γ)
    (z : D → ℝ) {u : Γ} (hu : box (a u + z) ≠ 0) :
    ∑ x ∈ S, box (a x + z) ≤ ∑ x ∈ G, box (a x + (a u + z)) := by
  let T := S.filter fun x => box (a x + z) ≠ 0
  let e : Γ ↪ Γ := (Equiv.subRight u).toEmbedding
  have sub : T.map e ⊆ G := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    refine full _ fun i => ?_
    have left := box_bound (mem_filter.mp hx).2 i
    have right := box_bound hu i
    change |a (x-u) i| ≤ 2
    rw [map_sub,Pi.sub_apply,← add_sub_add_right_eq_sub (a x i) (a u i) (z i)]
    exact (abs_sub (a x i+z i) (a u i+z i)).trans (by
      change |a x i+z i| ≤ 1 at left
      change |a u i+z i| ≤ 1 at right
      linarith only [left,right])
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => box_nn _))
  rw [sum_map]
  have drop : ∑ x ∈ S, box (a x + z) = ∑ x ∈ T, box (a x + z) :=
    (sum_subset (filter_subset _ _) fun x hx hn => by
      by_contra ne
      exact hn (mem_filter.mpr ⟨hx,ne⟩)).symm
  rw [drop]
  refine le_of_eq (sum_congr rfl fun x _ => ?_)
  change box (a x + z) = box (a (x-u) + (a u + z))
  rw [map_sub,← add_assoc,sub_add_cancel]

/-- A maximizing centre exists, even when the discrete subgroup does
not span the whole ambient space. -/
theorem best_shift (a : Γ →+ (D → ℝ)) (G : Finset Γ)
    (full : ∀ x, (∀ i, |a x i| ≤ 2) → x ∈ G) :
    ∃ z : D → ℝ, (∀ i, |z i| ≤ 1) ∧ 0 < ∑ x ∈ G, box (a x + z) ∧
      ∀ (A : Finset Γ) (v : D → ℝ), ∑ x ∈ A, box (a x + v) ≤ ∑ x ∈ G, box (a x + z) := by
  let mass (v : D → ℝ) := ∑ x ∈ G, box (a x + v)
  have cont : Continuous mass := by
    unfold mass box
    exact continuous_finset_sum _ fun x _ =>
      continuous_finset_prod _ fun i _ => bump_cont.comp ((continuous_apply i).comp
        (continuous_const.add continuous_id))
  let C := Set.Icc (fun _ : D => (-1:ℝ)) (fun _ => (1:ℝ))
  have cp : IsCompact C := isCompact_Icc
  have inside (v : D → ℝ) : v ∈ C ↔ ∀ i, |v i| ≤ 1 := by
    exact ⟨fun h i => abs_le.mpr ⟨h.1 i,h.2 i⟩,fun h =>
      ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩⟩
  have zero : (0 : D → ℝ) ∈ C := (inside _).mpr (by simp)
  obtain ⟨z,hz,maxi⟩ := cp.exists_isMaxOn ⟨0,zero⟩ cont.continuousOn
  have pos : 0 < mass z := by
    refine lt_of_lt_of_le ?_ (maxi zero)
    have mem : (0:Γ) ∈ G := full _ (by simp)
    have low := single_le_sum (f:=fun x => box (a x + 0)) (fun x _ => box_nn _) mem
    exact lt_of_lt_of_le (by simp [box,bump_zero]) low
  refine ⟨z,(inside _).mp hz,pos,?_⟩
  intro A v
  by_cases ex : ∃ x ∈ A, box (a x + v) ≠ 0
  · obtain ⟨x,_,ne⟩ := ex
    exact (recenter a G full A v ne).trans (maxi ((inside _).mpr (box_bound ne)))
  push_neg at ex
  rw [sum_eq_zero ex]
  exact pos.le

end
end MatrixCompletion.Nonadaptive.FrWeight
