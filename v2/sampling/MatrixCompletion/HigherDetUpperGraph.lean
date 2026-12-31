import MatrixCompletion.HigherDetUpperDraw

/-! # A graph detecting both large and high-leverage empty rectangles -/
namespace MatrixCompletion.Nonadaptive.HigherDet
noncomputable section
open Finset Classical Leverage
variable {n m p k : ℕ} {u : Fin n → ℝ} {v : Fin m → ℝ}

def heavy (u : Fin n → ℝ) := univ.filter (fun A : Finset (Fin n) => 1/4 ≤ ∑ i ∈ A, u i)

theorem heavy_card (u : Fin n → ℝ) : ((heavy u).card:ℝ) ≤ Real.exp n := by
  have size : (heavy u).card ≤ 2^n := by simpa [Fintype.card_finset] using card_le_univ (heavy u)
  calc
    _ ≤ (2:ℝ)^n := by exact_mod_cast size
    _ ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num)
      (by linarith only [Real.add_one_le_exp 1]) _
    _ = _ := by rw [← Real.exp_nat_mul,mul_one]

theorem mass_graph (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (su : ∑ i, u i = 2) (sv : ∑ j, v j = 2)
    (hk : (n:ℝ)+m < k*(1/64:ℝ)) :
    ∃ H : Sample n m, H.card ≤ k ∧ ∀ A ∈ heavy u, ∀ B ∈ heavy v,
      ¬ Disjoint H (A ×ˢ B) := by
  refine finite_hit _ _ (fun i => u i / 2) (fun j => v j / 2)
    (fun i => div_nonneg (hu i) (by norm_num)) (fun j => div_nonneg (hv j) (by norm_num))
    (by rw [← sum_div,su]; norm_num) (by rw [← sum_div,sv]; norm_num)
    (heavy_card u) (heavy_card v) ?_ hk
  intro A ha B hb
  rw [← sum_div,← sum_div]
  have x : 1/4 ≤ ∑ i ∈ A, u i := (mem_filter.mp ha).2
  have y : 1/4 ≤ ∑ j ∈ B, v j := (mem_filter.mp hb).2
  nlinarith only [x,y]

theorem size_graph (hn : 0 < n) (hp : 0 < p)
    (hv : ∀ j, 0 ≤ v j) (sv : ∑ j, v j = 2)
    (hk : (p:ℝ)*logFactor n p+m < k*((p:ℝ)/n/8)) :
    ∃ H : Sample n m, H.card ≤ k ∧ ∀ A : Finset (Fin n), p ≤ A.card →
      ∀ B ∈ heavy v, ¬ Disjoint H (A ×ˢ B) := by
  let X := (univ : Finset (Fin n)).powersetCard p
  let a : Fin n → ℝ := fun _ => 1/n
  let b : Fin m → ℝ := fun j => v j/2
  have mass : ∀ A ∈ X, ∀ B ∈ heavy v,
      (p:ℝ)/n/8 ≤ (∑ i ∈ A, a i)*(∑ j ∈ B, b j) := by
    intro A ha B hb
    have y : 1/4 ≤ ∑ j ∈ B, v j := (mem_filter.mp hb).2
    unfold a b
    rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp ha).2,← sum_div,← mul_div_assoc (p:ℝ),mul_one]
    linarith only [mul_le_mul_of_nonneg_left y (show 0 ≤ (p:ℝ)/n by positivity)]
  have ax : (X.card:ℝ) ≤ Real.exp (p*logFactor n p) := by
    simpa [X,card_powersetCard] using binomial_bound hn hp
  have sa : ∑ i, a i = 1 := by simp [a,hn.ne']
  obtain ⟨H,c,ok⟩ := finite_hit X (heavy v) a b
    (fun _ => by unfold a; positivity) (fun j => div_nonneg (hv j) (by norm_num))
    sa (by unfold b; rw [← sum_div,sv]; norm_num) ax (heavy_card v) mass hk
  refine ⟨H,c,fun A ha B hb miss => ?_⟩
  obtain ⟨D,sub,card⟩ := exists_subset_card_eq ha
  exact ok D (mem_powersetCard.mpr ⟨subset_univ _,card⟩) B hb
    (miss.mono_right (product_subset_product sub (Subset.refl _)))

structure HitGraph (u : Fin n → ℝ) (v : Fin m → ℝ) (p : ℕ) (H : Sample n m) : Prop where
  mass : ∀ A ∈ heavy u, ∀ B ∈ heavy v, ¬ Disjoint H (A ×ˢ B)
  rows : ∀ A : Finset (Fin n), p ≤ A.card → ∀ B ∈ heavy v, ¬ Disjoint H (A ×ˢ B)
  cols : ∀ B : Finset (Fin m), p ≤ B.card → ∀ A ∈ heavy u, ¬ Disjoint H (A ×ˢ B)

def graphRate (n m p : ℕ) := (n:ℝ)*m/p + n * logFactor n p

theorem graphRate_ge (n m p : ℕ) : (n:ℝ) ≤ graphRate n m p := by
  unfold graphRate logFactor
  exact le_add_of_nonneg_of_le (by positivity)
    (le_mul_of_one_le_right (by positivity) (by simp))

private theorem draw_count (hn : 0 < n) (hp : 0 < p)
    (hk : 256 * graphRate n m p ≤ k) :
    (p:ℝ)*logFactor n p+m < k*((p:ℝ)/n/8) := by
  have pos : 0 < graphRate n m p :=
    lt_of_lt_of_le (by positivity) (graphRate_ge _ _ _)
  have eq : (p:ℝ)*logFactor n p+m = (8 * graphRate n m p) * ((p:ℝ)/n/8) := by
    unfold graphRate
    field_simp
    ring
  rw [eq]
  exact mul_lt_mul_of_pos_right (by linarith only [pos,hk]) (by positivity)

/-- A union of three masks hits all required rectangles. The construction
is independent of the target once the two score vectors are fixed. -/
theorem hit_graph (hm : 0 < m) (hmn : m ≤ n) (hp : 0 < p)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (su : ∑ i, u i = 2) (sv : ∑ j, v j = 2) :
    ∃ H : Sample n m, (H.card:ℝ) ≤ 771 * graphRate n m p ∧ HitGraph u v p H := by
  have hn := hm.trans_le hmn
  let k := ⌈256 * graphRate n m p⌉₊
  have hk : 256 * graphRate n m p ≤ k := Nat.le_ceil _
  have mn : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ge := graphRate_ge n m p
  have cmp : graphRate m n p ≤ graphRate n m p := by
    unfold graphRate logFactor
    rw [mul_comm (m:ℝ) n]
    apply add_le_add le_rfl
    have lg := Real.log_le_log (by positivity : 0 < (m:ℝ)/p)
      (div_le_div_of_nonneg_right mn (by positivity))
    exact mul_le_mul mn (add_le_add le_rfl (max_le_max le_rfl lg))
      (by positivity) (by positivity)
  obtain ⟨A,ac,am⟩ := mass_graph (k := k) hu hv su sv (by linarith only [hk,mn,ge,n1])
  obtain ⟨B,bc,bm⟩ := size_graph hn hp hv sv (draw_count hn hp hk)
  obtain ⟨C,cc,cm⟩ := size_graph hm hp hu su (draw_count hm hp
    ((mul_le_mul_of_nonneg_left cmp (by norm_num : (0:ℝ) ≤ 256)).trans hk))
  let R := C.image Prod.swap
  let H := (A ∪ B) ∪ R
  refine ⟨H,?_,?_,?_,?_⟩
  · have cr : R.card ≤ C.card := card_image_le
    have bound : H.card ≤ 3*k := by
      have := card_union_le A B
      have hl : H.card ≤ (A ∪ B).card + R.card := card_union_le _ _
      omega
    have lim : (k:ℝ) < 256 * graphRate n m p + 1 :=
      Nat.ceil_lt_add_one (by linarith only [ge,n1])
    linarith only [show (H.card:ℝ) ≤ 3*k by exact_mod_cast bound,lim,ge,n1]
  · exact fun X hx Y hy h => am X hx Y hy
      (h.mono_left (subset_union_left.trans subset_union_left))
  · exact fun X hx Y hy h => bm X hx Y hy
      (h.mono_left (subset_union_right.trans subset_union_left))
  · intro Y hy X hx miss
    apply cm Y hy X hx
    refine disjoint_left.mpr fun e he he' => ?_
    have h1 := mem_product.mp he'
    exact disjoint_left.mp miss (mem_union_right _ (mem_image_of_mem Prod.swap he))
      (mem_product.mpr ⟨h1.2,h1.1⟩)

end
end MatrixCompletion.Nonadaptive.HigherDet
