import MatrixCompletion.NAGeometry

/-! # Choosing a group with many lightly observed row blocks -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset

variable {n m r : ℕ}

private theorem cheap_group {g h k a : ℕ} (hg : 0 < g) (many : n ≤ 4*k)
    (shape : (Fin g × Fin h) ≃ Fin k) (cost : Fin k → ℕ) (total : ∑ i, cost i ≤ a) :
    ∃ i : Fin g, ∑ j, n * cost (shape (i,j)) ≤ 4*h*a := by
  haveI : NeZero g := ⟨hg.ne'⟩
  have eq : g*h = k := by simpa using Fintype.card_congr shape
  have avg : (∑ i : Fin g, ∑ j, n * cost (shape (i,j))) ≤ ∑ _i : Fin g, 4*h*a := by
    rw [← Fintype.sum_prod_type (fun x => n * cost (shape x)),
      Equiv.sum_comp shape (fun x => n * cost x), ← mul_sum, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul]
    refine (Nat.mul_le_mul many total).trans (le_of_eq ?_)
    rw [← eq]
    ring
  obtain ⟨i,_,small⟩ := exists_le_of_sum_le univ_nonempty avg
  exact ⟨i,small⟩

private theorem cheap_half {h a : ℕ} (cost : Fin h → ℕ)
    (small : ∑ j, cost j ≤ 4*h*a) :
    h ≤ 2 * (univ.filter (fun j => cost j ≤ 8*a)).card := by
  let bad := univ.filter (fun j => ¬ cost j ≤ 8*a)
  have bound : bad.card * (8*a + 1) ≤ 4*h*a := by
    calc
      _ = ∑ _j ∈ bad, (8*a + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ bad, cost j := by
        apply sum_le_sum
        exact fun _ hx => Nat.succ_le_of_lt (lt_of_not_ge (mem_filter.mp hx).2)
      _ ≤ _ := (sum_le_sum_of_subset (subset_univ bad)).trans small
  have half : 2 * bad.card ≤ h := by
    by_contra! hlt
    nlinarith only [bound, Nat.mul_le_mul_right a hlt.le, hlt, Nat.zero_le h]
  have parts := filter_card_add_filter_neg_card_eq_card (s:=univ) (fun j => cost j ≤ 8*a)
  rw [card_univ,Fintype.card_fin] at parts
  unfold bad at half
  omega

/-- One group contains enough inexpensive signs to expose at least r/8
disjoint column blocks. The last exposure still has half the columns available. -/
theorem Geometry.cheap_signs (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (F : Geometry n m r) (Ω : Sample n m) :
    ∃ J : Finset (Fin F.k), 1 ≤ J.card ∧ r ≤ 8*J.card ∧
      2*(J.card * ⌈(m:ℝ)/r⌉₊) ≤ m+2 ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (F.cols i) (F.cols j)) ∧
      ∀ i ∈ J, ((observed Ω (F.rows i)).card:ℝ) ≤ 8*Ω.card/(n:ℝ) := by
  have rp : 0 < r := by omega
  have np : 0 < n := by omega
  let cost i := (observed Ω (F.rows i)).card
  obtain ⟨a,small⟩ := cheap_group (Nat.div_pos (hrm.trans hmn) rp) F.many F.shape
    cost (F.observed_sum Ω)
  have half := cheap_half (fun j => n * cost (F.shape (a,j))) small
  dsimp only at half
  let H := max 1 (r/4)
  have enough : H ≤ (univ.filter (fun j => n * cost (F.shape (a,j)) ≤ 8*Ω.card)).card := by
    unfold H
    omega
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq enough
  let f : Fin ((r+1)/2) ↪ Fin F.k :=
    ⟨fun j => F.shape (a,j), fun _ _ eq => congrArg Prod.snd (F.shape.injective eq)⟩
  refine ⟨T.map f,?_,?_,?_,?_,?_⟩
  · rw [card_map,card]
    exact le_max_left _ _
  · rw [card_map,card]
    unfold H
    omega
  · rw [card_map,card]
    by_cases large : 4 ≤ r
    · have wh : (⌈(m:ℝ)/r⌉₊:ℝ) ≤ 2*((m:ℝ)/r) := by
        have one : 1 ≤ (m:ℝ)/r :=
          (one_le_div (by positivity)).mpr (by exact_mod_cast hrm)
        linarith only [one,Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/r)]
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at wh
      have aux : ⌈(m:ℝ)/r⌉₊ * r ≤ 2*m := by exact_mod_cast wh
      have hs : 4*H ≤ r := by unfold H; omega
      nlinarith only [aux,Nat.mul_le_mul_left ⌈(m:ℝ)/r⌉₊ hs]
    · have wh := Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/r)
      have half : (m:ℝ)/r ≤ (m:ℝ)/2 := div_le_div_of_nonneg_left (by positivity)
        (by norm_num) (by exact_mod_cast hr)
      rw [show H = 1 by unfold H; omega,one_mul]
      exact_mod_cast (show 2*(⌈(m:ℝ)/r⌉₊:ℝ) ≤ m+2 by linarith only [wh,half])
  · intro i hi j hj ne
    obtain ⟨u,_,rfl⟩ := mem_map.mp hi
    obtain ⟨v,_,rfl⟩ := mem_map.mp hj
    exact F.colDisj a u v (fun eq => ne (congrArg f eq))
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hi
    apply (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr
    rw [mul_comm]
    exact_mod_cast (mem_filter.mp (sub hu)).2

end
end MatrixCompletion.Nonadaptive
