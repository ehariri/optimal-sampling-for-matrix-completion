import MatrixCompletion.FrProjectBase

/-! # Finite multiplicative enlargements for the scale test -/
namespace MatrixCompletion.Nonadaptive.Projective
noncomputable section
open Classical Finset Filter Topology

private theorem slow_growth {f : ℕ → ℕ} (k M : ℕ) (lo : 0 < f 1)
    (hi : ∀ n, f n ≤ M*n^k) : ∃ n : ℕ, 0 < n ∧ f (n+1) ≤ 2 * f n := by
  by_contra! fast
  have growth (n : ℕ) : 0 < n → 2^n ≤ 2*f n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro _
      by_cases h : 0 < n
      · rw [pow_succ]
        exact Nat.mul_comm (2^n) 2 ▸ Nat.mul_le_mul_left 2 ((ih h).trans (fast _ h).le)
      · have : n = 0 := by omega
        rw [this]
        simpa using Nat.mul_le_mul_left 2 lo
  have tend : Tendsto (fun n : ℕ => (2 * (M:ℝ)) * ((n:ℝ)^k / 2^n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt k
      (show (1:ℝ) < 2 by norm_num)).const_mul (2 * (M:ℝ))
  obtain ⟨n,hn,hlt⟩ := ((eventually_gt_atTop 0).and
    (tend.eventually (gt_mem_nhds zero_lt_one))).exists
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hlt
  have h := (growth n hn).trans (Nat.mul_le_mul_left 2 (hi n))
  rw [← mul_assoc] at h
  exact hlt.not_ge (by exact_mod_cast h)

/-- Finite sets of translations in an infinite commutative group enlarge
suitable arbitrarily large subsets by a factor of at most two. -/
@[to_additive small_add_box /-- Additive enlargement of an arbitrarily large subset. -/]
theorem small_box {G : Type} [CommGroup G] [Infinite G] (C : Finset G) (N : ℕ) :
    ∃ E A : Finset G, N < E.card ∧ A.card ≤ 2 * E.card ∧
      ∀ c ∈ C, ∀ e ∈ E, c * e ∈ A := by
  obtain ⟨S,hs⟩ := Infinite.exists_subset_card_eq G (N+1)
  let make (n : ℕ) (p : G × (↥C → Fin n)) : G := p.1 * ∏ i, i.val ^ (p.2 i).val
  let box (n : ℕ) := (S ×ˢ univ).image (make n)
  have lower (n : ℕ) (hn : 0 < n) : N < (box n).card := by
    have inc : S ⊆ box n := by
      intro e he
      refine mem_image.mpr ⟨(e,fun _ => ⟨0,hn⟩),mem_product.mpr ⟨he,mem_univ _⟩,?_⟩
      simp [make]
    simpa only [hs] using card_le_card inc
  have upper (n : ℕ) : (box n).card ≤ S.card * n^C.card := by
    refine card_image_le.trans ?_
    simp [card_product]
  obtain ⟨n,hn,h⟩ := slow_growth C.card S.card
    ((Nat.zero_le N).trans_lt (lower 1 Nat.one_pos)) upper
  refine ⟨box n,box (n+1),lower _ hn,h,?_⟩
  intro c hc e he
  obtain ⟨⟨s,v⟩,hv,rfl⟩ := mem_image.mp he
  let j : ↥C := ⟨c,hc⟩
  let w : ↥C → Fin (n+1) := fun i => ⟨(v i).val + (if i = j then 1 else 0),
    by have hi := (v i).isLt; split <;> omega⟩
  refine mem_image.mpr ⟨(s,w),mem_product.mpr ⟨(mem_product.mp hv).1,mem_univ _⟩,?_⟩
  simp only [make,w,pow_add,prod_mul_distrib]
  have key : (∏ i : ↥C, i.val ^ (if i = j then 1 else 0 : ℕ)) = c := by
    simp only [pow_ite, pow_one, pow_zero,prod_ite_eq',mem_univ,if_true]
    rfl
  rw [key]
  ac_rfl

theorem real_box (C : Finset ℝ) (N : ℕ) :
    ∃ E A : Finset ℝ, N < E.card ∧ A.card ≤ 2 * E.card ∧ (∀ e ∈ E, e ≠ 0) ∧
      ∀ c ∈ C, c ≠ 0 → ∀ e ∈ E, c * e ∈ A := by
  let u (x : ℝ) := if h : x ≠ 0 then Units.mk0 x h else 1
  letI : Infinite ℝˣ := Infinite.of_injective (fun n : ℕ => u (n+1)) (by
    intro i j h
    have h' := congrArg Units.val h
    simpa [u, show (i:ℝ)+1 ≠ 0 by positivity,show (j:ℝ)+1 ≠ 0 by positivity] using h')
  obtain ⟨E,A,he,ha,h⟩ := small_box (C.image u) N
  refine ⟨E.image Units.val,A.image Units.val,?_,?_,?_,?_⟩
  · rwa [card_image_of_injective _ Units.val_injective]
  · rwa [card_image_of_injective _ Units.val_injective,card_image_of_injective _ Units.val_injective]
  · intro e he
    obtain ⟨v,_,rfl⟩ := mem_image.mp he
    exact v.ne_zero
  · intro c hc nc e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    simpa [u,nc] using mem_image_of_mem Units.val (h _ (mem_image_of_mem u hc) _ hv)
end
end MatrixCompletion.Nonadaptive.Projective
