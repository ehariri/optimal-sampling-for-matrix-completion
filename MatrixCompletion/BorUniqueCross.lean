import MatrixCompletion.BorUnique
import MatrixCompletion.BorShort
import MatrixCompletion.NACross

/-! # Borel recovery from a fixed number of observations

Choose r distinct rows and r distinct columns uniformly before observing
the matrix. At least one pair of choices spans both singular frames.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Module
open scoped Matrix

variable {n m r d : ℕ}

private theorem basis_rows (U : Mat n r) (gram : U.transpose * U = 1) :
    ∃ x : Fin r ↪ Fin n, Submodule.span ℝ (Set.range (fun i => U (x i))) = ⊤ := by
  have span : Submodule.span ℝ (Set.range U) = ⊤ := by
    apply top_unique
    intro v _
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    refine ⟨U *ᵥ v,?_⟩
    have h : U.transpose *ᵥ U *ᵥ v = v := by
      rw [Matrix.mulVec_mulVec,gram,Matrix.one_mulVec]
    rw [Matrix.mulVec_transpose] at h
    funext i
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.vecMul,dotProduct]
      using congrFun h i
  obtain ⟨T,sub,ts,li⟩ := exists_linearIndependent ℝ (Set.range U)
  haveI : Fintype T := ((Set.finite_range U).subset sub).fintype
  have size : Fintype.card T = r := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp li,Subtype.range_coe,Set.finrank,
      ts,span,finrank_top,finrank_pi,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq size).symm
  choose a ha using fun j : Fin r => sub (e j).property
  have inj : Function.Injective a := by
    intro i j h
    exact e.injective (Subtype.ext ((ha i).symm.trans ((congrArg U h).trans (ha j))))
  refine ⟨⟨a,inj⟩,?_⟩
  have eq : Set.range (fun i => U (a i)) = T := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      change U (a i) ∈ T
      rw [ha]
      exact (e i).property
    · intro hy
      obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
      exact ⟨i,(ha i).trans (congrArg Subtype.val hi)⟩
  exact (congrArg (Submodule.span ℝ) eq).trans (ts.trans span)

/-- The intersection of these two sets of lines has exactly r² entries. -/
theorem cross_embedding_card (x : Fin r ↪ Fin n) (y : Fin r ↪ Fin m) :
    (crossMask x y).card = r*(n+m-r) := by
  have h := card_union_add_card_inter ((univ.image x) ×ˢ (univ : Finset (Fin m)))
    ((univ : Finset (Fin n)) ×ˢ (univ.image y))
  rw [product_inter_product,inter_univ,univ_inter] at h
  simp only [card_product,card_image_of_injective _ x.injective,
    card_image_of_injective _ y.injective,card_univ,Fintype.card_fin] at h
  unfold crossMask
  rw [Nat.mul_sub,Nat.mul_add,mul_comm r n]
  omega

private abbrev Draw (n m r : ℕ) := (Fin r ↪ Fin n) × (Fin r ↪ Fin m)

private theorem cross_count (hmn : m ≤ n) :
    (Fintype.card (Draw n m r) : ℝ) ≤ Real.exp ((r:ℝ)*n) := by
  have emb (a : ℕ) : Fintype.card (Fin r ↪ Fin a) ≤ a^r := by
    simpa using Fintype.card_le_of_injective
      (fun v : Fin r ↪ Fin a => (v : Fin r → Fin a)) (by
        intro x y h
        exact Function.Embedding.ext (congrFun h))
  have dim : (n:ℝ) ≤ Real.exp (n/2) := by
    rw [show (n:ℝ)/2 = 1 + (n/2 - 1) by ring, Real.exp_add]
    have h : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    have h' : (n:ℝ)/2 ≤ Real.exp (n/2 - 1) := by
      linarith only [Real.add_one_le_exp (n/2 - 1)]
    exact le_trans (by linarith : (n:ℝ) ≤ 2 * (n/2)) (mul_le_mul h h' (by positivity)
      (Real.exp_pos _).le)
  have pair : (n:ℝ) * m ≤ Real.exp n := by
    refine (mul_le_mul dim ((Nat.cast_le.mpr hmn).trans dim) (by positivity)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,add_halves]
  rw [Fintype.card_prod,Real.exp_nat_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) pair r)
  rw [mul_pow]
  exact_mod_cast Nat.mul_le_mul (emb n) (emb m)

/-- A uniform pair of ordered row and column subsets attains a positive
success probability at size r(n + m − r), with a Borel kernel. -/
theorem bor_cross_fixed (hrm : r ≤ m) (hmn : m ≤ n) :
    BorFixed n m r (r*(n+m-r)) (Real.exp (-(r:ℝ)*n)) := by
  obtain ⟨x₀⟩ : Nonempty (Fin r ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hrm.trans hmn)
  obtain ⟨y₀⟩ : Nonempty (Fin r ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hrm)
  haveI : Nonempty (Draw n m r) := ⟨(x₀,y₀)⟩
  let N := (Fintype.card (Draw n m r) : ℝ)
  have pos : 0 < N := by unfold N; positivity
  have room : r*(n+m-r) ≤ n*m := by
    rw [← cross_embedding_card x₀ y₀]
    simpa [Entry] using card_le_univ (crossMask x₀ y₀)
  have scale : Real.exp (-(r:ℝ)*n) ≤ N⁻¹ := by
    rw [neg_mul,Real.exp_neg]
    exact inv_anti₀ pos (cross_count hmn)
  obtain ⟨A,good⟩ := bor_unique n m r
  let f (p : Draw n m r) := crossMask p.1 p.2
  refine BorShort.fixed ?_ room
  intro z _
  refine ⟨Draw n m r,inferInstance,f,fun _ => N⁻¹,fun _ => by positivity,
    ?_,fun t => A (f t),?_⟩
  · rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ pos.ne'
  intro X S _
  obtain ⟨x,hx⟩ := basis_rows S.U S.orthU
  obtain ⟨y,hy⟩ := basis_rows S.V S.orthV
  have uniq : SameRankUnique r (f (x,y)) X :=
    cross_recovery S x y hx hy
      (fun i j => mem_union_left _ (mem_product.mpr ⟨mem_image_of_mem _ (mem_univ i),mem_univ j⟩))
      (fun i j => mem_union_right _ (mem_product.mpr ⟨mem_univ i,mem_image_of_mem _ (mem_univ j)⟩))
  simp only [f,cross_embedding_card,le_refl,if_true]
  refine le_trans ?_ (single_le_sum (fun t _ =>
    mul_nonneg (inv_nonneg.mpr pos.le) ((A (f t)).nonneg (f t) X)) (mem_univ (x,y)))
  rw [good _ X S uniq,mul_one]
  exact scale

/-- This cross bounds the first positive fixed size even when no
measurability assumption is imposed on the decoder. -/
theorem bor_cross_degree (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : FirstPositive n m r d) : d ≤ r*(n+m-r) :=
  hd.2 ⟨_,sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))),
    sub_lt_self _ (Real.exp_pos _),(bor_cross_fixed hrm hmn).feasible⟩

theorem bor_cross_first (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : BorFirst n m r d) : d ≤ r*(n+m-r) :=
  hd.2 ⟨_,Real.exp_pos _,Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)),bor_cross_fixed hrm hmn⟩

/-- The exact cross count has both the ambient and the linear upper bound. -/
theorem bor_cross_size (hrm : r ≤ m) (hmn : m ≤ n) :
    r*(n+m-r) ≤ min (n*m) (2*(n*r)) := by
  have add : n+m-r = n+(m-r) := by omega
  rw [add,Nat.mul_add]
  refine le_min ?_ ?_
  · have cmp := Nat.mul_le_mul_right (m-r) (hrm.trans hmn)
    rw [Nat.mul_sub n m r] at cmp
    have rem := Nat.mul_le_mul_left n hrm
    rw [mul_comm r n]
    omega
  · have cmp := Nat.mul_le_mul_left r ((Nat.sub_le m r).trans hmn)
    rw [mul_comm n r]
    omega

theorem bor_cross_bound (hrm : r ≤ m) (hmn : m ≤ n)
    (hd : FirstPositive n m r d) : d ≤ min (n*m) (2*(n*r)) :=
  (bor_cross_degree hrm hmn hd).trans (bor_cross_size hrm hmn)

end
end MatrixCompletion.Nonadaptive
