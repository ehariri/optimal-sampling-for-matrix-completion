import MatrixCompletion.RectFamily

/-! # Locating the hidden rectangles under a prescribed sampling law

Permuting the two axes preserves the family of incoherent inputs. Averaging
over cyclic shifts then keeps the total probability of all designated sets
at most their uniform-sampling area bound.
-/

namespace MatrixCompletion.Leverage
noncomputable section
open Finset Minimax

variable {n m r : ℕ}

private theorem permuted_gram {d : ℕ} (U : Mat d r) (h : U.transpose * U = 1)
    (σ : Equiv.Perm (Fin d)) :
    (U.submatrix σ id).transpose * (U.submatrix σ id) = 1 := by
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, h, Matrix.submatrix_id_id]

/-- Move both the entries of the inputs and the hiding sets by the same
row and column permutations. The frames retain their original leverages
up to reordering. -/
private def permuted (F : HiddenFamily n m r 1)
    (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) : HiddenFamily n m r 1 := by
  let f := (σ.prodCongr τ).toEmbedding
  refine ⟨⟨F.k,fun i => (F.cells i).map f,F.states,F.count,F.inhabited,
    fun b => (F.matrix b).submatrix σ.symm τ.symm,F.flip,?_,?_,?_⟩,?_,?_,F.many⟩
  · intro i b eq
    apply F.ne i b
    ext x y
    simpa using congrFun (congrFun eq (σ x)) (τ y)
  · rintro i b ⟨x,y⟩ out
    apply F.same i b (σ.symm x, τ.symm y)
    intro h
    apply out
    refine mem_map.mpr ⟨_,h,?_⟩
    exact (σ.prodCongr τ).apply_symm_apply (x,y)
  · intro i j ne
    exact (Finset.disjoint_map f).mpr (F.disj i j ne)
  · intro b
    obtain ⟨S,hi,unit⟩ := F.admissible b
    have recn : (F.matrix b).submatrix σ.symm τ.symm =
        S.U.submatrix σ.symm id * Matrix.diagonal S.σ * (S.V.submatrix τ.symm id).transpose := by
      conv_lhs => rw [S.reconstruct]
      rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
        Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id,
        Matrix.transpose_submatrix]
    exact ⟨⟨_,_,S.σ,permuted_gram _ S.orthU σ.symm,permuted_gram _ S.orthV τ.symm,
      S.positive,recn⟩,⟨fun i => hi.1 (σ.symm i),fun i => hi.2 (τ.symm i)⟩,unit⟩
  · intro i
    rw [card_map]
    exact F.size i

open scoped Fin.CommRing in
/-- For any entry weights of total mass one, some row and column shift
puts at most the uniform area bound on the average designated mass. -/
theorem permute_family (hr : 0 < r) (hrn : r ≤ n) (hrm : r ≤ m)
    (F : HiddenFamily n m r 1) (p : Entry n m → ℝ) (hp : ∑ e, p e = 1) :
    ∃ G : HiddenFamily n m r 1, (∑ i, ∑ e ∈ G.cells i, p e) ≤
      (G.k : ℝ) * (4 / ((r : ℝ) * (max n m : ℕ))) := by
  haveI : NeZero n := ⟨(hr.trans_le hrn).ne'⟩
  haveI : NeZero m := ⟨(hr.trans_le hrm).ne'⟩
  let mass (t : Entry n m) := ∑ i, ∑ e ∈ F.cells i, p (t + e)
  have total : ∑ t, mass t = ∑ i, ((F.cells i).card : ℝ) := by
    unfold mass
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    have one (e : Entry n m) : ∑ t, p (t + e) = 1 :=
      (Equiv.sum_comp (Equiv.addRight e) p).trans hp
    simp [one]
  let target := (F.k : ℝ) * (4 / ((r : ℝ) * (max n m : ℕ)))
  have avg : ∑ t, mass t ≤ ∑ _t : Entry n m, target := by
    rw [total]
    have small : (r : ℝ) ≤ (min n m : ℕ) := by exact_mod_cast le_min hrn hrm
    calc
      _ ≤ ∑ _i : Fin F.k, 4 * (min n m : ℕ) / (r : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        simpa only [one_mul,min_eq_left small] using F.size i
      _ = _ := by
        have pos : 0 < max n m := by omega
        rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin,
          show Fintype.card (Entry n m) = n*m by simp [Entry],
          ← min_mul_max n m, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
        unfold target
        field_simp
  obtain ⟨t,_,ht⟩ := exists_le_of_sum_le univ_nonempty avg
  refine ⟨permuted F (Equiv.addLeft t.1) (Equiv.addLeft t.2),?_⟩
  change (∑ i, ∑ e ∈ (F.cells i).map
    ((Equiv.addLeft t.1).prodCongr (Equiv.addLeft t.2)).toEmbedding, p e) ≤ target
  simp_rw [sum_map]
  exact ht

end
end MatrixCompletion.Leverage
