import MatrixCompletion.FrBlockBase
import MatrixCompletion.FixFamily

/-!
# Combining independent rank-one grids

Disjointness makes the union of the rank-one frames orthonormal and leaves
at most one nonzero coordinate per frame row. The resulting sum therefore
has exact rank r and satisfies the required incoherence bounds.
-/

namespace MatrixCompletion.Nonadaptive.FrBlock
noncomputable section
open Finset Classical Matrix

variable {n m r a b L : ℕ} {α : ℝ} (S : FrBlock n r a) (T : FrBlock m r b)

private def pack (V : Fin r → Mat n 1) : Mat n r :=
  fun i j => V j i 0

private theorem pack_frame (V : Fin r → Mat n 1)
    (gram : ∀ i, (V i).transpose * V i = 1)
    (support : ∀ i j, j ∉ S.sets i → V i j 0 = 0)
    (le : ∀ i j, (V i j 0)^2 ≤ α*r/n) (ha : 0 ≤ α) :
    (pack V).transpose * pack V = 1 ∧
    ∀ j, (∑ i, (pack V j i)^2) ≤ α*r/n := by
  constructor
  · ext i j
    by_cases eq : i = j
    · subst j
      simpa only [pack,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq]
        using congrFun (congrFun (gram i) 0) 0
    rw [Matrix.mul_apply,Matrix.one_apply_ne eq]
    apply sum_eq_zero
    intro k _
    change V i k 0 * V j k 0 = 0
    by_cases h : k ∈ S.sets i
    · rw [support j k (fun h' => disjoint_left.mp (S.disj i j eq) h h'),mul_zero]
    rw [support i k h,zero_mul]
  · intro j
    by_cases active : ∃ i, j ∈ S.sets i
    · obtain ⟨i,hi⟩ := active
      rw [sum_eq_single i]
      · exact le i j
      · intro l _ ne
        have h : j ∉ S.sets l := fun h => disjoint_left.mp (S.disj l i ne) h hi
        simp [pack,support l j h]
      · simp
    push_neg at active
    simp only [pack, fun i => support i j (active i), ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sum_const_zero]
    positivity

private theorem one_ne (U : Mat n 1) (h : U.transpose * U = 1) : ∃ i, U i 0 ≠ 0 := by
  by_contra! hz
  have e := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply,hz] at e

/-- Rank-one targets in disjoint rectangles admit a common rank-r SVD. -/
theorem combine (X : Fin r → Mat n m) (ha : 0 ≤ α)
    (supp : ∀ i j l, j ∉ S.sets i ∨ l ∉ T.sets i → X i j l = 0)
    (adm : ∀ i, ∃ D : CompactSVD (X i) 1, Incoherent D (α*r)) :
    ∃ D : CompactSVD (∑ i, X i) r, Incoherent D α := by
  choose D inc using adm
  let U (i) := (D i).U
  let V (i) := (D i).V
  let s (i) := (D i).σ 0
  have eq (i j l) : X i j l = U i j 0 * s i * V i l 0 := by
    have h := congrFun (congrFun (D i).reconstruct j) l
    simpa only [U,V,s,Matrix.mul_apply,Fin.sum_univ_one,Matrix.diagonal_apply,
      if_true,Matrix.transpose_apply] using h
  have left : ∀ i j, j ∉ S.sets i → U i j 0 = 0 := by
    intro i j hj
    obtain ⟨l,hl⟩ := one_ne (V i) (D i).orthV
    have h := (eq i j l).symm.trans (supp i j l (.inl hj))
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hl)).resolve_right
      ((D i).positive 0).ne'
  have right : ∀ i l, l ∉ T.sets i → V i l 0 = 0 := by
    intro i l hl
    obtain ⟨j,hj⟩ := one_ne (U i) (D i).orthU
    exact (mul_eq_zero.mp ((eq i j l).symm.trans (supp i j l (.inr hl)))).resolve_left
      (mul_ne_zero hj ((D i).positive 0).ne')
  obtain ⟨gu,lu⟩ := S.pack_frame U (fun i => (D i).orthU) left
    (fun i j => by simpa only [Fin.sum_univ_one,Nat.cast_one,mul_one] using (inc i).1 j) ha
  obtain ⟨gv,lv⟩ := T.pack_frame V (fun i => (D i).orthV) right
    (fun i j => by simpa only [Fin.sum_univ_one,Nat.cast_one,mul_one] using (inc i).2 j) ha
  refine ⟨⟨pack U,pack V,s,gu,gv,fun i => (D i).positive 0,?_⟩,lu,lv⟩
  ext j l
  rw [Matrix.sum_apply,Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal]
  exact eq i j l

end
end MatrixCompletion.Nonadaptive.FrBlock
