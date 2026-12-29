import MatrixCompletion.LevModel
import MatrixCompletion.RectLower

/-! # A flat family hiding the sign of every row -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax

variable {n m r : ℕ}

private def flipRow (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  let f (b : Fin n → Bool) (j : Fin n) := if j = i then !(b j) else b j
  have inv : Function.Involutive f := by
    intro b
    funext j
    by_cases h : j=i <;> simp [f,h]
  ⟨f,f,inv,inv⟩

/-- For any positive rank there are indistinguishable pairs for each omitted row.
All leverage vectors coincide and all the nonzero singular values equal one. -/
theorem row_family (hr : 0 < r) (hrn : r ≤ n) (hrm : r ≤ m) :
    ∃ F : PairedInputs n m,
      (∃ e : Fin F.k ≃ Fin n, ∀ i, F.cells i = ({e i} : Finset (Fin n)) ×ˢ univ) ∧
      ∀ b, ∃ S : CompactSVD (F.matrix b) r, scores S = flat n m r ∧ ∀ j, S.σ j = 1 := by
  obtain ⟨G⟩ := rectangular_family hr hrn hrm (le_refl (1:ℝ))
  obtain ⟨a⟩ := G.inhabited
  obtain ⟨S,hi,_⟩ := G.admissible a
  have hn := hr.trans_le hrn
  have hm := hr.trans_le hrm
  have flatS := scores_flat S hn hm hi
  let U (b : Fin n → Bool) : Mat n r := fun i j => if b i then -S.U i j else S.U i j
  let X (b : Fin n → Bool) := U b * S.V.transpose
  have gram (b) : (U b).transpose * U b = 1 := by
    rw [← S.orthU]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact sum_congr rfl fun k _ => by dsimp [U]; split <;> simp
  have inj (i : Fin n) (b) : X b ≠ X (flipRow i b) := by
    intro heq
    have recover (c) : X c * S.V = U c := by
      rw [show X c = U c * S.V.transpose from rfl, Matrix.mul_assoc, S.orthV, Matrix.mul_one]
    have eq := congrArg (fun M => M * S.V) heq
    change X b * S.V = X (flipRow i b) * S.V at eq
    rw [recover, recover] at eq
    have zero (j) : S.U i j = 0 := by
      have e := congrFun (congrFun eq i) j
      cases hb : b i <;> simp [U,flipRow,hb] at e <;> linarith
    have h := congrFun (congrArg Prod.fst flatS) i
    change (∑ j, (S.U i j)^2) = (r:ℝ)/n at h
    simp only [zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero] at h
    exact (by positivity : 0 < (r:ℝ)/n).ne h
  refine ⟨⟨n,fun i => ({i} : Finset (Fin n)) ×ˢ univ,Fin n → Bool,
    inferInstance,inferInstance,X,flipRow,inj,?_,?_⟩,⟨Equiv.refl _,fun _ => rfl⟩,?_⟩
  · rintro i b ⟨j,l⟩ h
    have ne : j ≠ i := Ne.symm (by simpa using h : i ≠ j)
    simp [X,Matrix.mul_apply,U,flipRow,ne]
  · intro i j ne
    refine disjoint_left.mpr fun e he he' => ne ?_
    exact (mem_singleton.mp (mem_product.mp he).1).symm.trans
      (mem_singleton.mp (mem_product.mp he').1)
  · intro b
    let T : CompactSVD (X b) r := ⟨U b,S.V,fun _ => 1,gram b,S.orthV,
      fun _ => one_pos,by simp [X]⟩
    refine ⟨T,?_,fun _ => rfl⟩
    refine Eq.trans ?_ flatS
    apply Prod.ext
    · funext i
      change (∑ j, (U b i j)^2) = (∑ j, (S.U i j)^2)
      exact sum_congr rfl fun j _ => by dsimp [U]; split <;> simp
    · rfl

end
end MatrixCompletion.Nonadaptive
