import Fast.Lower.FrameDiagonal

/-!
Adapted from the local proof project `optimal-sampling-for-matrix-completion-four`,
module `MatrixCompletion.BlockSeed`. This copy uses the present project's
definitions of masks, compact singular decompositions and incoherence.
-/

/-! # Seeding a frame with prescribed coordinate columns -/

namespace MatrixCompletion.Minimax
noncomputable section
open Finset Classical

/-- Place k orthonormal coordinate vectors at c, then append a frame
realizing the remaining row energies. Its rows at c vanish identically. -/
theorem frame_seed {n r k : ℕ} (hkr : k ≤ r) (c : Fin k ↪ Fin n) (d : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) (hz : ∀ b, d (c b) = 0)
    (hs : ∑ i, d i = ((r-k : ℕ) : ℝ)) :
    ∃ U : Mat n r, ∃ f : Fin k ↪ Fin r, U.transpose * U = 1 ∧
      (∀ i, energy U i = (if ∃ b, c b = i then 1 else 0) + d i) ∧
      (∀ b, ∀ i, i ≠ c b → U i (f b) = 0) := by
  obtain ⟨V,gram,diag⟩ := frame_diagonal d hd hs
  have zero (b : Fin k) (l : Fin (r-k)) : V (c b) l = 0 := by
    have h : V (c b) l ^ 2 ≤ energy V (c b) :=
      single_le_sum (f := fun j => V (c b) j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ l)
    rw [diag,hz] at h
    nlinarith
  let e : (Fin k ⊕ Fin (r-k)) ≃ Fin r := Fintype.equivFinOfCardEq (by simp; omega)
  let f : Fin k ↪ Fin r := ⟨fun b => e (.inl b), e.injective.comp Sum.inl_injective⟩
  let R (i : Fin n) : (Fin k ⊕ Fin (r-k)) → ℝ
    | .inl b => if i = c b then 1 else 0
    | .inr l => V i l
  let U : Mat n r := fun i j => R i (e.symm j)
  refine ⟨U,f,?_,?_,?_⟩
  · ext x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    change (∑ i, R i (e.symm (e x)) * R i (e.symm (e y))) = _
    simp only [e.symm_apply_apply, Matrix.one_apply, e.injective.eq_iff]
    cases x <;> cases y
    · simp [R,c.injective.eq_iff,eq_comm]
    · simp [R,ite_mul,zero]
    · simp [R,mul_ite,zero]
    · rename_i x y
      simpa [R,Matrix.mul_apply,Matrix.one_apply] using congrFun (congrFun gram x) y
  · intro i
    change (∑ j, R i (e.symm j)^2) = _
    rw [e.symm.sum_comp (fun j => R i j ^ 2), Fintype.sum_sum_type]
    have rest : ∑ l, R i (.inr l)^2 = d i := diag i
    rw [rest]
    congr 1
    by_cases h : ∃ b, c b = i
    · rw [if_pos h]
      obtain ⟨b,rfl⟩ := h
      simp [R,ite_pow,c.injective.eq_iff]
    · rw [if_neg h]
      push_neg at h
      simp [R,fun b => (h b).symm]
  · intro b i hi
    change R i (e.symm (e (.inl b))) = 0
    simp [R,hi]

end
end MatrixCompletion.Minimax

