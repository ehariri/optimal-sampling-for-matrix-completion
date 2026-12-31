import MatrixCompletion.BorDimensionBase

/-! # The diagonal map on a connected projection block -/

namespace MatrixCompletion.Nonadaptive.BorDimension
noncomputable section
open Finset Classical Matrix Module
variable {ι : Type} [Fintype ι]

/-- The support graph of the projection has no nontrivial cut. -/
def connected (P : Matrix ι ι ℝ) : Prop :=
  ∀ s, separated P s → ∀ i j, s i → s j

def diagonalMap (P : Matrix ι ι ℝ) : tangent P →ₗ[ℝ] (ι → ℝ) :=
  (diagLinearMap ι ℝ ℝ).comp (tangent P).subtype

private theorem commutator {P H : Matrix ι ι ℝ} (symm : P.transpose = P)
    (idemp : P*P=P) (skew : H.transpose = -H) : H*P-P*H ∈ tangent P := by
  refine ⟨?_,?_⟩
  · rw [transpose_sub,transpose_mul,transpose_mul,skew,symm,mul_neg,neg_mul]
    abel
  rw [mul_sub, sub_mul, ← Matrix.mul_assoc P P H, idemp, Matrix.mul_assoc H P P, idemp,
    Matrix.mul_assoc P H P]
  abel

/-- An infinitesimal rotation on one edge moves its endpoint scores
in opposite directions. -/
theorem edge {P : Matrix ι ι ℝ} (symm : P.transpose = P) (idemp : P*P=P)
    {i j : ι} (h : P i j ≠ 0) :
    Pi.single i (1:ℝ) - Pi.single j (1:ℝ) ∈ LinearMap.range (diagonalMap P) := by
  by_cases ij : i = j
  · simp [ij]
  let H : Matrix ι ι ℝ := single i j 1 - single j i 1
  have skew : H.transpose = -H := by simp [H]
  let Q : tangent P := ⟨H*P-P*H,commutator symm idemp skew⟩
  have ji : P j i = P i j := congrFun (congrFun symm i) j
  have d : diagonalMap P Q = (2 * P i j) • (Pi.single i (1:ℝ) - Pi.single j (1:ℝ)) := by
    funext k
    change (H*P-P*H) k k = _
    dsimp [H]
    rw [sub_mul,mul_sub]
    simp only [Matrix.sub_apply,Pi.single_apply]
    by_cases ki : k = i
    · subst k
      simp [ji,ij,single_mul_apply_of_ne _ _ _ _ _ ij,
        mul_single_apply_of_ne _ _ _ _ _ ij,single_mul_apply_same,mul_single_apply_same]
      ring
    by_cases kj : k = j
    · subst k
      simp [ji,ki,single_mul_apply_of_ne _ _ _ _ _ ki,
        mul_single_apply_of_ne _ _ _ _ _ ki,single_mul_apply_same,mul_single_apply_same]
      ring
    simp [ki,kj,single_mul_apply_of_ne _ _ _ _ _ ki, single_mul_apply_of_ne _ _ _ _ _ kj,
      mul_single_apply_of_ne _ _ _ _ _ ki,mul_single_apply_of_ne _ _ _ _ _ kj]
  have x := (LinearMap.range (diagonalMap P)).smul_mem (2 * P i j)⁻¹
    (show (2 * P i j) • (Pi.single i (1:ℝ) - Pi.single j (1:ℝ)) ∈
      LinearMap.range (diagonalMap P) from ⟨Q,d⟩)
  rwa [inv_smul_smul₀ (mul_ne_zero (by norm_num) h)] at x

theorem diagonal_rank (P : Matrix ι ι ℝ) (symm : P.transpose = P) (idemp : P*P=P)
    (c : connected P) :
    Fintype.card ι - 1 ≤ finrank ℝ (LinearMap.range (diagonalMap P)) := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  obtain ⟨i⟩ := h
  let V := Submodule.span ℝ ({Pi.single i 1} : Set (ι → ℝ))
  let S := LinearMap.range (diagonalMap P) ⊔ V
  let s := fun j => Pi.single j (1:ℝ) ∈ S
  have sep : separated P s := by
    intro x y h
    have diff : Pi.single x (1:ℝ) - Pi.single y (1:ℝ) ∈ S :=
      Submodule.mem_sup_left (edge symm idemp h)
    constructor
    · intro hx
      simpa using S.sub_mem hx diff
    · intro hy
      simpa using S.add_mem diff hy
  have top : S = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℝ ι).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [Pi.basisFun_apply]
    exact c s sep i j (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
  have hv : finrank ℝ V ≤ 1 := by
    simpa using (finrank_span_le_card (R:=ℝ) ({Pi.single i 1} : Set (ι → ℝ)))
  have e := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (diagonalMap P)) V
  unfold S at top
  rw [top,finrank_top,finrank_pi] at e
  omega

private theorem trunc_dim {n r : ℕ} (le : r ≤ n) : r*(n-r)-(n-1) ≤ g n r := by
  by_cases hr : r = 0
  · simp [hr]
  by_cases full : n = r
  · simp [full]
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hr
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (show n - r ≠ 0 by omega)
  have hn : n = a+1+(b+1) := by omega
  rw [hn,ha,g]
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel_left,Nat.add_sub_cancel]
  rw [← Nat.add_assoc (a+1) b 1,Nat.add_sub_cancel]
  ring_nf
  omega

theorem connected_dim (P : Matrix ι ι ℝ) (symm : P.transpose = P) (idemp : P*P=P)
    (c : connected P) : finrank ℝ (constrained P) ≤ g (Fintype.card ι) P.rank := by
  let f : constrained P →ₗ[ℝ] LinearMap.ker (diagonalMap P) := {
    toFun := fun Q => ⟨⟨Q.val,Q.property.1⟩, LinearMap.mem_ker.mpr (funext Q.property.2.1)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun z : LinearMap.ker (diagonalMap P) => z.val.val) h)
  have up := LinearMap.finrank_le_finrank_of_injective inj
  have eq := LinearMap.finrank_range_add_finrank_ker (diagonalMap P)
  have d := diagonal_rank P symm idemp c
  have t := tangent_dim P symm idemp
  apply le_trans _ (trunc_dim P.rank_le_card_height)
  omega

end
end MatrixCompletion.Nonadaptive.BorDimension
