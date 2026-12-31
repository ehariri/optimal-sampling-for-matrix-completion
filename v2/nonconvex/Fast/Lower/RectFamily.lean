import Fast.Lower.RectBase

/-!
Adapted from the local proof project `optimal-sampling-for-matrix-completion-four`,
module `MatrixCompletion.RectFamily`. This copy uses the present project's
definitions of masks, compact singular decompositions and incoherence.
-/

/-! # Independent signs on disjoint rectangles

Form the product of a tall stack and a short localized frame. Transpose the
entire family, including the designated sets, to cover the other orientation.
-/

namespace MatrixCompletion.Minimax
noncomputable section
open Finset

/-- Even the group with the extra rows contributes ⌈r/2⌉ signs. -/
private theorem sign_count {L r : ℕ} (hr : 0 < r) (hrL : r ≤ L) :
    L ≤ 4 * (L / r * ((r+1)/2)) := by
  have one : 1 ≤ L / r := Nat.div_pos hrL hr
  have rem : L % r ≤ r * (L / r) :=
    (Nat.mod_lt L hr).le.trans (by simpa using Nat.mul_le_mul_left r one)
  have half := Nat.mul_le_mul_left (L/r) (show r ≤ 2*((r+1)/2) by omega)
  nlinarith only [rem, half, Nat.div_add_mod L r]

/-- A change in the left frame survives right multiplication by Vᵀ, since VᵀV = I. -/
def combinedFamily {L s r : ℕ} {μ : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) (hsL : s ≤ L) (hμ : 1 ≤ μ)
    (U : StackedFrame L r)
    (V : LocalizedFrame s r (μ*r/s) (2*s/min (μ*r) (s:ℝ)))
    (e : Fin (L/r * ((r+1)/2)) ≃ (Fin (L/r) × Fin ((r+1)/2))) :
    HiddenFamily L s r μ := by
  let k := (L/r)*((r+1)/2)
  let B (i : Fin k) := U.blocks (e i).1 (e i).2 ×ˢ V.blocks (e i).2
  let M (b : U.states) := U.U b * V.U.transpose
  let τ (i : Fin k) := U.flip (e i).1 (e i).2
  refine ⟨⟨k,B,U.states,U.count,U.inhabited,M,τ,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i b eq
    have cancel (c) : M c * V.U = U.U c := by
      unfold M
      rw [Matrix.mul_assoc, V.gram, Matrix.mul_one]
    have h := congrArg (fun X => X * V.U) eq
    change M b * V.U = M (τ i b) * V.U at h
    rw [cancel, cancel] at h
    exact U.ne _ _ b h
  · rintro i b ⟨a,c⟩ outside
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply]
    apply sum_congr rfl
    intro l _
    by_cases hl : l = locIndex (r:=r) (e i).2
    · by_cases ha : a ∈ U.blocks (e i).1 (e i).2
      · have hc : c ∉ V.blocks (e i).2 :=
          fun hv => outside (mem_product.mpr ⟨ha,hv⟩)
        rw [hl,V.supp _ _ hc,mul_zero,mul_zero]
      · rw [show U.U (τ i b) a l = U.U b a l from U.same _ _ b _ _ (Or.inl ha)]
    · rw [show U.U (τ i b) a l = U.U b a l from U.same _ _ b _ _ (Or.inr hl)]
  · intro i j ne
    refine disjoint_left.mpr fun _ hi hj => ?_
    exact disjoint_left.mp (U.disj _ _ _ _ (fun eq => ne (e.injective eq)))
      (mem_product.mp hi).1 (mem_product.mp hj).1
  · intro b
    let S : CompactSVD (M b) r :=
      ⟨U.U b,V.U,fun _ => 1,U.gram b,V.gram,fun _ => one_pos,by simp [M]⟩
    refine ⟨S,⟨fun i => (U.leverage b i).trans ?_,V.leverage⟩,fun _ => rfl⟩
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hμ) (by positivity)
  · intro i
    unfold B
    rw [min_eq_right hsL,card_product,Nat.cast_mul]
    have small : ((U.blocks (e i).1 (e i).2).card:ℝ) ≤ 2 := by exact_mod_cast U.size _ _
    refine (mul_le_mul small (V.size (e i).2) (by positivity) (by norm_num)).trans ?_
    exact le_of_eq (by ring)
  · rw [max_eq_left hsL]
    exact sign_count hr (hrs.trans hsL)

theorem combine_frames {L s r : ℕ} {μ : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) (hsL : s ≤ L) (hμ : 1 ≤ μ)
    (U : StackedFrame L r)
    (V : LocalizedFrame s r (μ*r/s) (2*s/min (μ*r) (s:ℝ))) :
    Nonempty (HiddenFamily L s r μ) :=
  ⟨combinedFamily hr hrs hsL hμ U V (Fintype.equivFinOfCardEq (by simp)).symm⟩

/-- Transposition preserves the singular values and interchanges the leverage bounds.
It also takes the hiding sets to disjoint sets of the same sizes. -/
def HiddenFamily.transpose {n m r : ℕ} {μ : ℝ} (F : HiddenFamily n m r μ) :
    HiddenFamily m n r μ := by
  let swap := (Equiv.prodComm (Fin n) (Fin m)).toEmbedding
  refine ⟨⟨F.k,fun i => (F.cells i).map swap,F.states,F.count,F.inhabited,
    fun b => (F.matrix b).transpose,F.flip,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i b eq
    apply F.ne i b
    simpa using congrArg Matrix.transpose eq
  · rintro i b ⟨a,c⟩ h
    exact F.same i b (c,a) fun hx => h (mem_map.mpr ⟨(c,a),hx,rfl⟩)
  · intro i j ne
    exact (Finset.disjoint_map swap).mpr (F.disj i j ne)
  · intro b
    obtain ⟨S,inc,unit⟩ := F.admissible b
    have recn : (F.matrix b).transpose = S.V * Matrix.diagonal S.σ * S.U.transpose := by
      conv_lhs => rw [S.reconstruct]
      simp [Matrix.transpose_mul,Matrix.mul_assoc]
    exact ⟨⟨S.V,S.U,S.σ,S.orthV,S.orthU,S.positive,recn⟩,⟨inc.2,inc.1⟩,unit⟩
  · intro i
    rw [card_map,min_comm]
    exact F.size i
  · rw [max_comm]
    exact F.many

end
end MatrixCompletion.Minimax
