import MatrixCompletion.FrCoverGrid

/-! # Necessary observations under strict incoherence slack

A record must determine the entire left factor against a fixed right
frame. In particular it must contain at least nr distinct positions.
With localized columns it must simultaneously hit all the row cells,
for every permutation of the blocks.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax

variable {n m r h w : ℕ} {α δ : ℝ} {W : Weight n m}

/-- Arbitrary record laws need mass at least the required success on
masks containing nr or more positions. -/
theorem fr_cover_floor (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (ok : HiddenSolves r α δ W) :
    1-δ ≤ chance W (fun Ω => n*r ≤ Ω.card) := by
  have rp : 0 < r := by omega
  obtain ⟨V,hv,lev⟩ := FrCover.flatFrame rp hrm
  refine FrCover.necessary rp (hrm.trans hmn) ha ok V hv (fun j => (lev j).trans ?_) _ ?_
  · exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (Nat.cast_nonneg _) ha.le) (Nat.cast_nonneg _)
  intro Ω small
  let F : Mat n r →ₗ[ℝ] (Ω → ℝ) := {
    toFun := fun D e => (D * V.transpose) e.val.1 e.val.2
    map_add' := by intro A B; funext e; simp [Matrix.add_mul]
    map_smul' := by intro c A; funext e; simp [Matrix.smul_mul] }
  have gap : Module.finrank ℝ (Ω → ℝ) < Module.finrank ℝ (Mat n r) := by
    simpa [Module.finrank_pi,Mat,Module.finrank_matrix] using (lt_of_not_ge small)
  obtain ⟨D,hD,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := F) gap)
  exact ⟨D,ne,fun e he => congrFun (LinearMap.mem_ker.mp hD) ⟨e,he⟩⟩

/-- Each localized direction can vary independently in every row. -/
theorem FrCover.controls (F : FrCover m h w)
    (hr : 0 < r) (hrn : r ≤ n) (ha : 1 < α) (ok : HiddenSolves r α δ W)
    (V : Mat m r) (hv : V.transpose * V = 1) (lev : ∀ j, energy V j ≤ α*r/m)
    (f : Fin h → Fin r) (supp : ∀ j, ∀ y ∉ F.blocks j, V y (f j) = 0)
    (σ : Equiv.Perm (Fin m)) : 1-δ ≤ chance W (F.hits σ) := by
  let V' := V.submatrix σ.symm id
  have hv' : V'.transpose * V' = 1 := by
    unfold V'
    rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,hv,Matrix.submatrix_id_id]
  refine FrCover.necessary hr hrn ha ok V' hv' (fun j => lev (σ.symm j)) _ ?_
  intro Ω miss
  simp only [FrCover.hits,not_forall,not_not] at miss
  obtain ⟨u,du⟩ := miss
  refine ⟨Matrix.single u.1 (f u.2) 1,?_,?_⟩
  · intro e
    simpa using congrFun (congrFun e u.1) (f u.2)
  rintro ⟨i,j⟩ hit
  by_cases ei : i = u.1
  · subst i
    rw [Matrix.single_mul_apply_same,one_mul,Matrix.transpose_apply]
    refine supp u.2 (σ.symm j) fun hj => disjoint_left.mp du hit ?_
    exact mem_product.mpr ⟨mem_singleton_self _,mem_map.mpr ⟨_,hj,σ.apply_symm_apply j⟩⟩
  exact Matrix.single_mul_apply_of_ne _ _ _ _ _ ei _

open private narrow_frame from MatrixCompletion.NAIncoherentGeometry in
theorem fr_cover_half (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (ok : HiddenSolves r α δ W) :
    ∃ F : FrCover m ((r+1)/2) ⌈(m:ℝ)/min (α*r) (m:ℝ)⌉₊,
      ∀ σ, 1-δ ≤ chance W (F.hits σ) := by
  obtain ⟨V⟩ := narrow_frame (by omega : 0 < r) hrm ha.le
  let F : FrCover m ((r+1)/2) ⌈(m:ℝ)/min (α*r) (m:ℝ)⌉₊ :=
    ⟨V.blocks,V.disj,fun i => by exact_mod_cast V.size i⟩
  exact ⟨F,F.controls (by omega) (hrm.trans hmn) ha ok V.U V.gram V.leverage locIndex V.supp⟩


/-- When all r blocks fit, apply the equal-energy construction on rw
coordinates and pad the frame by zeros. -/
theorem fr_cover_full (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (wide : 2*(r:ℝ) < min (α*r) (m:ℝ)) (ok : HiddenSolves r α δ W) :
    ∃ F : FrCover m r ⌈(m:ℝ)/min (α*r) (m:ℝ)⌉₊,
      ∀ σ, 1-δ ≤ chance W (F.hits σ) := by
  let β := min (α*r) (m:ℝ)
  let w := ⌈(m:ℝ)/β⌉₊
  let d := w*r
  have rp : 0 < r := by omega
  have mp := rp.trans_le hrm
  have bp : 0 < β := lt_trans (by positivity : (0:ℝ) < 2*r) wide
  have bm : β ≤ m := min_le_right _ _
  have ba : β ≤ α*r := min_le_left _ _
  have b1 : 1 ≤ (m:ℝ)/β := (one_le_div bp).mpr bm
  have wp : 1 ≤ w := Nat.one_le_ceil_iff.mpr (by positivity)
  have dw : r ≤ d := le_mul_of_one_le_left (Nat.zero_le _) wp
  have dp := rp.trans_le dw
  have dm : d ≤ m := by
    have hi : (w:ℝ) ≤ 2*((m:ℝ)/β) := by
      linarith only [b1,show (w:ℝ) < (m:ℝ)/β+1 from Nat.ceil_lt_add_one (by positivity)]
    have h : (w:ℝ) * r ≤ m := by
      calc
        _ = ((w:ℝ)/2)*(2*r) := by ring
        _ ≤ ((m:ℝ)/β)*β := mul_le_mul (by linarith only [hi]) wide.le
          (by positivity) (by positivity)
        _ = m := div_mul_cancel₀ _ bp.ne'
    exact_mod_cast h
  have small : (r:ℝ)/d ≤ α*r/m := by
    have mw : (m:ℝ) ≤ w*β := (div_le_iff₀ bp).mp (Nat.le_ceil _)
    have mw' := mw.trans (mul_le_mul_of_nonneg_left ba (Nat.cast_nonneg _))
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    unfold d
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left mw' (Nat.cast_nonneg (α := ℝ) r)]
  obtain ⟨U,B,f,g,e,disj,size,supp⟩ := localize_blocks dp dw (le_refl r) wp
    (by unfold d; rw [mul_comm]) le_rfl

  let a : (Fin d ⊕ Fin (m-d)) ≃ Fin m := Fintype.equivFinOfCardEq (by simp; omega)
  let j : Fin d ↪ Fin m := ⟨fun i => a (.inl i), a.injective.comp Sum.inl_injective⟩
  let P : (Fin d ⊕ Fin (m-d)) → Fin r → ℝ
    | .inl i => U i
    | .inr _ => 0
  let V : Mat m r := fun i => P (a.symm i)
  let F : FrCover m r w := ⟨fun i => (B i).map j,
    fun i l ne => (disjoint_map j).mpr (disj i l ne),fun i => by rw [card_map,size]⟩
  refine ⟨F,F.controls rp (hrm.trans hmn) ha ok V ?_ ?_ f ?_⟩
  · ext i l
    change (∑ u, P (a.symm u) i * P (a.symm u) l) = _
    rw [a.symm.sum_comp (fun u => P u i * P u l), Fintype.sum_sum_type]
    simpa [P,Matrix.mul_apply] using congrFun (congrFun g i) l
  · intro i
    change (∑ l, (P (a.symm i) l)^2) ≤ _
    cases a.symm i with
    | inl k => exact (e k).le.trans small
    | inr _ => simpa [P] using (le_trans (by positivity : (0:ℝ) ≤ r/d) small)
  · intro l i hi
    obtain ⟨x,rfl⟩ := a.surjective i
    simp only [V,a.symm_apply_apply]
    cases x with
    | inl k => exact supp l k (fun hk => hi (mem_map.mpr ⟨k,hk,rfl⟩))
    | inr _ => rfl

end
end MatrixCompletion.Nonadaptive

