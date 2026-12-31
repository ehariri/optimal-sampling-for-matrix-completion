import MatrixCompletion.NAGeometry

/-! # Permuted families when leverage scores are withheld

Keep the long frame of a flat-score family. On the short side replace
each designated block by a block in a padded frame, with width governed
by the incoherence bound. Only the column labels of the blocks change.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Minimax

variable {n m r : ℕ} {μ : ℝ}

/-- The reference flat family supplies the row partition. Shortening the
column supports preserves disjointness within each selected group. -/
structure IncoherentGeometry (n m r : ℕ) (μ : ℝ) where
  flat : Geometry n m r
  cols : Fin flat.k → Finset (Fin m)
  disj : ∀ i j, Disjoint (flat.cols i) (flat.cols j) → Disjoint (cols i) (cols j)
  width : ∀ i, (cols i).card ≤ ⌈(m:ℝ) / min (μ*r) (m:ℝ)⌉₊
  family : Equiv.Perm (Fin m) → HiddenFamily n m r μ
  hit : ∀ σ Ω, hitsAll (family σ).cells Ω ↔
    ∀ i, ¬ Disjoint ((cols i).map σ.toEmbedding) (observed Ω (flat.rows i))

open private pad_localized from MatrixCompletion.RectFrame in
private theorem narrow_frame (hr : 0 < r) (hrm : r ≤ m) (hμ : 1 ≤ μ) :
    Nonempty (LocalizedFrame m r (μ*r/m) (⌈(m:ℝ) / min (μ*r) (m:ℝ)⌉₊ : ℝ)) := by
  let d := max r ⌈(m:ℝ)/μ⌉₊
  let ρ := min (μ*r) (m:ℝ)
  let w := ⌈(m:ℝ)/ρ⌉₊
  have rr : (0:ℝ) < r := by exact_mod_cast hr
  have mr : (0:ℝ) < m := by exact_mod_cast hr.trans_le hrm
  have mp : 0 < μ := zero_lt_one.trans_le hμ
  have pos : 0 < ρ := by unfold ρ; positivity
  have hrd : r ≤ d := le_max_left _ _
  have hdm : d ≤ m :=
    max_le hrm (Nat.ceil_le.mpr ((div_le_iff₀ mp).mpr (le_mul_of_one_le_right mr.le hμ)))
  obtain ⟨V⟩ := localized_frame hr hrd
  refine pad_localized V hdm ?_ (by positivity) ?_
  · have dp : (0:ℝ) < d := by exact_mod_cast hr.trans_le hrd
    have md : (m:ℝ)/μ ≤ d := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    apply (div_le_div_iff₀ dp mr).mpr
    nlinarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ mp).mp md) rr.le]
  · have w1 : 1 ≤ w := Nat.one_le_ceil_iff.mpr (by positivity)
    have fit : d ≤ w*r := by
      apply max_le (le_mul_of_one_le_left (Nat.zero_le _) w1)
      apply Nat.ceil_le.mpr
      rw [Nat.cast_mul]
      apply (div_le_iff₀ mp).mpr
      have mw : (m:ℝ) ≤ w*ρ := (div_le_iff₀ pos).mp (Nat.le_ceil _)
      have hh : ρ ≤ μ*r := min_le_left _ _
      nlinarith only [mw,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) w)]
    have width : ⌈(d:ℝ)/r⌉₊ ≤ w := Nat.ceil_le.mpr ((div_le_iff₀ rr).mpr (by exact_mod_cast fit))
    exact Nat.cast_le.mpr width

private def narrowPerm (hr : 0 < r) (hrm : r ≤ m) (hμ : 1 ≤ μ)
    (V : LocalizedFrame m r (μ*r/m) (⌈(m:ℝ) / min (μ*r) (m:ℝ)⌉₊ : ℝ))
    (σ : Equiv.Perm (Fin m)) :
    LocalizedFrame m r (μ*r/m) (2*m/min (μ*r) (m:ℝ)) := by
  refine ⟨V.U.submatrix σ.symm id,?_,fun i => V.leverage (σ.symm i),
    fun i => (V.blocks i).map σ.toEmbedding,?_,?_,?_⟩
  · rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,V.gram,Matrix.submatrix_id_id]
  · intro i j ne
    exact (Finset.disjoint_map σ.toEmbedding).mpr (V.disj i j ne)
  · intro i
    rw [card_map,mul_div_assoc (2:ℝ) (m:ℝ)]
    have hm := hr.trans_le hrm
    have mp := zero_lt_one.trans_le hμ
    have one : 1 ≤ (m:ℝ) / min (μ*r) (m:ℝ) :=
      (one_le_div (by positivity)).mpr (min_le_right _ _)
    have ceil := Nat.ceil_lt_add_one (zero_le_one.trans one)
    exact (V.size i).trans (by linarith only [one,ceil])
  · intro i x hx
    exact V.supp i (σ.symm x) (fun h => hx (mem_map.mpr ⟨_,h,σ.apply_symm_apply x⟩))

private theorem distinct_labels {a b : ℝ} (V : LocalizedFrame m r a b)
    (i j : Fin ((r+1)/2)) (h : Disjoint (V.blocks i) (V.blocks j)) : i ≠ j := by
  rintro rfl
  have zero (x) : V.U x (locIndex (r:=r) i) = 0 :=
    V.supp i x (fun hx => disjoint_left.mp h hx hx)
  have eq := congrFun (congrFun V.gram (locIndex (r:=r) i)) (locIndex (r:=r) i)
  simp [Matrix.mul_apply,zero] at eq

open private shortPerm from MatrixCompletion.NAGeometry in
/-- The two families have identical long-side row blocks. The second family
can have nonuniform column scores which depend on the permutation. -/
theorem incoherent_geometry (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (hμ : 1 ≤ μ) :
    Nonempty (IncoherentGeometry n m r μ) := by
  have frames (d : ℕ) (lo : r ≤ d) (hi : d < 2*r) :
      Nonempty (LocalizedFrame d r ((r:ℝ)/d) 2) := by
    obtain ⟨F⟩ := localized_frame hr lo
    have two : ⌈(d:ℝ)/r⌉₊ ≤ 2 := by
      apply Nat.ceil_le.mpr
      apply (div_le_iff₀ (by positivity : (0:ℝ) < r)).mpr
      exact_mod_cast hi.le
    exact ⟨⟨F.U,F.gram,F.leverage,F.blocks,F.disj,
      fun i => (F.size i).trans (by exact_mod_cast two),F.supp⟩⟩
  obtain ⟨U⟩ := stacked_frame hr (hrm.trans hmn) frames
  obtain ⟨V⟩ := localized_frame hr hrm
  obtain ⟨W⟩ := narrow_frame hr hrm hμ
  let k := (n/r)*((r+1)/2)
  let e : Fin k ≃ (Fin (n/r) × Fin ((r+1)/2)) :=
    (Fintype.equivFinOfCardEq (by simp [k])).symm
  let rows (i : Fin k) := U.blocks (e i).1 (e i).2
  let cols (i : Fin k) := V.blocks (e i).2
  let family (σ : Equiv.Perm (Fin m)) :=
    combinedFamily hr hrm hmn (le_refl (1:ℝ)) U (shortPerm hr hrm V σ) e
  let flat : Geometry n m r :=
    ⟨k,(le_max_left n m).trans (family 1).many,rows,cols,
      fun i j ne => U.disj _ _ _ _ (fun h => ne (e.injective h)),
      fun i => by exact_mod_cast V.size (e i).2,e.symm,
      fun a i j ne => by simpa only [cols,Equiv.apply_symm_apply] using V.disj i j ne,
      family,fun σ Ω => by
        change (¬ ∃ i : Fin k, Disjoint Ω (rows i ×ˢ (cols i).map σ.toEmbedding)) ↔ _
        simp only [not_exists,disjoint_observed]⟩
  let narrow (i : Fin k) := W.blocks (e i).2
  let inputs (σ : Equiv.Perm (Fin m)) :=
    combinedFamily hr hrm hmn hμ U (narrowPerm hr hrm hμ W σ) e
  refine ⟨⟨flat,narrow,?_,?_,inputs,?_⟩⟩
  · intro i j h
    exact W.disj _ _ (distinct_labels V (e i).2 (e j).2 h)
  · intro i
    exact_mod_cast W.size (e i).2
  · intro σ Ω
    change (¬ ∃ i : Fin k, Disjoint Ω (rows i ×ˢ (narrow i).map σ.toEmbedding)) ↔ _
    simp only [not_exists,disjoint_observed,flat]

end
end MatrixCompletion.Nonadaptive
