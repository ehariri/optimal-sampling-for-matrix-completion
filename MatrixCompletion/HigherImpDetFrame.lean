import MatrixCompletion.ImpRows

/-! # Isolating a row in a flat frame -/
namespace MatrixCompletion.Nonadaptive.HigherImpDet
noncomputable section
open Finset Classical Leverage Minimax
variable {n m r : ℕ}

/-- A coordinate frame, with one plane rotation if there is a spare row,
places exactly the desired energy on a row in direction j. -/
private theorem seed (hr : 0 < r) (hrn : r ≤ n) (j : Fin r) :
    ∃ (U : Mat n r) (i : Fin n), U.transpose * U = 1 ∧ energy U i = (r:ℝ)/n ∧
      ∀ l, l ≠ j → U i l = 0 := by
  let e := Fin.castLEEmb hrn
  let U : Mat n r := fun i l => if i = e l then 1 else 0
  have gram : U.transpose * U = 1 := by
    ext k l
    simp [U,Matrix.mul_apply,Matrix.one_apply,e.injective.eq_iff,eq_comm]
  have atom : energy U (e j) = 1 := by simp [energy,U,e.injective.eq_iff,ite_pow]
  have off (l) (ne : l ≠ j) : U (e j) l = 0 :=
    if_neg (fun h => ne (e.injective h.symm))
  rcases hrn.eq_or_lt with eq | lt
  · refine ⟨U,e j,gram,atom.trans ?_,off⟩
    rw [← eq,div_self (by positivity)]
  have hn := hr.trans lt
  let z : Fin n := ⟨r,lt⟩
  have fresh (l : Fin r) : z ≠ e l := by
    intro h
    have he : r = l.val := congrArg Fin.val h
    omega
  have zero (l) : U z l = 0 := if_neg (fresh l)
  have low : energy U z ≤ (r:ℝ)/n := by
    simp only [energy,zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero]
    positivity
  have high : (r:ℝ)/n ≤ energy U (e j) := by
    rw [atom]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast lt.le)
  obtain ⟨V,vg,ve,_,_,same⟩ := rotate_energy U z (e j) (fresh j) _ low high
  exact ⟨V,z,vg.trans gram,ve,fun l ne => (same l (zero l) (off l ne)).1⟩

/-- Equalize all other rows without changing the isolated direction. -/
theorem aligned (hr : 0 < r) (hrn : r ≤ n) (i : Fin n) (j : Fin r) :
    ∃ U : Mat n r, U.transpose * U = 1 ∧ (∀ x, energy U x = (r:ℝ)/n) ∧
      ∀ l, l ≠ j → U i l = 0 := by
  obtain ⟨U,z,gram,fixed,off⟩ := seed hr hrn j
  have hn := hr.trans_le hrn
  have total : ∑ x, energy U x = (r:ℝ) := sum_lev U gram
  let T := univ.erase z
  have balance : ∑ x ∈ T, energy U x = T.card * ((r:ℝ)/n) := by
    have split := univ.sum_erase_add (energy U) (mem_univ z)
    rw [total,fixed] at split
    unfold T
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_sub hn,
      Nat.cast_one, sub_mul,mul_div_cancel₀ _ (by positivity),one_mul]
    exact eq_sub_of_add_eq split
  obtain ⟨W,hg,eq,same,_⟩ := equalize_block U T _ balance
  have fix := same z (notMem_erase _ _)
  have flat (x) : energy W x = (r:ℝ)/n := by
    by_cases h : x = z
    · subst x
      simpa only [energy,fix] using fixed
    exact eq x (mem_erase.mpr ⟨h,mem_univ _⟩)
  let σ := Equiv.swap i z
  refine ⟨W.submatrix σ id, ?_, fun x => flat (σ x), ?_⟩
  · rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,hg,gram,Matrix.submatrix_id_id]
  · intro l ne
    change W (σ i) l = 0
    rw [show σ i = z from Equiv.swap_apply_left _ _,fix,off l ne]

open private narrow_frame from MatrixCompletion.NAIncoherentGeometry in
/-- A row missing a minimum-width block allows the first localized
right singular vector to be placed off all of its observed columns. -/
theorem isolate {μ : ℝ} (hr : 0 < r) (hrm : r ≤ m) (ha : 1 ≤ μ)
    (Ω : Sample n m) (small : Ω.card < n * (m - ⌈(m:ℝ)/(μ*r)⌉₊ + 1)) :
    ∃ (i : Fin n) (j : Fin r) (V : Mat m r), V.transpose * V = 1 ∧
      (∀ y, energy V y ≤ μ*r/m) ∧ ∀ y, (i,y) ∈ Ω → V y j = 0 := by
  have mp := hr.trans_le hrm
  have up := zero_lt_one.trans_le ha
  have total : ∑ i : Fin n, (observed Ω {i}).card <
      ∑ _i : Fin n, (m - ⌈(m:ℝ)/(μ*r)⌉₊ + 1) := by
    have count : ∑ i : Fin n, (observed Ω {i}).card = Ω.card := by exact_mod_cast imp_row_sum Ω
    rw [count,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact small
  obtain ⟨i,_,hi⟩ := exists_lt_of_sum_lt total
  obtain ⟨F⟩ := narrow_frame hr hrm ha
  let t : Fin ((r+1)/2) := ⟨0,by omega⟩
  have room : (F.blocks t).card + (observed Ω {i}).card ≤ m := by
    have low : 1 ≤ μ*r := one_le_mul_of_one_le_of_one_le ha (by exact_mod_cast hr)
    have cap : ⌈(m:ℝ)/(μ*r)⌉₊ ≤ m := Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg _) low)
    have bound : (F.blocks t).card ≤ ⌈(m:ℝ)/min (μ*r) (m:ℝ)⌉₊ := by exact_mod_cast F.size t
    rcases le_total (μ*r) (m:ℝ) with le | le
    · simp only [min_eq_left le] at bound
      omega
    · simp only [min_eq_right le,div_self (by positivity : (m:ℝ) ≠ 0),Nat.ceil_one] at bound
      have one : 1 ≤ ⌈(m:ℝ)/(μ*r)⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
      omega
  obtain ⟨σ,miss⟩ := perm_avoid_exists _ _ room
  refine ⟨i,locIndex t,F.U.submatrix σ.symm id,?_,fun y => F.leverage (σ.symm y),?_⟩
  · rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,F.gram,Matrix.submatrix_id_id]
  · intro y hy
    refine F.supp t (σ.symm y) fun h => disjoint_left.mp miss
      (mem_map.mpr ⟨_,h,σ.apply_symm_apply y⟩) ?_
    exact mem_image.mpr ⟨(i,y),mem_filter.mpr ⟨hy,mem_singleton_self _⟩,rfl⟩

end
end MatrixCompletion.Nonadaptive.HigherImpDet
