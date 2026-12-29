import MatrixCompletion.DeltaBase

/-! # Listing rank-one completions from a partial cross

An observation with positive row and column scores determines the squared
singular value. On each missing cross entry only the sign can be unknown.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage

variable {n m : ℕ} {z : Scores n m}

private theorem one_positive (U : Mat n 1) (gram : U.transpose * U = 1) :
    ∃ i, 0 < ∑ j, (U i j)^2 := by
  have mass : (∑ i, ∑ j, (U i j)^2) = 1 := by
    simpa only [Fin.sum_univ_one, Matrix.mul_apply, Matrix.transpose_apply, pow_two,
      Matrix.one_apply_eq] using congrFun (congrFun gram 0) 0
  by_contra! h
  have bad := sum_nonpos (s := univ) (fun i _ => h i)
  rw [mass] at bad
  exact not_le.mpr zero_lt_one bad

private theorem one_entry_sq {X : Mat n m} (S : CompactSVD X 1) (hz : scores S = z)
    (i : Fin n) (j : Fin m) : (X i j)^2 = z.1 i * z.2 j * (S.σ 0)^2 := by
  have h := congrFun (congrFun S.reconstruct i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
    Matrix.diagonal_apply_eq] at h
  rw [h, ← hz]
  simp only [scores, Fin.sum_univ_one]
  ring

private theorem one_eq_of_sign {x y : ℝ} (sq : x^2 = y^2)
    (sgn : decide (0 ≤ x) = decide (0 ≤ y)) : x = y := by
  have h := decide_eq_decide.mp sgn
  by_cases hx : 0 ≤ x
  · exact (sq_eq_sq₀ hx (h.mp hx)).mp sq
  have hy := mt h.mpr hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq | neg
  · exact eq
  · linarith

private theorem one_cross_exists (hz : Realized 1 z) :
    ∃ (i : Fin n) (j : Fin m) (C : Sample n m),
      0 < z.1 i ∧ 0 < z.2 j ∧ C.card = n+m-1 ∧
      (∀ b, (i,b) ∈ C) ∧ (∀ a, (a,j) ∈ C) := by
  obtain ⟨W,F,hF⟩ := hz
  obtain ⟨i,hi⟩ := one_positive F.U F.orthU
  obtain ⟨j,hj⟩ := one_positive F.V F.orthV
  have pi : 0 < z.1 i := by rw [← hF]; exact hi
  have pj : 0 < z.2 j := by rw [← hF]; exact hj
  let R : Sample n m := {i} ×ˢ univ
  let L : Sample n m := univ ×ˢ {j}
  let C := R ∪ L
  have row (b : Fin m) : (i,b) ∈ C := mem_union_left _ (by simp [R])
  have col (a : Fin n) : (a,j) ∈ C := mem_union_right _ (by simp [L])
  have size : C.card = n+m-1 := by
    have meet : R ∩ L = {(i,j)} := by
      ext e
      simp [R,L,Prod.ext_iff,eq_comm]
    have h := card_union_add_card_inter R L
    rw [meet,card_singleton] at h
    have : C.card + 1 = n+m := by simpa [C,R,L,add_comm] using h
    omega
  exact ⟨i,j,C,pi,pj,size,row,col⟩

private theorem one_active {X : Mat n m} (S : CompactSVD X 1) (hs : scores S = z)
    (e : Entry n m) (nz : X e.1 e.2 ≠ 0) : 0 < z.1 e.1 ∧ 0 < z.2 e.2 := by
  have prod := pow_ne_zero 2 nz
  rw [one_entry_sq S hs] at prod
  constructor
  · refine lt_of_le_of_ne ?_ (fun eq => prod (by rw [← eq,zero_mul,zero_mul]))
    rw [← hs]
    simp only [scores, Fin.sum_univ_one]
    exact sq_nonneg _
  · refine lt_of_le_of_ne ?_ (fun eq => prod (by rw [← eq,mul_zero,zero_mul]))
    rw [← hs]
    simp only [scores, Fin.sum_univ_one]
    exact sq_nonneg _

/-- Any observed entry with two positive scores determines the common
scale. It suffices to guess signs on the unobserved part of any set T
containing all the possibly nonzero entries of the pivot cross C. -/
theorem one_cross_list {i : Fin n} {j : Fin m} {C T Ω : Sample n m}
    (pi : 0 < z.1 i) (pj : 0 < z.2 j) (row : ∀ b, (i,b) ∈ C) (col : ∀ a, (a,j) ∈ C)
    (active : ∀ e ∈ C, 0 < z.1 e.1 → 0 < z.2 e.2 → e ∈ T)
    (seen : ∃ e ∈ Ω, 0 < z.1 e.1 ∧ 0 < z.2 e.2) (Y : Mat n m) :
    ∃ L : Finset (Mat n m), L.card ≤ 2^(T \ Ω).card ∧
      ∀ X : Mat n m, ∀ S : CompactSVD X 1, scores S = z → sampleProj Ω X = Y → X ∈ L := by
  obtain ⟨u,obsu,pu,qu⟩ := seen
  let D := T \ Ω
  let code (X : Mat n m) (e : ↥D) : Bool := decide (0 ≤ X e.val.1 e.val.2)
  let P (X : Mat n m) := ∃ S : CompactSVD X 1, scores S = z ∧ sampleProj Ω X = Y
  have unique (X X' : Mat n m) (hx : P X) (hx' : P X') (same : code X = code X') :
      X = X' := by
    obtain ⟨S,hs,obs⟩ := hx
    obtain ⟨S',hs',obs'⟩ := hx'
    have agree : AgreesOn Ω X X' := by
      rintro ⟨a,b⟩ he
      simpa only [sampleProj,if_pos he] using congrFun (congrFun (obs.trans obs'.symm) a) b
    have scale : (S.σ 0)^2 = (S'.σ 0)^2 := by
      apply mul_left_cancel₀ (mul_pos pu qu).ne'
      rw [← one_entry_sq S hs, ← one_entry_sq S' hs', agree u obsu]
    refine pivot_recovery S' i j (by rw [hs']; exact pi) (by rw [hs']; exact pj)
      row col X S ?_
    intro e he
    by_cases ho : e ∈ Ω
    · exact agree e ho
    by_cases ht : e ∈ T
    · apply one_eq_of_sign
      · rw [one_entry_sq S hs,one_entry_sq S' hs',scale]
      · exact congrFun same ⟨e,mem_sdiff.mpr ⟨ht,ho⟩⟩
    have zero (Z : Mat n m) (R : CompactSVD Z 1) (hr : scores R = z) : Z e.1 e.2 = 0 := by
      by_contra nz
      obtain ⟨pe,qe⟩ := one_active R hr e nz
      exact ht (active e he pe qe)
    exact (zero X S hs).trans (zero X' S' hs').symm
  let compatible (c : ↥D → Bool) (X : Mat n m) := P X ∧ code X = c
  let pick (c : ↥D → Bool) : Mat n m :=
    if h : ∃ X, compatible c X then h.choose else 0
  refine ⟨univ.image pick,card_image_le.trans ?_,?_⟩
  · have count : (univ : Finset (↥D → Bool)).card = 2^D.card := by simp
    exact count.le
  · intro X S hs obs
    have h : ∃ Z, compatible (code X) Z := ⟨X,⟨S,hs,obs⟩,rfl⟩
    refine mem_image.mpr ⟨code X,mem_univ _,?_⟩
    rw [show pick (code X) = h.choose by simp only [pick,dif_pos h]]
    exact unique _ _ h.choose_spec.1 ⟨S,hs,obs⟩ h.choose_spec.2

/-- Remove zero-score entries from a cross. Every nonempty submask of
the resulting set reveals the scale, including one missing the pivot. -/
theorem one_positive_list (hz : Realized 1 z) :
    ∃ T : Sample n m, 0 < T.card ∧ T.card ≤ n+m-1 ∧
      ∀ Ω : Sample n m, Ω ⊆ T → Ω ≠ ∅ → ∀ Y : Mat n m,
      ∃ L : Finset (Mat n m), L.card ≤ 2^(T \ Ω).card ∧
        ∀ X : Mat n m, ∀ S : CompactSVD X 1, scores S = z → sampleProj Ω X = Y → X ∈ L := by
  obtain ⟨i,j,C,pi,pj,size,row,col⟩ := one_cross_exists hz
  let T := C.filter fun e => 0 < z.1 e.1 ∧ 0 < z.2 e.2
  have mem (e : Entry n m) (he : e ∈ C) (p : 0 < z.1 e.1) (q : 0 < z.2 e.2) :
      e ∈ T := mem_filter.mpr ⟨he,p,q⟩
  refine ⟨T,card_pos.mpr ⟨(i,j),mem _ (row j) pi pj⟩,
    (card_filter_le _ _).trans size.le,?_⟩
  intro Ω sub ne Y
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr ne
  exact one_cross_list pi pj row col mem ⟨e,he,(mem_filter.mp (sub he)).2⟩ Y

/-- Any submask of this cross containing the pivot has at most two choices
per omitted entry. The pivot and cross depend only on the score profile. -/
theorem one_pivot_list (hz : Realized 1 z) :
    ∃ (e : Entry n m) (C : Sample n m), e ∈ C ∧ C.card = n+m-1 ∧
      0 < z.1 e.1 ∧ 0 < z.2 e.2 ∧
      ∀ Ω : Sample n m, e ∈ Ω → Ω ⊆ C → ∀ Y : Mat n m,
      ∃ T : Finset (Mat n m), T.card ≤ 2^(n+m-1-Ω.card) ∧
        ∀ X : Mat n m, ∀ S : CompactSVD X 1, scores S = z → sampleProj Ω X = Y → X ∈ T := by
  obtain ⟨i,j,C,pi,pj,size,row,col⟩ := one_cross_exists hz
  refine ⟨(i,j),C,row _,size,pi,pj,?_⟩
  intro Ω pivot sub Y
  have h := one_cross_list (T := C) (Ω := Ω) pi pj row col (fun _ he _ _ => he)
    ⟨(i,j),pivot,pi,pj⟩ Y
  rw [card_sdiff_of_subset sub,size] at h
  exact h


/-- A fixed cardinality between one and the entire pivot cross gives a
list of at most 2^(n+m-1-k) completions for each observation. -/
theorem one_list {k : ℕ} (_hm : 0 < m) (_hmn : m ≤ n)
    (hk : 0 < k) (hle : k ≤ n+m-1) (hz : Realized 1 z) :
    ∃ Ω : Sample n m, Ω.card = k ∧ ∀ Y : Mat n m,
    ∃ T : Finset (Mat n m), T.card ≤ 2^(n+m-1-k) ∧
      ∀ X : Mat n m, ∀ S : CompactSVD X 1, scores S = z → sampleProj Ω X = Y → X ∈ T := by
  obtain ⟨e,C,he,size,_,_,ok⟩ := one_pivot_list hz
  have sub : ({e} : Sample n m) ⊆ C := singleton_subset_iff.mpr he
  obtain ⟨Ω,pivot,subΩ,card⟩ := exists_subsuperset_card_eq sub
    (show ({e} : Sample n m).card ≤ k by simpa using hk)
    (hle.trans size.ge)
  refine ⟨Ω,card,?_⟩
  simpa only [card] using ok Ω (pivot (mem_singleton_self _)) subΩ

end
end MatrixCompletion.Nonadaptive
