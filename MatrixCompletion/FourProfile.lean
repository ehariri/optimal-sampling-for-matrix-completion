import MatrixCompletion.FourProfilePoly

/-! # Three entries from one column, uniformly over score profiles

A fourth entry has at most 16 possible real values if the missing row
has leverage below one. The whole column and its rank-two column-space
projection together have at most 256 possibilities. The bounds allow
rescaling by any nonzero scalar separately for each matrix.
-/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective

private def sizeSq (v : Fin 4 → ℝ) := ∑ k, (v k)^2

/-- Rotating the coefficient vector through a right angle constructs
an orthogonal companion of equal length. -/
private theorem companion {M : Mat 4 2} (S : CompactSVD M 2)
    {z : Scores 4 2} (hs : scores S = z) (j : Fin 2) (c : ℝ) :
    let v := fun k => M k j * c
    ∃ f : Fin 4 → ℝ, (∑ k, v k * f k) = 0 ∧
      (∀ k, f k ^ 2 = z.1 k * sizeSq v - v k ^ 2) ∧
      (∀ k l, (S.U * S.U.transpose) k l * sizeSq v = v k * v l + f k * f l) := by
  intro v
  let D := Matrix.diagonal S.σ * S.V.transpose
  let a := D 0 j * c
  let b := D 1 j * c
  let f (k : Fin 4) := S.U k 1 * a - S.U k 0 * b
  have eq : M = S.U * D := S.reconstruct.trans (Matrix.mul_assoc ..)
  have ve (k) : v k = S.U k 0 * a + S.U k 1 * b := by
    have g := congrFun (congrFun eq k) j
    rw [Matrix.mul_apply,Fin.sum_univ_two] at g
    change M k j * c = _
    rw [g,add_mul,mul_assoc,mul_assoc]
  have oa : ∑ k, (S.U k 0)^2 = 1 := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,pow_two,Matrix.one_apply_eq]
      using congrFun (congrFun S.orthU 0) 0
  have ob : ∑ k, (S.U k 1)^2 = 1 := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,pow_two,Matrix.one_apply_eq]
      using congrFun (congrFun S.orthU 1) 1
  have od : ∑ k, S.U k 0 * S.U k 1 = 0 := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_ne (show (0:Fin 2) ≠ 1 by decide)]
      using congrFun (congrFun S.orthU 0) 1
  have e : sizeSq v = a^2+b^2 := by
    have h (k) : (v k)^2 = (S.U k 0)^2*a^2 + (S.U k 1)^2*b^2 +
        S.U k 0*S.U k 1*(2*a*b) := by rw [ve]; ring
    simp only [sizeSq,h,sum_add_distrib,←sum_mul,oa,ob,od]
    ring
  refine ⟨f,?_,?_,?_⟩
  · have h (k) : v k * f k = S.U k 0 * S.U k 1 * (a^2-b^2) +
        (S.U k 1)^2*(a*b) - (S.U k 0)^2*(a*b) := by rw [ve]; unfold f; ring
    simp only [h,sum_sub_distrib,sum_add_distrib,←sum_mul,oa,ob,od]
    ring
  · intro k
    have val : (S.U k 0)^2 + (S.U k 1)^2 = z.1 k := by
      simpa only [scores,Fin.sum_univ_two] using congrFun (congrArg Prod.fst hs) k
    rw [← val,e,ve]
    unfold f
    ring
  · intro k l
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,e,ve,f]
    ring

variable {F : Finset (Mat 4 2)} {z : Scores 4 2} {i : Fin 4} {j : Fin 2}

private theorem missing_candidates (sv : InProfile 2 z F) (lt : z.1 i < 1)
    (w : Mat 4 2 → ℝ)
    (eq : ∀ X ∈ F, ∀ Y ∈ F, ∀ k, k ≠ i → X k j * w X = Y k j * w Y) :
    ∃ D : Finset ℝ, D.card ≤ 16 ∧ ∀ X ∈ F, X i j * w X ∈ D := by
  rcases F.eq_empty_or_nonempty with h|⟨Y,hy⟩
  · exact ⟨∅,by simp,by simp [h]⟩
  let R := Equiv.swap (3:Fin 4) i
  have rr : R 3 = i := Equiv.swap_apply_left ..
  have four (f : Fin 4 → ℝ) :
      ∑ k, f k = f (R 0) + f (R 1) + f (R 2) + f i := by
    rw [← Equiv.sum_comp R f]
    norm_num [Fin.sum_univ_succ,show (2 : Fin 3).succ = 3 by rfl,add_assoc,rr]
  let y (k : Fin 4) := Y k j * w Y
  obtain ⟨D,dc,cand⟩ := fourth_candidates (z.1 (R 0)) (z.1 (R 1)) (z.1 (R 2))
    (z.1 i) (y (R 0)) (y (R 1)) (y (R 2)) lt
  refine ⟨D,dc,?_⟩
  intro X hx
  let v (k : Fin 4) := X k j * w X
  have same (k) (h : k ≠ 3) : y (R k) = v (R k) :=
    eq Y hy X hx _ (rr ▸ R.injective.ne h)
  obtain ⟨S,hs⟩ := sv X hx
  obtain ⟨f,hf,fe,_⟩ := companion S hs j (w X)
  let p (k : Fin 4) := v k * f k
  have sq (k) : p k^2 = v k^2*(z.1 k*sizeSq v - v k^2) := by
    unfold p
    rw [mul_pow,fe]
  rw [same 0 (by decide),same 1 (by decide),same 2 (by decide)] at cand
  refine cand (v i) (sizeSq v) (p (R 0)) (p (R 1)) (p (R 2)) (p i)
    (four (fun k => v k ^ 2)) ?_ (sq _) (sq _) (sq _) (sq _)
  exact (four p).symm.trans hf

/-- Three entries of one column admit at most 16 full-column
completions. Each matrix may be rescaled separately, for instance by
normalizing the observed coordinates. -/
theorem scaled_column_fiber (sv : InProfile 2 z F) (lt : z.1 i < 1)
    (w : Mat 4 2 → ℝ) (_nz : ∀ X ∈ F, w X ≠ 0)
    (eq : ∀ X ∈ F, ∀ Y ∈ F, ∀ k, k ≠ i → X k j * w X = Y k j * w Y) :
    (F.image (fun X => fun k => X k j * w X)).card ≤ 16 := by
  obtain ⟨D,dc,cand⟩ := missing_candidates sv lt w eq
  refine le_trans (card_le_card_of_injOn (fun v => v i) ?_ ?_) dc
  · intro v hv
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hv
    exact cand X hx
  · intro v hv u hu h
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hu
    funext k
    by_cases hi : k = i
    · subst k; exact h
    exact eq X hx Y hy k hi

theorem column_fiber (sv : InProfile 2 z F) (lt : z.1 i < 1)
    (eq : ∀ X ∈ F, ∀ Y ∈ F, ∀ k, k ≠ i → X k j = Y k j) :
    (F.image (fun X => fun k => X k j)).card ≤ 16 := by
  simpa only [mul_one] using scaled_column_fiber (j:=j) sv lt (fun _ => 1)
    (by simp) (by simpa only [mul_one] using eq)

private theorem sign_value {x y : ℝ} (sq : x^2 = y^2) (s : decide (0 ≤ x) = decide (0 ≤ y)) :
    x = y := by
  rw [decide_eq_decide] at s
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · exact h
  rcases le_or_gt 0 x with hx|hx
  · linarith [s.mp hx]
  linarith [lt_of_not_ge (mt s.mpr hx.not_ge)]

private theorem scaled_plane_column {v : Fin 4 → ℝ}
    (P : Mat 4 2 → Mat 4 4)
    (sv : ∀ X ∈ F, ∃ S : CompactSVD X 2, scores S = z ∧ S.U * S.U.transpose = P X)
    (w : Mat 4 2 → ℝ) (nz : ∀ X ∈ F, w X ≠ 0)
    (eq : ∀ X ∈ F, (fun k => X k j * w X) = v) :
    (F.image P).card ≤ 4 := by
  rcases F.eq_empty_or_nonempty with h|⟨Y,hy⟩
  · simp [h]
  obtain ⟨r,hr⟩ := col_nonzero (sv Y hy).choose j
  have rn : v r ≠ 0 := by rw [← eq Y hy]; exact mul_ne_zero hr (nz _ hy)
  have pos : 0 < sizeSq v := lt_of_lt_of_le (sq_pos_of_ne_zero rn)
    (single_le_sum (fun k _ => sq_nonneg (v k)) (mem_univ r))
  let R := Equiv.swap (3:Fin 4) r
  have rr : R 3 = r := Equiv.swap_apply_left ..
  have four (f : Fin 4 → ℝ) :
      ∑ k, f k = f (R 0) + f (R 1) + f (R 2) + f r := by
    rw [← Equiv.sum_comp R f]
    norm_num [Fin.sum_univ_succ,show (2 : Fin 3).succ = 3 by rfl,add_assoc,rr]
  have data (X) (hx : X ∈ F) : ∃ f : Fin 4 → ℝ,
      0 ≤ f (R 0) ∧ (∑ k, v k * f k) = 0 ∧
      (∀ k, f k ^ 2 = z.1 k * sizeSq v - v k ^ 2) ∧
      (∀ k l, P X k l * sizeSq v = v k * v l + f k * f l) := by
    obtain ⟨S,hs,hP⟩ := sv X hx
    have raw := companion S hs j (w X)
    rw [hP] at raw
    rw [← eq X hx]
    obtain ⟨f,hf,sq,pr⟩ := raw
    rcases le_or_gt 0 (f (R 0)) with h|h
    · exact ⟨f,h,hf,sq,pr⟩
    refine ⟨fun k => -f k,neg_nonneg.mpr h.le,?_,?_,?_⟩
    · simp only [mul_neg,sum_neg_distrib,hf,neg_zero]
    · simpa only [neg_sq] using sq
    · simpa only [neg_mul_neg] using pr
  choose! f h0 ort sq pr using data
  let code (X) := (decide (0 ≤ f X (R 1)),decide (0 ≤ f X (R 2)))
  have imp (X) (hx : X ∈ F) (Z) (hz : Z ∈ F) (e : code X = code Z) : P X = P Z := by
    have same (k) : (f X k)^2 = (f Z k)^2 := (sq _ hx _).trans (sq _ hz _).symm
    have e0 := sign_value (same (R 0)) (by simp [h0 _ hx, h0 _ hz])
    have e1 := sign_value (same (R 1)) (congrArg Prod.fst e)
    have e2 := sign_value (same (R 2)) (congrArg Prod.snd e)
    have er : f X r = f Z r := by
      have a := ort X hx
      have b := ort Z hz
      rw [four,e0,e1,e2] at a
      rw [four] at b
      exact mul_left_cancel₀ rn (add_left_cancel (a.trans b.symm))
    have feq : f X = f Z := by
      funext k
      obtain ⟨i,rfl⟩ := R.surjective k
      fin_cases i
      · exact e0
      · exact e1
      · exact e2
      · change f X (R 3) = f Z (R 3)
        rw [rr,er]
    ext k l
    apply mul_right_cancel₀ pos.ne'
    rw [pr _ hx,pr _ hz,feq]
  exact (count_mono F P code imp).trans (card_le_univ _)

/-- At most four distinct column-space projections are possible for a
given full nonzero column. This assertion has no leverage restriction. -/
theorem plane_given_column (P : Mat 4 2 → Mat 4 4)
    (sv : ∀ X ∈ F, ∃ S : CompactSVD X 2, scores S = z ∧ S.U * S.U.transpose = P X)
    {v : Fin 4 → ℝ} (eq : ∀ X ∈ F, (fun k => X k j) = v) :
    (F.image P).card ≤ 4 :=
  scaled_plane_column (j:=j) (v:=v) P sv (fun _ => 1) (by simp)
    (by simpa only [mul_one] using eq)

/-- The completed scaled column together with its column-space projector
takes at most 64 values in any fiber of a three-entry observation. -/
theorem scaled_plane_fiber (P : Mat 4 2 → Mat 4 4)
    (sv : ∀ X ∈ F, ∃ S : CompactSVD X 2, scores S = z ∧ S.U * S.U.transpose = P X)
    (lt : z.1 i < 1) (w : Mat 4 2 → ℝ) (nz : ∀ X ∈ F, w X ≠ 0)
    (eq : ∀ X ∈ F, ∀ Y ∈ F, ∀ k, k ≠ i → X k j * w X = Y k j * w Y) :
    (F.image (fun X => ((fun k => X k j * w X), P X))).card ≤ 64 := by
  let c (X : Mat 4 2) (k) := X k j * w X
  have good : InProfile 2 z F := by
    intro X hx
    obtain ⟨S,hs,_⟩ := sv X hx
    exact ⟨S,hs⟩
  have cb : (F.image c).card ≤ 16 := scaled_column_fiber good lt w nz eq
  refine le_trans (card_le_mul_card_image_of_maps_to (f:=Prod.fst) ?_ 4 ?_)
    (Nat.mul_le_mul_left _ cb)
  · intro v hv
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem c hx
  intro v _
  let G := F.filter (fun X => c X = v)
  have sub : G ⊆ F := filter_subset ..
  have small : (G.image P).card ≤ 4 := scaled_plane_column (F:=G) (j:=j) (v:=v) P
    (fun X hx => sv X (sub hx)) w (fun X hx => nz X (sub hx))
    (fun _ hx => (mem_filter.mp hx).2)
  refine le_trans (card_le_card_of_injOn Prod.snd ?_ ?_) small
  · intro z hz
    obtain ⟨hz,e⟩ := mem_filter.mp hz
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem P (mem_filter.mpr ⟨hx,e⟩)
  · intro x hx y hy e
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e

theorem plane_fiber (P : Mat 4 2 → Mat 4 4)
    (sv : ∀ X ∈ F, ∃ S : CompactSVD X 2, scores S = z ∧ S.U * S.U.transpose = P X)
    (lt : z.1 i < 1)
    (eq : ∀ X ∈ F, ∀ Y ∈ F, ∀ k, k ≠ i → X k j = Y k j) :
    (F.image (fun X => ((fun k => X k j), P X))).card ≤ 64 := by
  simpa only [mul_one] using scaled_plane_fiber (j:=j) P sv lt (fun _ => 1)
    (by simp) (by simpa only [mul_one] using eq)

end
end MatrixCompletion.Nonadaptive.Four
