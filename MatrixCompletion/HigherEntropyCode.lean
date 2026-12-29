import MatrixCompletion.HigherEntropyBasis
import MatrixCompletion.CutBase

/-! # Counting observation words in a finite common-score list -/
namespace MatrixCompletion.Nonadaptive.Entropy
noncomputable section
open Finset Classical Leverage
variable {n m r : ℕ} {F : Finset (Mat n m)} {z : Scores n m}

def atEntry (e : Entry n m) (X : Mat n m) := X e.1 e.2

def piece (F : Finset (Mat n m)) (e : Entry n m) (y : ℝ) :=
  F.filter (fun X => atEntry e X = y)

def info (F : Finset (Mat n m)) (X : Mat n m) (e : Entry n m) :=
  Real.log F.card - Real.log (piece F e (atEntry e X)).card

theorem piece_mem {X : Mat n m} (hx : X ∈ F) (e : Entry n m) :
    X ∈ piece F e (atEntry e X) := mem_filter.mpr ⟨hx,rfl⟩

theorem info_nonneg {X : Mat n m} (hx : X ∈ F) (e : Entry n m) : 0 ≤ info F X e := by
  have hp := card_pos.mpr (show (piece F e (atEntry e X)).Nonempty from ⟨X,piece_mem hx e⟩)
  exact sub_nonneg.mpr (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr (card_filter_le _ _)))

variable {C : Mat n m → Entry n m → ℝ} {w : Mat n m → ℝ}

def Coded (F : Finset (Mat n m)) (w : Mat n m → ℝ) (C : Mat n m → Entry n m → ℝ) :=
  (∀ X ∈ F, 0 ≤ w X) ∧ ∑ X ∈ F, w X = 1 ∧
    ∀ X ∈ F, ∀ e, Real.exp (-C X e) = ∑ Y ∈ piece F e (atEntry e X), w Y

private theorem word_bound (hc : Coded F w C) {ι : Type} [Fintype ι] (a : ι → Entry n m)
    (H : Finset (Mat n m)) (sub : H ⊆ F)
    (inj : ∀ X ∈ H, ∀ Y ∈ H, (∀ i, atEntry (a i) X = atEntry (a i) Y) → X = Y) :
    (∑ X ∈ H, Real.exp (-(∑ i, C X (a i)))) ≤ 1 := by
  let matchX (X : Mat n m) (i : ι) (Y : ↥F) :=
    if atEntry (a i) Y = atEntry (a i) X then w Y else 0
  have eq (X : Mat n m) (hX : X ∈ H) (i : ι) :
      Real.exp (-C X (a i)) = ∑ Y : ↥F, matchX X i Y := by
    rw [hc.2.2 X (sub hX) _]
    unfold matchX piece
    rw [show (univ : Finset ↥F) = F.attach by simp]
    rw [sum_attach F (fun Y => if atEntry (a i) Y = atEntry (a i) X then
      w Y else 0),← sum_filter]
  let agrees (Y : ι → ↥F) (X : Mat n m) := ∀ i, atEntry (a i) (Y i) = atEntry (a i) X
  calc
    _ = ∑ X ∈ H, ∑ Y : ι → ↥F, ∏ i, matchX X i (Y i) := by
      refine sum_congr rfl fun X hx => ?_
      rw [← sum_neg_distrib,Real.exp_sum,← Fintype.prod_sum (matchX X)]
      exact prod_congr rfl fun i _ => eq X hx i
    _ ≤ ∑ Y : ι → ↥F, ∏ i : ι, w (Y i) := by
      rw [sum_comm]
      refine sum_le_sum fun Y _ => ?_
      by_cases ex : ∃ X ∈ H, agrees Y X
      · obtain ⟨X,hX,ok⟩ := ex
        rw [sum_eq_single_of_mem X hX]
        · exact le_of_eq (prod_congr rfl fun i _ => if_pos (ok i))
        intro Z hz ne
        have no : ¬ agrees Y Z := fun h =>
          ne (inj Z hz X hX (fun i => (h i).symm.trans (ok i)))
        obtain ⟨i,hi⟩ := not_forall.mp no
        exact prod_eq_zero (mem_univ i) (if_neg hi)
      rw [sum_eq_zero]
      · exact prod_nonneg fun i _ => hc.1 _ (Y i).property
      intro X hx
      have no : ¬ agrees Y X := fun h => ex ⟨X,hx,h⟩
      obtain ⟨i,hi⟩ := not_forall.mp no
      exact prod_eq_zero (mem_univ i) (if_neg hi)
    _ = 1 := by
      rw [← Fintype.prod_sum (fun (_ : ι) (Y : ↥F) => w Y)]
      simp only [prod_const,one_pow,show (∑ Y : ↥F, w Y) = 1 by
        rw [show (univ : Finset ↥F) = F.attach by simp, sum_attach F w,hc.2.1]]

def rowCost (C : Mat n m → Entry n m → ℝ) (X : Mat n m) (i : Fin n) := ∑ j, C X (i,j)
def colCost (C : Mat n m → Entry n m → ℝ) (X : Mat n m) (j : Fin m) := ∑ i, C X (i,j)
def totalInfo (z : Scores n m) (C : Mat n m → Entry n m → ℝ) (X : Mat n m) :=
  (∑ i, z.1 i * rowCost C X i) + ∑ j, z.2 j * colCost C X j

private def code (C : Mat n m → Entry n m → ℝ) (X : Mat n m)
    (x : Fin r → Fin n) (y : Fin r → Fin m) :=
  if SameRankUnique r (crossMask x y) X then
    Real.exp (-(∑ k, rowCost C X (x k))) * Real.exp (-(∑ k, colCost C X (y k)))
  else 0

private theorem cross_code (hc : Coded F w C) (h : InProfile r z F) (x : Fin r → Fin n) (y : Fin r → Fin m) :
    ∑ X ∈ F, code C X x y ≤ 1 := by
  let a : ((Fin r × Fin m) ⊕ (Fin r × Fin n)) → Entry n m :=
    Sum.elim (fun v => (x v.1,v.2)) (fun v => (v.2,y v.1))
  let H := F.filter (SameRankUnique r (crossMask x y))
  have inj : ∀ X ∈ H, ∀ Y ∈ H, (∀ i, atEntry (a i) X = atEntry (a i) Y) → X = Y := by
    intro X hx Y hy same
    obtain ⟨D,_⟩ := h Y (mem_filter.mp hy).1
    refine ((mem_filter.mp hx).2 Y D ?_).symm
    rintro ⟨i,j⟩ he
    rcases mem_union.mp he with hr|hc
    · obtain ⟨k,_,rfl⟩ := mem_image.mp (mem_product.mp hr).1
      exact (same (.inl (k,j))).symm
    obtain ⟨k,_,rfl⟩ := mem_image.mp (mem_product.mp hc).2
    exact (same (.inr (k,i))).symm
  have w := word_bound hc a H (filter_subset _ F) inj
  unfold code
  rw [← sum_filter]
  refine le_trans (le_of_eq (sum_congr rfl fun X _ => ?_)) w
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,neg_add,Real.exp_add]
  rfl

private theorem target_code (C : Mat n m → Entry n m → ℝ) {X : Mat n m} (D : CompactSVD X r) (hz : scores D = z) :
    (r:ℝ)^r * (r:ℝ)^r * Real.exp (-(2*r) - totalInfo z C X) ≤
    ∑ x : Fin r → Fin n, ∑ y : Fin r → Fin m,
      ((∏ i, z.1 (x i)) * (∏ j, z.2 (y j))) * code C X x y := by
  have a := basis_cost_exact D.U D.orthU (rowCost C X)
  have b := basis_cost_exact D.V D.orthV (colCost C X)
  have ab := mul_le_mul a b (by positivity)
    ((show 0 ≤ (r:ℝ)^r * Real.exp (-(r:ℝ)-∑ i, lev D.U i * rowCost C X i)
      by positivity).trans a)
  subst z
  refine le_trans (le_of_eq ?_) (ab.trans ?_)
  · rw [mul_mul_mul_comm ((r:ℝ)^r) _ ((r:ℝ)^r) _,← Real.exp_add]
    unfold totalInfo
    congr 2
    change -(2*(r:ℝ)) - ((∑ i, lev D.U i * rowCost C X i) +
      ∑ j, lev D.V j * colCost C X j) = _
    ring
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  have nn : 0 ≤ ((∏ i, (scores D).1 (x i)) * (∏ j, (scores D).2 (y j))) * code C X x y :=
    mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => lev_nonneg D.U _)
      (prod_nonneg fun _ _ => lev_nonneg D.V _))
      (ite_nonneg (by positivity) le_rfl)
  by_cases fx : rowSpan D.U x = ⊤
  · by_cases fy : rowSpan D.V y = ⊤
    · have recov : SameRankUnique r (crossMask x y) X :=
        cross_recovery D x y fx fy
          (fun i j => mem_union_left _ (mem_product.mpr ⟨mem_image_of_mem _ (mem_univ i),mem_univ j⟩))
          (fun i j => mem_union_right _ (mem_product.mpr ⟨mem_univ i,mem_image_of_mem _ (mem_univ j)⟩))
      rw [if_pos fx,if_pos fy,code,if_pos recov,mul_mul_mul_comm]
      exact le_rfl
    rw [if_neg fy,mul_zero]
    exact nn
  rw [if_neg fx,zero_mul]
  exact nn

theorem kraft (hc : Coded F w C) (h : InProfile r z F) (hr : 0 < r) :
    ∑ X ∈ F, Real.exp (-(2*r) - totalInfo z C X) ≤ 1 := by
  rcases F.eq_empty_or_nonempty with emp | ⟨X₀,h₀⟩
  · simp [emp]
  obtain ⟨D₀,eq⟩ := h X₀ h₀
  subst z
  let mass (x : Fin r → Fin n) (y : Fin r → Fin m) :=
    (∏ i, lev D₀.U (x i)) * (∏ j, lev D₀.V (y j))
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)^r * (r:ℝ)^r by positivity)
  rw [mul_sum,mul_one]
  calc
    _ ≤ ∑ X ∈ F, ∑ x, ∑ y, mass x y * code C X x y := by
      refine sum_le_sum fun X hx => ?_
      obtain ⟨D,hD⟩ := h X hx
      exact target_code C D hD
    _ ≤ ∑ x, ∑ y, mass x y := by
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_sum]
      exact mul_le_of_le_one_right (mul_nonneg (prod_nonneg fun _ _ => lev_nonneg _ _)
        (prod_nonneg fun _ _ => lev_nonneg _ _)) (cross_code hc h x y)
    _ = _ := by
      simp_rw [mass,← mul_sum,← Fintype.sum_pow,← sum_mul,← Fintype.sum_pow,
        sum_lev _ D₀.orthU,sum_lev _ D₀.orthV]

end
end MatrixCompletion.Nonadaptive.Entropy
