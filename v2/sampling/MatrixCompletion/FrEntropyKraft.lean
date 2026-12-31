import MatrixCompletion.HigherEntropy
import MatrixCompletion.FrCross

/-! # Entropy for lists with coordinatewise score bounds

Charge each possible cross once. Its weight can depend on the matrix,
but is at most one, and there are at most n^(2r) ordered crosses.
-/
namespace MatrixCompletion.Nonadaptive.FrEntropy
noncomputable section
open Finset Classical Leverage Entropy
open private Entropy.code Entropy.target_code Entropy.word_bound from MatrixCompletion.HigherEntropyCode

variable {n m r : ℕ} {F : Finset (Mat n m)} {z : Scores n m}
    {C : Mat n m → Entry n m → ℝ} {w : Mat n m → ℝ}

def Bounded (r : ℕ) (z : Scores n m) (F : Finset (Mat n m)) :=
  ∀ X ∈ F, ∃ S : CompactSVD X r, scores S ≤ z

def overhead (n r : ℕ) := 2*(r:ℝ)*(1+Real.log n)

private theorem cross_code (hc : Coded F w C) (h : Bounded r z F) (x : Fin r → Fin n) (y : Fin r → Fin m) :
    ∑ X ∈ F, Entropy.code C X x y ≤ 1 := by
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
  have w := Entropy.word_bound hc a H (filter_subset _ F) inj
  unfold Entropy.code
  rw [← sum_filter]
  refine le_trans (le_of_eq (sum_congr rfl fun X _ => ?_)) w
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,neg_add,Real.exp_add]
  rfl

private theorem target_bound {X : Mat n m} (D : CompactSVD X r) (hz : scores D ≤ z)
    (hr : 0 < r) (nn : ∀ e, 0 ≤ C X e) :
    Real.exp (-(2*r) - totalInfo z C X) ≤
      ∑ x : Fin r → Fin n, ∑ y : Fin r → Fin m, Entropy.code C X x y := by
  have cmp : totalInfo (scores D) C X ≤ totalInfo z C X :=
    add_le_add
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz.1 i)
        (sum_nonneg fun _ _ => nn _))
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hz.2 j)
        (sum_nonneg fun _ _ => nn _))
  have one : 1 ≤ (r:ℝ)^r := one_le_pow₀ (by exact_mod_cast hr)
  refine (Real.exp_le_exp.mpr (sub_le_sub_left cmp _)).trans ?_
  refine le_trans ?_ ((Entropy.target_code C D rfl).trans ?_)
  · exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le one one)
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  exact mul_le_of_le_one_left (ite_nonneg (by positivity) le_rfl)
    (mul_le_one₀
      (prod_le_one (fun _ _ => lev_nonneg _ _) (fun _ _ => fr_lev_cap _ D.orthU _))
      (prod_nonneg fun _ _ => lev_nonneg _ _)
      (prod_le_one (fun _ _ => lev_nonneg _ _) (fun _ _ => fr_lev_cap _ D.orthV _)))

theorem kraft (hc : Coded F w C) (h : Bounded r z F) (hr : 0 < r)
    (hn : 0 < n) (hmn : m ≤ n) (nn : ∀ X ∈ F, ∀ e, 0 ≤ C X e) :
    ∑ X ∈ F, Real.exp (-overhead n r - totalInfo z C X) ≤ 1 := by
  have mult : Real.exp (2*r*Real.log n) = (n:ℝ)^r * (n:ℝ)^r := by
    rw [two_mul,add_mul,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by positivity)]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (2*r*Real.log n))
  rw [mul_sum,mul_one]
  calc
    _ ≤ ∑ X ∈ F, ∑ x : Fin r → Fin n, ∑ y : Fin r → Fin m, Entropy.code C X x y := by
      refine sum_le_sum fun X hx => ?_
      obtain ⟨D,hD⟩ := h X hx
      rw [← Real.exp_add,overhead,show 2*r*Real.log n +
        (-(2*(r:ℝ)*(1+Real.log n)) - totalInfo z C X) =
        -(2*r) - totalInfo z C X by ring]
      exact target_bound D hD hr (nn X hx)
    _ ≤ ∑ _x : Fin r → Fin n, ∑ _y : Fin r → Fin m, (1:ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun y _ => cross_code hc h x y
    _ ≤ _ := by
      rw [mult]
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_pow,mul_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast hmn) r) (by positivity)

end
end MatrixCompletion.Nonadaptive.FrEntropy

