import MatrixCompletion.BorCodim
import MatrixCompletion.BorChartSVD
import MatrixCompletion.CutClassification

/-! # Tools for passing between finite projection tests -/

namespace MatrixCompletion.Nonadaptive.Projective
noncomputable section
open Classical Finset Matrix Leverage
variable {n m r k : ℕ}

/-- Count the different observations over the masks in a family. -/
def raw (p : Sample n m → Prop) (F : Finset (Mat n m)) : ℝ :=
  ∑ Ω, if p Ω then ((F.image (sampleProj Ω)).card : ℝ) else 0

theorem raw_nonneg (p : Sample n m → Prop) (F : Finset (Mat n m)) :
    0 ≤ raw p F := sum_nonneg fun _ _ => ite_nonneg (Nat.cast_nonneg _) le_rfl

theorem image_le_raw {p : Sample n m → Prop} (F : Finset (Mat n m)) {Ω : Sample n m}
    (ok : p Ω) : ((F.image (sampleProj Ω)).card : ℝ) ≤ raw p F := by
  unfold raw
  refine le_trans ?_ (single_le_sum (fun _ _ => ite_nonneg (Nat.cast_nonneg _) le_rfl)
    (mem_univ Ω))
  exact (if_pos ok).symm.le

/-- If the second observation determines the first, their range sizes
are ordered the same way, regardless of the ambient output type. -/
theorem count_mono {α β γ : Type} [DecidableEq β] [DecidableEq γ] (F : Finset α)
    (f : α → β) (g : α → γ)
    (imp : ∀ x ∈ F, ∀ y ∈ F, g x = g y → f x = f y) :
    (F.image f).card ≤ (F.image g).card := by
  rcases F.eq_empty_or_nonempty with e|⟨a,ha⟩
  · simp [e]
  letI : Nonempty α := ⟨a⟩
  have pre (t : γ) (ht : t ∈ F.image g) : ∃ x, x ∈ F ∧ g x = t := mem_image.mp ht
  choose! v mem eq using pre
  apply card_le_card_of_surjOn (fun t => f (v t))
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  have im := mem_image_of_mem g hx
  exact ⟨g x,im,imp _ (mem _ im) _ hx (eq _ im)⟩

theorem sample_same {X Y : Mat n m} {Ω : Sample n m} :
    sampleProj Ω X = sampleProj Ω Y ↔ ∀ e ∈ Ω, X e.1 e.2 = Y e.1 e.2 := by
  constructor
  · intro eq e he
    simpa only [sampleProj, Prod.mk.eta, if_pos he] using congrFun (congrFun eq e.1) e.2
  · intro ok
    ext i j
    by_cases h : (i,j) ∈ Ω
    · exact (if_pos h).trans ((ok _ h).trans (if_pos h).symm)
    · simp [sampleProj,h]

theorem sum_bound {α : Type} [Fintype α] (f : α → ℝ) (B : ℝ) (h : ∀ x, f x ≤ B) :
    ∑ x, f x ≤ (Fintype.card α : ℝ) * B := by
  simpa only [card_univ,nsmul_eq_mul] using sum_le_card_nsmul univ f B (fun x _ => h x)

theorem sigma_unit {X : Mat n m} (S : CompactSVD X r) : IsUnit (diagonal S.σ) := by
  rw [Matrix.isUnit_iff_isUnit_det,det_diagonal,isUnit_iff_ne_zero]
  exact prod_ne_zero_iff.mpr fun i _ => (S.positive i).ne'

theorem full_scores {U : Mat n r} (gu : U.transpose * U = 1)
    {D : Mat r r} (hd : IsUnit D) :
    ∃ T : CompactSVD (U*D) r, scores T = (lev U,fun _ => 1) := by
  have c := chart_svd U (1 : Mat r r) D (gu ▸ isUnit_one) (by simp) hd
  have eq : (fun i => (U * U.transpose) i i) = lev U := by
    funext i
    simp only [lev, Matrix.mul_apply,Matrix.transpose_apply,pow_two]
  have key : U * D * (1 : Mat r r).transpose = U * D := by rw [Matrix.transpose_one,Matrix.mul_one]
  rw [←key]
  simpa only [gu,Matrix.transpose_one,Matrix.mul_one,inv_one,Matrix.one_apply_eq,eq] using c

theorem saturated_right {X : Mat n r} (S : CompactSVD X r) :
    (scores S).2 = (fun _ => 1) := by
  funext i
  have h := Matrix.mul_eq_one_comm.mp S.orthV
  simpa only [scores, Matrix.mul_apply,Matrix.transpose_apply,pow_two,Matrix.one_apply_eq]
    using congrFun (congrFun h i) i

theorem col_nonzero {X : Mat n r} (S : CompactSVD X r) (j : Fin r) :
    ∃ i, X i j ≠ 0 := by
  by_contra! h
  let D := diagonal S.σ * S.V.transpose
  have unit : IsUnit D := (sigma_unit S).mul (Matrix.isUnit_of_right_inverse S.orthV)
  have key : S.U.transpose * X = D := by
    conv_lhs => rhs; rw [S.reconstruct]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,S.orthU,Matrix.one_mul]
  have eq : D⁻¹ * S.U.transpose * X = 1 := by
    rw [Matrix.mul_assoc,key,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp unit)]
  have bad := congrFun (congrFun eq j) j
  simp [Matrix.mul_apply,h] at bad

end
end MatrixCompletion.Nonadaptive.Projective
