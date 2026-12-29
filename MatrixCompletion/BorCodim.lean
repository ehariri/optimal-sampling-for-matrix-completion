import MatrixCompletion.BorCodimSign
import MatrixCompletion.BorGauge
import MatrixCompletion.GridCore

/-! # Exact pointwise degree when both codimensions are at most one -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Matrix Classical Leverage Finset
variable {n m r : ℕ}

namespace BorCodim

private theorem restore_frame {U T : Mat n r} (g : BorGauge U)
    (t : T.transpose * T = 1) (same : T * T.transpose = U * U.transpose) :
    g.A * T.submatrix g.I id = T := by
  have eq : g.A * (g.B.transpose * T) = T := by
    rw [← Matrix.mul_assoc,g.proj,← same,Matrix.mul_assoc,t,Matrix.mul_one]
  have left : T.submatrix g.I id = g.B.transpose * T := by
    conv_lhs => rw [← eq]
    change g.A.submatrix g.I id * (g.B.transpose * T) = _
    rw [g.pivot,Matrix.one_mul]
  rw [left,eq]

/-- Within a fixed pair of spaces a single minor determines the target. -/
private theorem restore {X : Mat n m} (S : CompactSVD X r) {U : Mat n r} {V : Mat m r}
    (g : BorGauge U) (h : BorGauge V)
    (a : S.U * S.U.transpose = U * U.transpose)
    (b : S.V * S.V.transpose = V * V.transpose) :
    g.A * X.submatrix g.I h.I * h.A.transpose = X := by
  rw [S.reconstruct]
  change g.A * (S.U.submatrix g.I id * diagonal S.σ * (S.V.submatrix h.I id).transpose) *
    h.A.transpose = _
  rw [← Matrix.mul_assoc g.A,← Matrix.mul_assoc g.A,restore_frame g S.orthU a,
    Matrix.mul_assoc,← transpose_mul,restore_frame h S.orthV b]

private abbrev Label (n m : ℕ) := (Fin n → Bool) × (Fin m → Bool)

private def label {X : Mat n m} (z : Scores n m) (S : CompactSVD X r) : Label n m :=
  (frameCode z.1 S.U,frameCode z.2 S.V)

/-- A group with a common sign label injects into one of the size-r²
observation images of the original family. -/
private theorem group_bound (hn : n ≤ r+1) (hm : m ≤ r+1)
    (z : Scores n m) (F : Finset (Mat n m))
    (S : ∀ X ∈ F, CompactSVD X r) (ok : ∀ X (h : X ∈ F), scores (S X h) = z)
    (f : Mat n m → Label n m) (lab : ∀ X (h : X ∈ F), f X = label z (S X h))
    (l : Label n m) :
    ((F.filter (fun X => f X = l)).card : ℝ) ≤
      ∑ Ω : Sample n m, if Ω.card = r*r then ((F.image (sampleProj Ω)).card : ℝ) else 0 := by
  let G := F.filter (fun X => f X = l)
  let cost (Ω : Sample n m) :=
    if Ω.card = r*r then ((F.image (sampleProj Ω)).card : ℝ) else 0
  have nn (Ω) : 0 ≤ cost Ω := ite_nonneg (Nat.cast_nonneg _) le_rfl
  change (G.card : ℝ) ≤ ∑ Ω, cost Ω
  rcases G.eq_empty_or_nonempty with empty | ⟨Y,hy⟩
  · rw [empty,card_empty,Nat.cast_zero]
    exact sum_nonneg fun Ω _ => nn Ω
  obtain ⟨y,fy⟩ := mem_filter.mp hy
  let T := S Y y
  obtain ⟨g⟩ := bor_gauge T.U T.orthU
  obtain ⟨h⟩ := bor_gauge T.V T.orthV
  let Ω : Sample n m := (univ.image g.I) ×ˢ (univ.image h.I)
  have size : Ω.card = r*r := by
    simp [Ω,card_image_of_injective _ g.I.injective,card_image_of_injective _ h.I.injective]
  have recover (X : Mat n m) (hx : X ∈ G) :
      g.A * (sampleProj Ω X).submatrix g.I h.I * h.A.transpose = X := by
    obtain ⟨x,fx⟩ := mem_filter.mp hx
    have same : label z (S X x) = label z T :=
      (lab X x).symm.trans ((fx.trans fy.symm).trans (lab Y y))
    have sub : (sampleProj Ω X).submatrix g.I h.I = X.submatrix g.I h.I := by
      ext i j
      have mem : (g.I i,h.I j) ∈ Ω := mem_product.mpr
        ⟨mem_image_of_mem g.I (mem_univ i),mem_image_of_mem h.I (mem_univ j)⟩
      exact if_pos mem
    rw [sub]
    exact restore (S X x) g h
      (frameCode_eq (z:=z.1) hn (S X x).orthU T.orthU (congrArg Prod.fst (ok X x))
        (congrArg Prod.fst (ok Y y)) (congrArg Prod.fst same))
      (frameCode_eq (z:=z.2) hm (S X x).orthV T.orthV (congrArg Prod.snd (ok X x))
        (congrArg Prod.snd (ok Y y)) (congrArg Prod.snd same))
  have inj : Set.InjOn (sampleProj Ω) G := by
    intro X hx Z hz eq
    exact (recover X hx).symm.trans ((congrArg
      (fun D : Mat n m => g.A * D.submatrix g.I h.I * h.A.transpose) eq).trans (recover Z hz))
  apply le_trans _ (single_le_sum (f:=cost) (fun A _ => nn A) (mem_univ Ω))
  unfold cost
  rw [if_pos size,← card_image_of_injOn inj]
  exact Nat.cast_le.mpr (card_le_card (image_mono _ (filter_subset _ _)))

end BorCodim
open BorCodim

/-- There are at most 2^(n+m) pairs of spaces at a fixed score profile
in codimension at most one. -/
theorem codim_projection (hn : n ≤ r+1) (hm : m ≤ r+1) :
    ProjectionBound n m r (r*r) ((2:ℝ)^(n+m))⁻¹ := by
  intro z F good
  choose S ok using good
  let f : Mat n m → Label n m := fun X => if h : X ∈ F then label z (S X h)
    else (fun _ => false,fun _ => false)
  have lab : ∀ X (h : X ∈ F), f X = label z (S X h) := fun _ h => dif_pos h
  have b := sum_le_sum (s:=univ) (fun l _ => group_bound hn hm z F S ok f lab l)
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,sum_const,nsmul_eq_mul] at b
  rw [inv_mul_le_iff₀ (by positivity)]
  simpa only [mem_univ,filter_true,card_univ,Label,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add] using b

/-- The degree in the original pointwise experiment is exactly r². -/
theorem codim_first (hrm : r ≤ m) (hmn : m ≤ n) (hn : n ≤ r+1) :
    FirstPositive n m r (r*r) := by
  have room := Nat.mul_le_mul (hrm.trans hmn) hrm
  refine ⟨(fixed_positive_iff room).mpr ⟨_,by positivity,codim_projection hn (hmn.trans hn)⟩,?_⟩
  intro k h
  by_contra! less
  obtain ⟨_,hc,ok⟩ := (fixed_positive_iff (r:=r) (less.le.trans room)).mp h
  exact less.not_ge (projection_floor_square hrm hmn hc ok)

end
end MatrixCompletion.Nonadaptive
