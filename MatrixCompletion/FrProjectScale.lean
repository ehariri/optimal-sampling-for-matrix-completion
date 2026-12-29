import MatrixCompletion.FrProjectBase

/-! # Canonical representatives of column directions -/

namespace MatrixCompletion.Nonadaptive.Projective
noncomputable section
open Classical Finset Matrix Leverage
variable {n r : ℕ}

/-- The support of the whole matrix. -/
def supp (X : Mat n r) : Sample n r := univ.filter (fun e => X e.1 e.2 ≠ 0)

@[simp] theorem mem_supp {X : Mat n r} {i : Fin n} {j : Fin r} :
    (i,j) ∈ supp X ↔ X i j ≠ 0 := by simp [supp]

/-- A mask meets each column of the support. -/
def meets (s Ω : Sample n r) : Prop := ∀ j, ∃ i, (i,j) ∈ s ∧ (i,j) ∈ Ω

/-- Multiply columns by separate scalars. -/
def stretch (X : Mat n r) (u : Fin r → ℝ) : Mat n r := Matrix.of fun i j => X i j * u j

@[simp] theorem stretch_apply (X : Mat n r) (u : Fin r → ℝ) (i j) :
    stretch X u i j = X i j * u j := rfl

theorem stretch_supp (X : Mat n r) {u : Fin r → ℝ} (hu : ∀ i, u i ≠ 0) :
    supp (stretch X u) = supp X := by
  ext ⟨i,j⟩
  simp [hu]

theorem stretch_profile {X : Mat n r} (S : CompactSVD X r)
    {u : Fin r → ℝ} (hu : ∀ i, u i ≠ 0) :
    ∃ T : CompactSVD (stretch X u) r, scores T = scores S := by
  have e : stretch X u = S.U * (diagonal S.σ * S.V.transpose * diagonal u) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← S.reconstruct]
    ext i j
    simp
  have unit : IsUnit (diagonal u) := by
    rw [Matrix.isUnit_iff_isUnit_det,det_diagonal,isUnit_iff_ne_zero]
    exact prod_ne_zero_iff.mpr (fun i _ => hu i)
  have eq : scores S = (lev S.U, fun _ => 1) := Prod.ext rfl (saturated_right S)
  rw [e,eq]
  exact full_scores S.orthU (((sigma_unit S).mul
    (Matrix.isUnit_of_right_inverse S.orthV)).mul unit)

private def base (s : Sample n r) (X : Mat n r) (j : Fin r) : ℝ :=
  if h : ∃ i, (i,j) ∈ s then X h.choose j else 1

/-- A pivot for a column, with its index chosen from the support alone. -/
def anchor (X : Mat n r) (j : Fin r) := base (supp X) X j

theorem anchor_eq {X : Mat n r} {j : Fin r} (h : ∃ i, X i j ≠ 0) :
    ∃ i, X i j ≠ 0 ∧ anchor X j = X i j := by
  have he : ∃ i, (i,j) ∈ supp X := by simpa using h
  exact ⟨he.choose,mem_supp.mp he.choose_spec,dif_pos he⟩

theorem anchor_ne (X : Mat n r) (j : Fin r) : anchor X j ≠ 0 := by
  unfold anchor base
  split
  · next h => exact mem_supp.mp h.choose_spec
  · exact one_ne_zero

/-- Column normalization, including a convention for a column observed
only at zeros. -/
def normal (X : Mat n r) : Mat n r := stretch X (fun j => (anchor X j)⁻¹)

theorem normal_supp (X : Mat n r) : supp (normal X) = supp X :=
  stretch_supp X (fun i => inv_ne_zero (anchor_ne X i))

theorem normal_profile {X : Mat n r} (S : CompactSVD X r) :
    ∃ T : CompactSVD (normal X) r, scores T = scores S :=
  stretch_profile S (fun i => inv_ne_zero (anchor_ne X i))

@[simp] theorem restore (X : Mat n r) : stretch (normal X) (anchor X) = X := by
  ext i j
  simp only [normal,stretch_apply,mul_assoc,inv_mul_cancel₀ (anchor_ne X j),mul_one]

theorem normal_stretch (X : Mat n r) {u : Fin r → ℝ} (hu : ∀ i, u i ≠ 0) :
    normal (stretch X u) = normal X := by
  ext i j
  simp only [normal,stretch_apply,anchor,stretch_supp X hu,base]
  split
  · simp only [_root_.mul_inv_rev,← mul_assoc,mul_inv_cancel_right₀ (hu _)]
  · next no =>
    have hz : X i j = 0 := by simpa using (not_exists.mp no i)
    simp [hz]

@[simp] theorem normal_normal (X : Mat n r) : normal (normal X) = normal X :=
  normal_stretch X (fun j => inv_ne_zero (anchor_ne X j))

/-- Projective observation. -/
def obs (Ω : Sample n r) (X : Mat n r) := normal (sampleProj Ω X)

theorem sample_stretch (Ω : Sample n r) (X : Mat n r) (u : Fin r → ℝ) :
    sampleProj Ω (stretch X u) = stretch (sampleProj Ω X) u := by
  ext i j
  by_cases h : (i,j) ∈ Ω <;> simp [sampleProj,h]

theorem obs_stretch (Ω : Sample n r) (X : Mat n r) {u : Fin r → ℝ} (hu : ∀ i, u i ≠ 0) :
    obs Ω (stretch X u) = obs Ω X := by
  unfold obs
  rw [sample_stretch,normal_stretch _ hu]

@[simp] theorem obs_normal (Ω : Sample n r) (X : Mat n r) : obs Ω (normal X) = obs Ω X :=
  obs_stretch Ω X (fun j => inv_ne_zero (anchor_ne X j))

theorem lifts_unique {X Y : Mat n r} {Ω : Sample n r} (h : meets (supp X) Ω)
    (dir : normal X = normal Y) (eq : sampleProj Ω X = sampleProj Ω Y) : X = Y := by
  have same : anchor X = anchor Y := by
    funext j
    obtain ⟨i,hx,hi⟩ := h j
    have value : X i j = Y i j := sample_same.mp eq (i,j) hi
    have e := congrFun (congrFun dir i) j
    simp only [normal,stretch_apply,← value] at e
    exact inv_injective (mul_left_cancel₀ (mem_supp.mp hx) e)
  exact (restore X).symm.trans (by rw [dir,same,restore])

/-- Sum of projective image sizes for masks that meet all supports. -/
def test (p : Sample n r → Prop) (s : Sample n r) (F : Finset (Mat n r)) : ℝ :=
  ∑ Ω, if p Ω ∧ meets s Ω then ((F.image (obs Ω)).card : ℝ) else 0

def RawBound (p : Sample n r → Prop) (profiles : Scores n r → Prop) (c : ℝ) : Prop :=
  ∀ z, profiles z → ∀ F : Finset (Mat n r), InProfile r z F → c * F.card ≤ raw p F

def ProjBound (p : Sample n r → Prop) (profiles : Scores n r → Prop) (c : ℝ) : Prop :=
  ∀ z, profiles z → ∀ s (F : Finset (Mat n r)), InProfile r z F →
    (∀ X ∈ F, supp X = s) → (∀ X ∈ F, normal X = X) → c * F.card ≤ test p s F

end
end MatrixCompletion.Nonadaptive.Projective
