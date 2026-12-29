import MatrixCompletion.FrProjectTriples

/-! # Four-entry masks under row and column permutations -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective Matrix
variable (R : Equiv.Perm (Fin 4)) (C : Equiv.Perm (Fin 2))

def rows (Ω : Sample 4 2) (j : Fin 2) : Finset (Fin 4) :=
  univ.filter (fun i => (R i,C j) ∈ Ω)

@[simp] theorem mem_rows (Ω : Sample 4 2) (i : Fin 4) (j : Fin 2) :
    i ∈ rows R C Ω j ↔ (R i,C j) ∈ Ω := by simp [rows]

theorem rows_card (Ω : Sample 4 2) :
    (rows R C Ω 0).card + (rows R C Ω 1).card = Ω.card := by
  let f (e : Entry 4 2) := C.symm e.2
  have eq (j : Fin 2) : (rows R C Ω j).card = (Ω.filter fun e => f e = j).card := by
    let g (i : Fin 4) := (R i,C j)
    have gj : Function.Injective g := fun _ _ e => R.injective (congrArg Prod.fst e)
    rw [← card_image_of_injective _ gj]
    congr 1
    ext ⟨i,k⟩
    constructor
    · intro he
      obtain ⟨a,h,ha⟩ := mem_image.mp he
      rw [← ha]
      exact mem_filter.mpr ⟨(mem_rows _ _ _ _ _).mp h,by simp [f,g]⟩
    · intro he
      obtain ⟨h,hk⟩ := mem_filter.mp he
      have ke : C j = k := (C.symm_apply_eq.mp hk).symm
      exact mem_image.mpr ⟨R.symm i,by simp [ke,h],by simp [g,ke]⟩
  rw [eq,eq,← Fin.sum_univ_two (fun j => (Ω.filter fun e => f e = j).card)]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

def place (a : Triple) : Mat 4 2 := (target a.1 a.2.1 a.2.2).submatrix R.symm C.symm

@[simp] theorem place_value (a : Triple) (i : Fin 4) (j : Fin 2) :
    place R C a (R i) (C j) = target a.1 a.2.1 a.2.2 i j := by simp [place]

private theorem change_rows {n : ℕ} (U : Mat n 2) (P : Equiv.Perm (Fin n))
    (h : U.transpose * U = 1) :
    (U.submatrix P id).transpose * U.submatrix P id = 1 := by
  ext i j
  have e : (U.transpose * U) i j = (1 : Mat 2 2) i j := by rw [h]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.submatrix_apply,id_eq] at e ⊢
  exact (Equiv.sum_comp P (fun k => U k i * U k j)).trans e

theorem place_profile {a : Triple} (h : valid a.1 a.2.1 a.2.2) :
    ∃ S : CompactSVD (place R C a) 2, scores S = flat 4 2 2 := by
  obtain ⟨S,hs⟩ := flat_target (t:=a.1) h.1
  refine ⟨⟨S.U.submatrix R.symm id,S.V.submatrix C.symm id,S.σ,
    change_rows _ _ S.orthU,change_rows _ _ S.orthV,S.positive,?_⟩,?_⟩
  · unfold place
    conv_lhs => arg 1; rw [S.reconstruct]
    ext i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.submatrix_apply,id_eq]
  · apply Prod.ext
    · exact funext fun i => congrFun (congrArg Prod.fst hs) (R.symm i)
    · exact funext fun j => congrFun (congrArg Prod.snd hs) (C.symm j)

theorem place_supp {a : Triple} (h : valid a.1 a.2.1 a.2.2) :
    supp (place R C a) = univ := by
  ext ⟨i,j⟩
  exact iff_of_true (mem_supp.mpr ((mem_supp (X:=target a.1 a.2.1 a.2.2)
    (i:=R.symm i) (j:=C.symm j)).mp (by rw [full_support h]; exact mem_univ _))) (mem_univ _)

def rep (a : Triple) := normal (place R C a)

theorem rep_inj : Function.Injective (rep R C) := by
  rintro ⟨t,x,y⟩ ⟨s,a,b⟩ eq
  let X := place R C (t,x,y)
  let Y := place R C (s,a,b)
  have scaled (i : Fin 4) (j : Fin 2) :
      target t x y i j * (anchor X (C j))⁻¹ = target s a b i j * (anchor Y (C j))⁻¹ := by
    change normal X = normal Y at eq
    have e := congrFun (congrFun eq (R i)) (C j)
    simpa only [normal,stretch_apply,X,Y,place_value] using e
  obtain ⟨rfl,rfl⟩ := col_unique (t:=t) (x:=x) (s:=s) (y:=a)
    (v:=(anchor Y (C 0))⁻¹) (inv_ne_zero (anchor_ne X (C 0))) (fun i => scaled i 0)
  obtain ⟨_,rfl⟩ := col_unique (t:=t) (x:=y) (s:=t) (y:=b)
    (v:=(anchor Y (C 1))⁻¹) (inv_ne_zero (anchor_ne X (C 1))) (fun i => scaled i 1)
  rfl

def aligns (A : Finset (Fin 4)) (f g : Fin 4 → ℝ) : Prop :=
  ∃ u, u ≠ 0 ∧ ∀ i ∈ A, f i = g i * u

theorem compare_obs (Ω : Sample 4 2) (a b : Triple)
    (h : aligns (rows R C Ω 0) (col a.1 a.2.1) (col b.1 b.2.1))
    (k : aligns (rows R C Ω 1) (col a.1 a.2.2) (col b.1 b.2.2)) :
    obs Ω (rep R C a) = obs Ω (rep R C b) := by
  obtain ⟨u,hu,x⟩ := h
  obtain ⟨v,hv,y⟩ := k
  let w (j : Fin 2) := ![u,v] (C.symm j)
  have nz (j) : w j ≠ 0 := by
    unfold w
    generalize C.symm j = z
    fin_cases z
    · exact hu
    · exact hv
  have e : sampleProj Ω (place R C a) = sampleProj Ω (stretch (place R C b) w) := by
    apply sample_same.mpr
    rintro ⟨i,j⟩
    obtain ⟨k,rfl⟩ := R.surjective i
    obtain ⟨l,rfl⟩ := C.surjective j
    intro mem
    simp only [stretch_apply,place_value,w,Equiv.symm_apply_apply]
    fin_cases l
    · exact x k ((mem_rows R C Ω k 0).mpr mem)
    · exact y k ((mem_rows R C Ω k 1).mpr mem)
  unfold rep
  rw [obs_normal,obs_normal,← obs_stretch Ω (place R C b) nz]
  exact congrArg normal e

end
end MatrixCompletion.Nonadaptive.Four
