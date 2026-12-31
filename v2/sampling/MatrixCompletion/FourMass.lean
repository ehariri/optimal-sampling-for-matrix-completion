import MatrixCompletion.FourDiagonal
import MatrixCompletion.FourLawBase
import MatrixCompletion.FrProjectRestriction

/-! # Quantitative support obstructions

If a family of masks fails every positive cut bound, its complement
must have probability at least the required success. -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective
variable {w : Weight 4 2} {δ : ℝ}

theorem outside_mass (hw : IsLaw w) (fixed : Fixed w 4)
    (ok : Solves 2 δ (flat 4 2 2) w) (P : Sample 4 2 → Prop) [DecidablePred P]
    (fail : ∀ c : ℝ, 0 < c →
      ¬ ProjBound (fun Ω => Ω.card = 4 ∧ ¬ P Ω) (Eq (flat 4 2 2)) c) :
    1-δ ≤ ∑ Ω ∈ univ.filter P, w Ω := by
  by_contra! bad
  have hp := sub_pos.mpr bad
  apply fail _ (show 0 < ((1-δ - ∑ Ω ∈ univ.filter P, w Ω)/2) / 2^2 by positivity)
  apply proj_of_raw hp
  intro z hz F prof
  subst z
  rw [sub_mul,sub_le_iff_le_add]
  refine (ok.cut F prof).trans ?_
  unfold raw
  rw [sum_filter,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro Ω _
  have b : w Ω ≤ 1 := (single_le_sum (f:=w) (fun U _ => hw.1 U) (mem_univ Ω)).trans hw.2.le
  by_cases p : P Ω
  · rw [if_pos p]
    exact le_add_of_nonneg_of_le (by split <;> positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) (hw.1 Ω))
  rw [if_neg p,zero_mul,add_zero]
  by_cases h : w Ω = 0
  · rw [h,zero_mul]; split <;> positivity
  rw [if_pos (And.intro (fixed _ h) p)]
  exact mul_le_of_le_one_left (by positivity) b

/-- The mass of balanced masks violating a fixed symmetry, even when
every marginal pair is available, bounds success from above. -/
theorem symmetry_mass (hw : IsLaw w) (fixed : Fixed w 4)
    (ok : Solves 2 δ (flat 4 2 2) w)
    {σ : Fin 4 → Fin 4} (hs : Klein σ) :
    1-δ ≤ ∑ Ω ∈ univ.filter (fun Ω => Balanced Ω ∧ (column Ω 1).image σ ≠ column Ω 0), w Ω := by
  apply outside_mass hw fixed ok
  intro c hc bound
  refine sparse_pairs_obstruction (Equiv.refl _) (Equiv.refl _)
    ?_ (sparse_symmetry hs) rfl hc bound
  rintro Ω ⟨sz,no⟩
  refine ⟨sz,fun i j a b ij ab e f => ?_⟩
  change column Ω 0 = {i,j} at e
  change column Ω 1 = {a,b} at f
  have bal : Balanced Ω := by
    intro k
    change (column Ω k).card = 2
    fin_cases k
    · simp [e,ij.ne]
    · simp [f,ab.ne]
  by_contra ne
  apply no
  exact ⟨bal,by rwa [e,f,image_insert,image_singleton]⟩

/-- Every row must be missed in each specified column by balanced
masks with sufficient probability. -/
theorem star_mass (hw : IsLaw w) (fixed : Fixed w 4) (ok : Solves 2 δ (flat 4 2 2) w)
    (i : Fin 4) (j : Fin 2) :
    1-δ ≤ ∑ Ω ∈ univ.filter (fun Ω => Balanced Ω ∧ i ∉ column Ω j), w Ω := by
  apply outside_mass hw fixed ok
  intro c hc bound
  let R := Equiv.swap (0:Fin 4) i
  let C := Equiv.swap (0:Fin 2) j
  refine sparse_obstruction R C ?_ (sparse_restricted true) rfl hc bound
  rintro Ω ⟨sz,no⟩
  refine ⟨sz,fun a b ab e => ?_⟩
  have rowset (k : Fin 2) : column Ω (C k) = (rows R C Ω k).image R := by
    ext u
    obtain ⟨z,rfl⟩ := R.surjective u
    simp [column,R.injective.eq_iff]
  have size := (rows_card R C Ω).trans sz
  rw [e,card_pair ab.ne] at size
  have bal : Balanced Ω := by
    intro l
    obtain ⟨k,rfl⟩ := C.surjective l
    change (column Ω (C k)).card = 2
    rw [rowset,card_image_of_injective _ R.injective]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · rw [e,card_pair ab.ne]
    · omega
  have hi : i ∈ column Ω j := Classical.byContradiction fun h => no ⟨bal,h⟩
  have hj : C 0 = j := Equiv.swap_apply_left ..
  have hr : R 0 = i := Equiv.swap_apply_left ..
  rw [← hj,rowset,e,← hr,image_insert,image_singleton,mem_insert,mem_singleton] at hi
  have : 0 = a ∨ 0 = b := hi.imp (fun h => R.injective h) (fun h => R.injective h)
  change a = 0
  omega

end
end MatrixCompletion.Nonadaptive.Four
