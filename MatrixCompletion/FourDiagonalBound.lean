import MatrixCompletion.FrProjectGraph

/-! # The flat-profile criterion with joint restrictions on the two row pairs -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective
variable (R : Equiv.Perm (Fin 4)) (C : Equiv.Perm (Fin 2))

/-- The permitted relation records the two pairs together. -/
def respectsPairs (p : Sample 4 2 → Prop) (edges : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Prop) : Prop :=
  ∀ Ω, p Ω → Ω.card = 4 ∧
    ∀ i j u v, i < j → u < v → rows R C Ω 0 = {i,j} → rows R C Ω 1 = {u,v} →
      edges i j u v

/-- Compression of both three-plus-one projections and all allowed paired ratios. -/
def SparsePairs (edges : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Prop) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ T : Finset Triple, T.Nonempty ∧
    (∀ a ∈ T, valid a.1 a.2.1 a.2.2) ∧
    K * (T.image leftDir).card < T.card ∧ K * (T.image rightDir).card < T.card ∧
    ∀ i j u v, i < j → u < v → edges i j u v →
      K * (T.image (pairs i j u v)).card < T.card

open private align_eq align_one align_pair from MatrixCompletion.FrProjectTests in
private theorem image_pairs_bound {T : Finset Triple} {K : ℝ} (kp : 0 < K)
    {p : Sample 4 2 → Prop} {edges : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Prop} (h : respectsPairs R C p edges)
    (ok : ∀ a ∈ T, valid a.1 a.2.1 a.2.2)
    (lt : K * (T.image leftDir).card < T.card)
    (rt : K * (T.image rightDir).card < T.card)
    (pr : ∀ i j u v, i < j → u < v → edges i j u v →
      K * (T.image (pairs i j u v)).card < T.card)
    (Ω : Sample 4 2) (hp : p Ω) :
    K * ((T.image (rep R C)).image (obs Ω)).card < T.card := by
  rw [image_image]
  have apply_bound {β : Type} [DecidableEq β] (g : Triple → β)
      (small : K * (T.image g).card < T.card)
      (cmp : ∀ x ∈ T, ∀ y ∈ T, g x = g y →
        obs Ω (rep R C x) = obs Ω (rep R C y)) :
      K * (T.image (obs Ω ∘ rep R C)).card < T.card :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (count_mono T _ g cmp)) kp.le) small
  have sz := (rows_card R C Ω).trans (h Ω hp).1
  by_cases a : (rows R C Ω 0).card ≤ 1
  · refine apply_bound _ rt ?_
    intro x hx y hy eq
    exact compare_obs R C Ω x y (align_one a (ok _ hx).2.1 (ok _ hy).2.1) (align_eq eq)
  by_cases b : (rows R C Ω 1).card ≤ 1
  · refine apply_bound _ lt ?_
    intro x hx y hy eq
    exact compare_obs R C Ω x y (align_eq eq) (align_one b (ok _ hx).2.2 (ok _ hy).2.2)
  obtain ⟨i,j,ij,e⟩ := pair_rows (A:=rows R C Ω 0) (by omega)
  obtain ⟨u,v,uv,f⟩ := pair_rows (A:=rows R C Ω 1) (by omega)
  refine apply_bound _ (pr i j u v ij uv ((h Ω hp).2 _ _ _ _ ij uv e f)) ?_
  intro x hx y hy eq
  exact compare_obs R C Ω x y
    (align_pair e (ok _ hx).2.1 (ok _ hy).2.1 (congrArg Prod.fst eq))
    (align_pair f (ok _ hx).2.2 (ok _ hy).2.2 (congrArg Prod.snd eq))

/-- Small images on the chart rule out a positive uniform projection
bound, even for the single flat profile. -/
theorem sparse_pairs_obstruction {p : Sample 4 2 → Prop} {edges : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Prop}
    (h : respectsPairs R C p edges) (sparse : SparsePairs edges)
    {profiles : Scores 4 2 → Prop} (flat_ok : profiles (flat 4 2 2))
    {c : ℝ} (hc : 0 < c) (bound : ProjBound p profiles c) : False := by
  let M := Fintype.card (Sample 4 2)
  have mp : 0 < M := Fintype.card_pos
  let K := (M:ℝ)/c
  have kp : 0 < K := by unfold K; positivity
  obtain ⟨T,ne,ok,lt,rt,pr⟩ := sparse K kp
  let F := T.image (rep R C)
  have prof : InProfile 2 (flat 4 2 2) F := by
    intro X hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨S,hs⟩ := place_profile R C (ok _ ha)
    obtain ⟨U,hu⟩ := normal_profile S
    exact ⟨U,hu.trans hs⟩
  have sup : ∀ X ∈ F, supp X = univ := by
    intro X hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact (normal_supp _).trans (place_supp R C (ok _ ha))
  have can : ∀ X ∈ F, normal X = X := by
    intro X hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact normal_normal _
  have lower := bound _ flat_ok _ F prof sup can
  have upper : K * test p univ F < (M:ℝ) * T.card := by
    unfold test M
    rw [mul_sum,← card_univ,← nsmul_eq_mul,← sum_const]
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro Ω _
    split
    · next hp => exact image_pairs_bound R C kp h ok lt rt pr Ω hp.1
    · rw [mul_zero]
      exact Nat.cast_pos.mpr (card_pos.mpr ne)
  have contr := lt_of_le_of_lt (mul_le_mul_of_nonneg_left lower kp.le) upper
  unfold F K at contr
  rw [card_image_of_injective _ (rep_inj R C),← mul_assoc,div_mul_cancel₀ _ hc.ne'] at contr
  exact lt_irrefl _ contr

end
end MatrixCompletion.Nonadaptive.Four

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Finset Leverage Projective Four

/-- Any positive four-entry law must put positive mass outside each
simultaneously compressible collection of paired tests. -/
theorem four_entry_forbidden {w : Weight 4 2} {δ : ℝ} (hd : δ < 1)
    (hw : IsLaw w) (fixed : Fixed w 4) (ok : Solves 2 δ (flat 4 2 2) w)
    {edges : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Prop} (sparse : SparsePairs edges) :
    ∃ Ω i j u v, 0 < w Ω ∧ i < j ∧ u < v ∧ column Ω 0 = {i,j} ∧
      column Ω 1 = {u,v} ∧ ¬ edges i j u v := by
  by_contra! bad
  have bound : RawBound (fun Ω => 0 < w Ω) (Eq (flat 4 2 2)) (1-δ) := by
    intro z hz F good
    subst z
    refine (ok.cut F good).trans (sum_le_sum ?_)
    intro Ω _
    split
    · have le : w Ω ≤ 1 :=
        (single_le_sum (f:=w) (fun x _ => hw.1 x) (mem_univ Ω)).trans_eq hw.2
      exact mul_le_of_le_one_left (by positivity) le
    · next no => rw [le_antisymm (le_of_not_gt no) (hw.1 Ω),zero_mul]
  exact sparse_pairs_obstruction (Equiv.refl _) (Equiv.refl _)
    (fun Ω hp => ⟨fixed Ω hp.ne',fun i j u v ij uv a b => bad Ω i j u v hp ij uv a b⟩)
    sparse rfl (by have := sub_pos.mpr hd; positivity) (proj_of_raw (sub_pos.mpr hd) bound)

end
end MatrixCompletion.Nonadaptive
