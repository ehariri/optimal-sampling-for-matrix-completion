import MatrixCompletion.FrProjectMask

/-! # Projective tests for the flat four-row chart -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective
variable {A : Finset (Fin 4)} {t x s y : ℝ}

private theorem align_eq (e : (t,x) = (s,y)) : aligns A (col t x) (col s y) := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨1,one_ne_zero,fun _ _ => (mul_one _).symm⟩

private theorem align_one (small : A.card ≤ 1)
    (hf : ∀ i, col t x i ≠ 0) (hg : ∀ i, col s y i ≠ 0) :
    aligns A (col t x) (col s y) := by
  rcases A.eq_empty_or_nonempty with e|⟨i,hi⟩
  · exact ⟨1,one_ne_zero,by simp [e]⟩
  refine ⟨_,div_ne_zero (hf i) (hg i),fun j hj => ?_⟩
  rw [card_le_one.mp small j hj i hi,mul_div_cancel₀ _ (hg i)]

private theorem align_pair {i j : Fin 4} (e : A = {i,j})
    (hf : ∀ i, col t x i ≠ 0) (hg : ∀ i, col s y i ≠ 0)
    (eq : ratio i j t x = ratio i j s y) : aligns A (col t x) (col s y) := by
  refine ⟨_,div_ne_zero (hf j) (hg j),fun u hu => ?_⟩
  simp only [e,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · unfold ratio at eq
    rw [div_eq_div_iff (hf j) (hg j)] at eq
    rw [← mul_div_assoc,eq_div_iff (hg j),eq]
  · rw [mul_div_cancel₀ _ (hg _)]

theorem pair_rows (h : A.card = 2) : ∃ i j, i < j ∧ A = {i,j} := by
  obtain ⟨i,j,ne,e⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne ne with ij|ji
  · exact ⟨i,j,ij,e⟩
  · exact ⟨j,i,ji,e.trans (pair_comm _ _)⟩

variable (R : Equiv.Perm (Fin 4)) (C : Equiv.Perm (Fin 2))

def respects (p : Sample 4 2 → Prop) (edges : Fin 4 → Fin 4 → Prop) : Prop :=
  ∀ Ω, p Ω → Ω.card = 4 ∧
    ∀ i j, i < j → rows R C Ω 0 = {i,j} → edges i j

private theorem image_bound {T : Finset Triple} {K : ℝ} (kp : 0 < K)
    {p : Sample 4 2 → Prop} {edges : Fin 4 → Fin 4 → Prop} (h : respects R C p edges)
    (ok : ∀ a ∈ T, valid a.1 a.2.1 a.2.2)
    (lt : K * (T.image leftDir).card < T.card)
    (rt : K * (T.image rightDir).card < T.card)
    (pr : ∀ i j u v, i < j → u < v → edges i j →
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
  refine apply_bound _ (pr i j u v ij uv ((h Ω hp).2 _ _ ij e)) ?_
  intro x hx y hy eq
  exact compare_obs R C Ω x y
    (align_pair e (ok _ hx).2.1 (ok _ hy).2.1 (congrArg Prod.fst eq))
    (align_pair f (ok _ hx).2.2 (ok _ hy).2.2 (congrArg Prod.snd eq))

/-- Small images on the chart rule out a positive uniform projection
bound, even for the single flat profile. -/
theorem sparse_obstruction {p : Sample 4 2 → Prop} {edges : Fin 4 → Fin 4 → Prop}
    (h : respects R C p edges) (sparse : Sparse edges)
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
    · next hp => exact image_bound R C kp h ok lt rt pr Ω hp.1
    · rw [mul_zero]
      exact Nat.cast_pos.mpr (card_pos.mpr ne)
  have contr := lt_of_le_of_lt (mul_le_mul_of_nonneg_left lower kp.le) upper
  unfold F K at contr
  rw [card_image_of_injective _ (rep_inj R C),← mul_assoc,div_mul_cancel₀ _ hc.ne'] at contr
  exact lt_irrefl _ contr

end
end MatrixCompletion.Nonadaptive.Four
