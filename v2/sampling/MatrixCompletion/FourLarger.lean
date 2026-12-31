import MatrixCompletion.FourCore

/-! # Monotonicity of the first positive count under adding rows -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective Matrix
variable {a n m r k d : ℕ} {c : ℝ}

private theorem pad_rows (ha : a ≤ n) (hk : k ≤ a*m) (hc : 0 < c)
    (large : ProjectionBound n m r k c) :
    ∃ b : ℝ, 0 < b ∧ ProjectionBound a m r k b := by
  have pos : (0:ℝ) < Fintype.card (Sample n m) := by exact_mod_cast Fintype.card_pos
  refine ⟨c/Fintype.card (Sample n m),by positivity,fun z F hf => ?_⟩
  let pad (X : Mat a m) := Grid.coord ha * X
  have inj : Function.Injective pad := by
    intro X Y e
    ext i j
    simpa only [pad,Grid.coord_left] using congrFun (congrFun e (Fin.castLE ha i)) j
  let L (i : Fin n) := ∑ u : Fin a, Grid.coord ha i u * z.1 u
  have prof : InProfile r (L,z.2) (F.image pad) := by
    intro Y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨S,hs⟩ := hf X hx
    have recn : pad X = Grid.coord ha * S.U * diagonal S.σ * S.V.transpose := by
      unfold pad
      conv_lhs => rhs; rw [S.reconstruct]
      simp only [Matrix.mul_assoc]
    have gram : (Grid.coord ha * S.U).transpose * (Grid.coord ha * S.U) = 1 := by
      rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (Grid.coord ha).transpose,
        Grid.coord_gram,Matrix.one_mul,S.orthU]
    have snd := congrArg Prod.snd hs
    refine ⟨⟨Grid.coord ha * S.U,S.V,S.σ,gram,S.orthV,S.positive,recn⟩,
      Prod.ext (funext fun i => ?_) snd⟩
    change lev (Grid.coord ha * S.U) i = L i
    by_cases h : ∃ u, i = Fin.castLE ha u
    · obtain ⟨u,rfl⟩ := h
      have e : lev S.U u = z.1 u := congrFun (congrArg Prod.fst hs) u
      simp only [lev,Grid.coord_left] at e ⊢
      simpa [L,Grid.coord,ite_mul] using e
    push_neg at h
    simp [L,lev,Matrix.mul_apply,Grid.coord,h]
  have test := large _ _ prof
  rw [card_image_of_injective _ inj] at test
  let p (A : Sample a m) := A.card = k
  rw [div_mul_eq_mul_div,div_le_iff₀' pos]
  have raw_eq : (∑ A : Sample a m, if A.card = k then ((F.image (sampleProj A)).card : ℝ) else 0) = raw p F := by
    unfold raw
    exact sum_congr rfl fun A _ => by by_cases h : A.card = k <;> simp [p,h]
  rw [raw_eq]
  refine test.trans ?_
  apply sum_bound
  intro Ω
  split
  · next eq =>
    let f (e : Entry a m) := (Fin.castLE ha e.1,e.2)
    have fi : Function.Injective f := by
      intro x y e
      have u := congrArg Prod.snd e
      exact Prod.ext (Fin.castLE_injective ha (congrArg Prod.fst e)) u
    let B := univ.filter fun e => f e ∈ Ω
    have sub : B.image f ⊆ Ω := by
      intro e he
      obtain ⟨t,ht,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp ht).2
    have sz := card_le_card sub
    rw [card_image_of_injective _ fi,eq] at sz
    obtain ⟨A,hBA,_,card⟩ := exists_subsuperset_card_eq (subset_univ B) sz
      (by simpa [Entry] using hk)
    refine le_trans ?_ (image_le_raw (p:=p) F (Ω:=A) card)
    rw [image_image]
    refine Nat.cast_le.mpr (count_mono _ _ _ ?_)
    intro X _ Y _ same
    apply sample_same.mpr
    rintro ⟨i,j⟩ h
    by_cases he : ∃ t, i = Fin.castLE ha t
    · obtain ⟨t,rfl⟩ := he
      have e := sample_same.mp same (t,j) (hBA (mem_filter.mpr ⟨mem_univ _,h⟩))
      simpa only [Function.comp_apply,pad,Grid.coord_left] using e
    push_neg at he
    simp [pad,Matrix.mul_apply,Grid.coord,he]
  · exact raw_nonneg _ _

/-- A 4×2 obstruction propagates by zero padding in both directions.
It gives only a lower bound on larger thresholds. -/
theorem four_larger (hn : 4 ≤ n) (hm : 2 ≤ m)
    (h : Cores (n:=4) (fun _ => True)) (degree : FirstPositive n m 2 d) :
    5 ≤ d := by
  by_contra! less
  have size : d ≤ n*2 := by omega
  obtain ⟨c,hc,b⟩ := (fixed_positive_iff
    (size.trans (Nat.mul_le_mul_left n hm))).mp degree.1
  obtain ⟨u,hu,v⟩ := pad_test hm size hc b
  have ok := (fixed_positive_iff (show d ≤ 4*2 by omega)).mpr
    (pad_rows hn (by omega) hu v)
  exact less.not_ge ((four_cores.1.mpr h).2 ok)

end
end MatrixCompletion.Nonadaptive.Four
