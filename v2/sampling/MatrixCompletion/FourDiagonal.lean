import MatrixCompletion.FourDiagonalLift

/-! # Paired masks following a fixed symmetry cannot suffice

Even with all six pairs represented in each column, a law fails if
one Klein-four symmetry always identifies the observed pairs. -/

namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset

/-- The identity and the three double transpositions on four rows. -/
def Klein (σ : Fin 4 → Fin 4) : Prop :=
  σ = id ∨ σ = ![2,3,0,1] ∨ σ = ![3,2,1,0] ∨ σ = ![1,0,3,2]

private theorem symmetry {σ : Fin 4 → Fin 4} (hs : Klein σ) :
    ∃ (g : ℝ → ℝ) (s : Fin 4 → ℝ), (∀ i, s i ≠ 0) ∧
      ∀ x : ℝ, x ≠ 0 → ∀ t : ℝ, ∃ k : ℝ, k ≠ 0 ∧
        ∀ i : Fin 4, col t (g x) i = s i * col t x (σ i) * k := by
  rcases hs with rfl|rfl|rfl|rfl
  · refine ⟨id,fun _ => 1,fun _ => one_ne_zero,fun x _ t => ⟨1,one_ne_zero,?_⟩⟩
    simp
  · refine ⟨fun x => -x,![-1,1,-1,1],?_,fun x _ t => ⟨1,one_ne_zero,?_⟩⟩
    · intro i; fin_cases i <;> norm_num
    · intro i
      fin_cases i
      · change -x+t=(-1)*(x-t)*1; ring
      · change 1-t*(-x)=1*(1+t*x)*1; ring
      · change -x-t=(-1)*(x+t)*1; ring
      · change 1+t*(-x)=1*(1-t*x)*1; ring
  · refine ⟨fun x => x⁻¹,fun _ => 1,fun _ => one_ne_zero,
      fun x hx t => ⟨x⁻¹,inv_ne_zero hx,?_⟩⟩
    intro i
    fin_cases i
    · change x⁻¹+t=1*(1+t*x)*x⁻¹; field_simp
    · change 1-t*x⁻¹=1*(x-t)*x⁻¹; field_simp
    · change x⁻¹-t=1*(1-t*x)*x⁻¹; field_simp
    · change 1+t*x⁻¹=1*(x+t)*x⁻¹; field_simp
  · refine ⟨fun x => -x⁻¹,![-1,1,-1,1],?_,fun x hx t => ⟨x⁻¹,inv_ne_zero hx,?_⟩⟩
    · intro i; fin_cases i <;> norm_num
    · intro i
      fin_cases i
      · change -x⁻¹+t=(-1)*(1-t*x)*x⁻¹; field_simp; ring
      · change 1-t*(-x⁻¹)=1*(x+t)*x⁻¹; field_simp; ring
      · change -x⁻¹-t=(-1)*(1+t*x)*x⁻¹; field_simp; ring
      · change 1+t*(-x⁻¹)=1*(x-t)*x⁻¹; field_simp; ring

private theorem oriented {a b i j : Fin 4} (ij : i < j)
    (eq : ({a,b} : Finset _) = {i,j}) (t x : ℝ) :
    ratio a b t x = if a = i then ratio i j t x else (ratio i j t x)⁻¹ := by
  have h : i = a ∨ i = b := by
    have hi : i ∈ ({a,b} : Finset _) := eq.symm ▸ mem_insert_self ..
    simpa using hi
  have k : j = a ∨ j = b := by
    have hj : j ∈ ({a,b} : Finset _) := eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    simpa using hj
  rcases h with rfl|rfl <;> rcases k with rfl|rfl
  · exact False.elim (lt_irrefl _ ij)
  · rw [if_pos rfl]
  · rw [if_neg ij.ne',ratio,ratio,inv_div]
  · exact False.elim (lt_irrefl _ ij)

/-- All six paired tests along any one Klein-four symmetry, together
with every unbalanced test, admit simultaneous compression. -/
theorem sparse_symmetry {σ : Fin 4 → Fin 4} (hs : Klein σ) :
    SparsePairs (fun i j u v => ({σ u,σ v} : Finset _) = {i,j}) := by
  apply inflate_pairs
  intro K kp
  obtain ⟨B,A,ab,ane,slopes,props⟩ := rational_pool (K+1)
  let Z := B.filter (fun b => b.2 = 0)
  let P := B.filter (fun b => b.2 ≠ 0)
  have zle : Z.card ≤ A.card := by
    have inj : Set.InjOn Prod.fst (↑Z : Set (ℝ × ℝ)) := by
      intro x hx y hy e
      exact Prod.ext e ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    rw [← card_image_of_injOn inj]
    exact (card_le_card (image_mono _ (filter_subset _ _))).trans slopes
  have ah : K * A.card < P.card := by
    have sz : (Z.card:ℝ) + P.card = B.card := by
      exact_mod_cast filter_card_add_filter_neg_card_eq_card (s:=B) (fun b => b.2 = 0)
    linarith only [sz,(Nat.cast_le (α:=ℝ)).mpr zle,ab]
  have pn : P.Nonempty := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp
    (lt_of_le_of_lt (by positivity) ah))
  obtain ⟨g,s,snz,act⟩ := symmetry hs
  let f (b : ℝ × ℝ) : Triple := (b.1,b.2,g b.2)
  have inj : Function.Injective f := Function.LeftInverse.injective
    (show Function.LeftInverse leftDir f from fun _ => rfl)
  refine ⟨P.image f,pn.image _,?_,?_⟩
  · intro d hd
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    obtain ⟨mem,nz⟩ := mem_filter.mp hb
    obtain ⟨ht,ok,_⟩ := props b mem
    obtain ⟨k,knz,hk⟩ := act b.2 nz b.1
    refine ⟨ht,ok,fun i => ?_⟩
    change col b.1 (g b.2) i ≠ 0
    rw [hk]
    exact mul_ne_zero (mul_ne_zero (snz _) (ok _)) knz
  · intro i j u v ij _ edge
    let enc (z : ℝ) := (z,s u / s v * (if σ u = i then z else z⁻¹))
    have sub : (P.image f).image (pairs i j u v) ⊆ A.image enc := by
      intro d hd
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      obtain ⟨mem,nz⟩ := mem_filter.mp hb
      obtain ⟨k,knz,hk⟩ := act b.2 nz b.1
      refine mem_image.mpr ⟨_,(props b mem).2.2 i j,Prod.ext rfl ?_⟩
      change s u / s v * (if σ u = i then ratio i j b.1 b.2 else (ratio i j b.1 b.2)⁻¹) =
        ratio u v b.1 (g b.2)
      rw [← oriented ij edge]
      unfold ratio
      rw [hk,hk,mul_div_mul_right _ _ knz,div_mul_div_comm]
    rw [card_image_of_injective _ inj]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)) kp.le) ah

end
end MatrixCompletion.Nonadaptive.Four

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Finset Leverage Four

/-- A positive four-entry law at the flat profile must escape every
fixed Klein-four identification of the two row pairs. -/
theorem four_entry_symmetry {w : Weight 4 2} {δ : ℝ} (hd : δ < 1)
    (hw : IsLaw w) (fixed : Fixed w 4) (ok : Solves 2 δ (flat 4 2 2) w)
    (σ : Fin 4 → Fin 4) (hs : Klein σ) :
    ∃ Ω, 0 < w Ω ∧ (column Ω 0).card = 2 ∧ (column Ω 1).image σ ≠ column Ω 0 := by
  obtain ⟨Ω,i,j,u,v,h,ij,_,e,f,ne⟩ :=
    four_entry_forbidden hd hw fixed ok (sparse_symmetry hs)
  refine ⟨Ω,h,?_,?_⟩
  · simp [e,ij.ne]
  · rwa [e,f,image_insert,image_singleton]

/-- In particular, some two-plus-two mask must use different row pairs. -/
theorem four_entry_off_diagonal {w : Weight 4 2} {δ : ℝ} (hd : δ < 1)
    (hw : IsLaw w) (fixed : Fixed w 4) (ok : Solves 2 δ (flat 4 2 2) w) :
    ∃ Ω, 0 < w Ω ∧ (column Ω 0).card = 2 ∧ column Ω 1 ≠ column Ω 0 := by
  simpa using four_entry_symmetry hd hw fixed ok id (Or.inl rfl)

end
end MatrixCompletion.Nonadaptive
