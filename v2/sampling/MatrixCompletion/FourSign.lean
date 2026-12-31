import MatrixCompletion.FrProjectScale

/-! # The 96 orthogonal sign pairs on the flat four-by-two profile

Every four-entry mask has at most sixteen observations on this family.
The cut therefore bounds the success of any randomized four-entry law by
one sixth, even for an unrestricted decoder.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Finset Leverage Projective

namespace Four
abbrev SignSet := Finset (Fin 4)

def polarity (A : SignSet) (i : Fin 4) : ℝ := if i ∈ A then -1 else 1

theorem pol_sq (A : SignSet) (i : Fin 4) : polarity A i * polarity A i = 1 := by
  unfold polarity; split <;> norm_num

theorem pol_ne (A : SignSet) (i : Fin 4) : polarity A i ≠ 0 :=
  left_ne_zero_of_mul ((pol_sq _ _).trans_ne one_ne_zero)

theorem pol_inj : Function.Injective polarity := by
  intro A B e
  ext i
  have h := congrFun e i
  constructor
  · intro a
    by_contra b
    norm_num [polarity,a,b] at h
  · intro b
    by_contra a
    norm_num [polarity,a,b] at h

def signTarget (p : SignSet × SignSet) : Mat 4 2 :=
  Matrix.of fun i j => if j = 0 then polarity p.1 i else polarity p.1 i * polarity p.2 i

theorem target_sq (p : SignSet × SignSet) (i : Fin 4) (j : Fin 2) :
    signTarget p i j * signTarget p i j = 1 := by
  simp only [signTarget,Matrix.of_apply]
  split
  · exact pol_sq ..
  rw [mul_mul_mul_comm,pol_sq,pol_sq,one_mul]

theorem signTarget_inj : Function.Injective signTarget := by
  rintro ⟨A,B⟩ ⟨C,D⟩ e
  have E (i j) := congrFun (congrFun e i) j
  have h : A = C := pol_inj (funext fun i => E i 0)
  subst C
  exact Prod.ext rfl (pol_inj (funext fun i => mul_left_cancel₀ (pol_ne A i) (E i 1)))

private theorem balanced_polarity {B : SignSet} (hb : B.card = 2) :
    ∑ i, polarity B i = 0 := by
  have e (i) : polarity B i = 1 - (if i ∈ B then (2:ℝ) else 0) := by
    unfold polarity; split <;> norm_num
  simp only [e,sum_sub_distrib,←sum_filter]
  have same : univ.filter (fun i : Fin 4 => i ∈ B) = B := by ext; simp
  norm_num [same,hb]

theorem signs_flat (p : SignSet × SignSet) (b : p.2.card = 2) :
    ∃ S : CompactSVD (signTarget p) 2, scores S = flat 4 2 2 := by
  let U : Mat 4 2 := Matrix.of fun i j => signTarget p i j / 2
  have sq (i j) : U i j * U i j = 1/4 := by
    simp only [U,Matrix.of_apply,div_mul_div_comm,target_sq]
    norm_num
  have prod (i) : U i 0 * U i 1 = polarity p.2 i / 4 := by
    change polarity p.1 i / 2 * (polarity p.1 i * polarity p.2 i / 2) = _
    rw [div_mul_div_comm,←mul_assoc,pol_sq,one_mul]
    norm_num
  have diag (j) : ∑ i, U i j * U i j = 1 := by norm_num [sq]
  have off : ∑ i, U i 0 * U i 1 = 0 := by
    simp only [prod,←sum_div,balanced_polarity b,zero_div]
  have gram : U.transpose * U = 1 := by
    ext j k
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply]
    fin_cases j <;> fin_cases k
    · exact diag 0
    · exact off
    · change ∑ i, U i 1 * U i 0 = 0
      simp_rw [mul_comm (U _ 1)]
      exact off
    · exact diag 1
  have recov : signTarget p = U * Matrix.diagonal (fun _ : Fin 2 => (2:ℝ)) *
      (1 : Mat 2 2).transpose := by
    ext i j
    simp [U]
  let S : CompactSVD (signTarget p) 2 :=
    ⟨U,1,fun _ => 2,gram,by simp,by norm_num,recov⟩
  refine ⟨S,Prod.ext ?_ (by rw [saturated_right]; norm_num [flat])⟩
  funext i
  change (∑ j, U i j ^ 2) = (2:ℝ)/4
  norm_num [pow_two,sq]

/-- Choose the first sign column arbitrarily. The second column
flips exactly two signs, yielding a second orthogonal direction. -/
def signTargets : Finset (Mat 4 2) :=
  (((univ : SignSet).powerset) ×ˢ (univ : SignSet).powersetCard 2).image signTarget

theorem signs_observed {F : Finset (Mat 4 2)}
    (sgn : ∀ X ∈ F, ∀ i j, X i j * X i j = 1) (Ω : Sample 4 2) :
    (F.image (sampleProj Ω)).card ≤ 2 ^ Ω.card := by
  let code (X : Mat 4 2) (e : Ω) := decide (X e.val.1 e.val.2 = 1)
  have imp (X) (hx : X ∈ F) (Y) (hy : Y ∈ F) (e : code X = code Y) :
      sampleProj Ω X = sampleProj Ω Y := by
    refine sample_same.mpr fun a ha => ?_
    have cmp : X a.1 a.2 = 1 ↔ Y a.1 a.2 = 1 :=
      decide_eq_decide.mp (congrFun e ⟨a,ha⟩)
    have val (Z) (hz : Z ∈ F) := sq_eq_one_iff.mp
      (show (Z a.1 a.2)^2 = 1 by rw [pow_two,sgn _ hz])
    rcases val X hx with h|h
    · exact h.trans (cmp.mp h).symm
    rcases val Y hy with g|g
    · exact (cmp.mpr g).trans g.symm
    exact h.trans g.symm
  refine (count_mono F _ code imp).trans ((card_le_univ _).trans ?_)
  simp

end Four
open Four

theorem four_signs : signTargets.card = 96 ∧ InProfile 2 (flat 4 2 2) signTargets ∧
    ∀ Ω : Sample 4 2, Ω.card = 4 → (signTargets.image (sampleProj Ω)).card ≤ 16 := by
  refine ⟨?_,?_,?_⟩
  · unfold signTargets
    rw [card_image_of_injective _ signTarget_inj,card_product,card_powerset,card_powersetCard,
      card_univ,Fintype.card_fin]
    decide
  · intro X hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact signs_flat p (mem_powersetCard.mp (mem_product.mp hp).2).2
  · intro Ω h
    have sq (X) (hx : X ∈ signTargets) (i j) : X i j * X i j = 1 := by
      obtain ⟨p,_,rfl⟩ := mem_image.mp hx
      exact target_sq ..
    exact (signs_observed sq Ω).trans (by rw [h]; decide)

/-- Universal success upper bound on the flat profile, including
arbitrary mixtures of all four-entry masks. -/
theorem four_sign_bound {w : Weight 4 2} {δ : ℝ} (hw : IsLaw w)
    (fixed : Fixed w 4) (ok : Solves 2 δ (flat 4 2 2) w) :
    1 - δ ≤ 1/6 := by
  obtain ⟨card,prof,bnd⟩ := four_signs
  have h := ok.cut signTargets prof
  have e : (1-δ) * signTargets.card ≤ ∑ Ω, w Ω * 16 := by
    refine h.trans (sum_le_sum fun Ω _ => ?_)
    by_cases nz : w Ω = 0
    · rw [nz,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast bnd Ω (fixed Ω nz)) (hw.1 Ω)
  rw [←sum_mul,hw.2,card] at e
  norm_num at e
  linarith

end
end MatrixCompletion.Nonadaptive
