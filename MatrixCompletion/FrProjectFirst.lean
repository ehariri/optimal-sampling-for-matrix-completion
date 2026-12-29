import MatrixCompletion.FrProjectFour
import MatrixCompletion.FrProjectAffine

/-! # First-column slope coordinates for the star and matching cases -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Projective

/-- Up to a permutation, the two possible classes of pairs in the
restricted column. In the matching case the pairs are 02 and 13. -/
def allowed (star : Bool) (i j : Fin 4) : Prop :=
  if star then i = 0 else (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3)

def input (star : Bool) (t w : ℝ) := if star then w⁻¹-t else t*w

private def back (star : Bool) (t x : ℝ) := if star then (x+t)⁻¹ else x/t

private theorem back_input (star : Bool) (t w : ℝ) (ht : t ≠ 0) :
    back star t (input star t w) = w := by
  cases star <;> simp [back,input,ht]

theorem input_inj (star : Bool) {t : ℝ} (ht : t ≠ 0) : Function.Injective (input star t) :=
  Function.LeftInverse.injective (show Function.LeftInverse (back star t) (input star t)
    from fun w => back_input star t w ht)

private def coeff (star : Bool) (i j : Fin 4) (t : ℝ) : ℝ × ℝ :=
  if star then
    if j = 1 then (1+t^2,-t) else if j = 2 then (-2*t,1) else (1-t^2,t)
  else if i = 0 then (1,0) else (t^2,0)

private def post (star : Bool) (i : Fin 4) (u : ℝ) :=
  if star then u⁻¹ else if i = 0 then (u+1)/(u-1) else (1-u)/(1+u)

private theorem coeff_ne (star : Bool) (i j : Fin 4) (t : ℝ) (ht : 0 < t ∧ t < 1/2) :
    (coeff star i j t).1 ≠ 0 := by
  obtain ⟨hp,hl⟩ := ht
  unfold coeff
  split_ifs <;> dsimp <;> nlinarith

private theorem ratio_eq (star : Bool) (i j : Fin 4) (ij : i < j)
    (ok : allowed star i j) (t w : ℝ) (ht : 0 < t) (hw : w ≠ 0) :
    ratio i j t (input star t w) =
      post star i ((coeff star i j t).1*w+(coeff star i j t).2) := by
  cases star
  · simp only [allowed,Bool.false_eq_true,if_false] at ok
    rcases ok with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [ratio,input,post,coeff]
      rw [show t*w+t = t*(w+1) by ring,show t*w-t = t*(w-1) by ring]
      exact mul_div_mul_left _ _ ht.ne'
    · simp [ratio,input,post,coeff,pow_two,mul_assoc]
  · simp only [allowed,if_true] at ok
    subst i
    have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj with rfl|rfl|rfl <;>
      norm_num [ratio,input,post,coeff,show (2:Fin 4) ≠ 1 by decide,
        show (3:Fin 4) ≠ 1 by decide,show (3:Fin 4) ≠ 2 by decide] <;>
      rw [← inv_div,inv_inj] <;> field_simp <;> ring

private def forbidden (t : ℝ) : Finset ℝ := {-t,t,t⁻¹,-t⁻¹}

private theorem good_dir {t x : ℝ} (ht : 0 < t) (ok : x ∉ forbidden t) :
    ∀ i, col t x i ≠ 0 := by
  intro i
  simp only [forbidden,mem_insert,mem_singleton] at ok
  push_neg at ok
  obtain ⟨a,b,c,d⟩ := ok
  fin_cases i
  · change x+t ≠ 0
    exact fun h => a (by linarith)
  · change 1-t*x ≠ 0
    intro h
    apply c
    field_simp
    linarith
  · exact sub_ne_zero.mpr b
  · change 1+t*x ≠ 0
    intro h
    apply d
    field_simp
    linarith

theorem first_pool (star : Bool) (B : Finset (ℝ × ℝ)) (N : ℕ)
    (good : ∀ b ∈ B, (0 < b.1 ∧ b.1 < 1/2) ∧ (∀ i, col b.1 b.2 i ≠ 0)) :
    ∃ E A : Finset ℝ, N < E.card ∧ A.card ≤ 4 * E.card ∧
      (∀ b ∈ B, ∀ w ∈ E, valid b.1 (input star b.1 w) b.2) ∧
      ∀ i j, i < j → allowed star i j →
        ∃ D : Finset ℝ, D.card ≤ A.card ∧
          ∀ b ∈ B, ∀ w ∈ E, ratio i j b.1 (input star b.1 w) ∈ D := by
  let C := (B ×ˢ (univ : Finset (Fin 4 × Fin 4))).image
    (fun p => coeff star p.2.1 p.2.2 p.1.1)
  let bad := insert (0:ℝ) (B.biUnion fun b =>
    (insert b.2 (forbidden b.1)).image (back star b.1))
  obtain ⟨E,A,he,ha,avoid,box⟩ := small_affine C bad N
  refine ⟨E,A,he,ha,?_,?_⟩
  · intro b hb w hw
    obtain ⟨⟨ht,_⟩,hy⟩ := good b hb
    have ok : input star b.1 w ∉ insert b.2 (forbidden b.1) := by
      intro h
      apply avoid w hw
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨b,hb,mem_image.mpr
        ⟨_,h,back_input star b.1 w ht.ne'⟩⟩)
    simp only [mem_insert,not_or] at ok
    exact ⟨ok.1,good_dir ht ok.2,hy⟩
  · intro i j ij ok
    refine ⟨A.image (post star i),card_image_le,?_⟩
    intro b hb w hw
    have ht := (good b hb).1
    have wn : w ≠ 0 := fun e => avoid w hw (e ▸ mem_insert_self ..)
    rw [ratio_eq star i j ij ok _ _ ht.1 wn]
    apply mem_image_of_mem
    exact box _ (mem_image.mpr ⟨(b,i,j),mem_product.mpr ⟨hb,mem_univ _⟩,rfl⟩)
      (coeff_ne star i j _ ht) w hw

end
end MatrixCompletion.Nonadaptive.Four
