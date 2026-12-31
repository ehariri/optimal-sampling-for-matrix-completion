import MatrixCompletion.FrProjectTriples

/-! # Simultaneous projective perturbations about a finite set of centers

Over each center z we use directions z + 1/w. For each nondegenerate row
pair, the reciprocal of the displacement of its ratio from the central
ratio is affine in w. Thus one common finite alphabet suffices for all
such reciprocal displacements, at constant loss. -/

namespace MatrixCompletion.Nonadaptive.Four.Diagonal
noncomputable section
open Classical Finset Projective

private def deriv (t : ℝ) : Fin 4 → ℝ := ![1,-t,1,t]

private theorem col_add (t z d : ℝ) (i : Fin 4) :
    col t (z+d) i = col t z i + deriv t i * d := by
  fin_cases i <;> norm_num [col,deriv] <;> ring

private def determinant (t z : ℝ) (i j : Fin 4) :=
  deriv t i * col t z j - deriv t j * col t z i

private theorem det_ne {t : ℝ} (ht : 0 < t ∧ t < 1/2)
    (z : ℝ) {i j : Fin 4} (ij : i < j) : determinant t z i j ≠ 0 := by
  obtain ⟨hp,hu⟩ := ht
  fin_cases i <;> fin_cases j <;> norm_num at ij <;>
    norm_num [determinant,col,deriv] <;> nlinarith

private def coeff (t z : ℝ) (i j : Fin 4) : ℝ × ℝ :=
  (col t z j ^ 2 / determinant t z i j,
    col t z j * deriv t j / determinant t z i j)

private theorem perturbed {t z w : ℝ}
    {i j : Fin 4} (nz : col t z j ≠ 0) (wn : w ≠ 0)
    (nh : col t (z + w⁻¹) j ≠ 0) :
    ratio i j t (z + w⁻¹) = ratio i j t z +
      ((coeff t z i j).1 * w + (coeff t z i j).2)⁻¹ := by
  have p : col t z j * w + deriv t j ≠ 0 := by
    rw [col_add] at nh
    have h := mul_ne_zero nh wn
    rwa [add_mul,mul_assoc,inv_mul_cancel₀ wn,mul_one] at h
  have e : (coeff t z i j).1 * w + (coeff t z i j).2 =
      col t z j * (col t z j * w + deriv t j) / determinant t z i j := by
    unfold coeff; dsimp; ring
  rw [e,inv_div]
  have eq (k : Fin 4) : col t (z + w⁻¹) k = (col t z k * w + deriv t k) / w := by
    rw [col_add]
    field_simp
  unfold ratio
  rw [eq,eq,div_div_div_cancel_right₀ wn]
  rw [← sub_eq_iff_eq_add',div_sub_div _ _ p nz,mul_comm (col t z j * w + deriv t j)]
  congr 1
  · unfold determinant
    ring
  · ring

private def jump (M w : ℝ) : ℝ := if w < 0 then w-M else w+M

private theorem far_affine (C : Finset (ℝ × ℝ)) (bad : Finset ℝ) (N : ℕ)
    {M : ℝ} (mp : 0 < M) :
    ∃ E A : Finset ℝ, N < E.card ∧ A.card ≤ 4 * E.card ∧
      (∀ e ∈ E, e ∉ bad ∧ M ≤ |e|) ∧
      ∀ f ∈ C, f.1 ≠ 0 → ∀ e ∈ E, f.1 * e + f.2 ∈ A := by
  let D := (C ×ˢ ({M,-M} : Finset ℝ)).image
    (fun v => (v.1.1,v.1.1*v.2+v.1.2))
  let H := (bad ×ˢ ({M,-M} : Finset ℝ)).image (fun p => p.1 - p.2)
  obtain ⟨E,A,sz,cost,ok,aff⟩ := small_affine D H N
  have inj : Function.Injective (jump M) := by
    intro a b e
    unfold jump at e
    split_ifs at e <;> linarith
  have step (w : ℝ) : ∃ d ∈ ({M,-M} : Finset ℝ), jump M w = w+d := by
    unfold jump
    split
    · exact ⟨-M,by simp,sub_eq_add_neg ..⟩
    · exact ⟨M,by simp,rfl⟩
  refine ⟨E.image (jump M),A,by rwa [card_image_of_injective _ inj],
    by rwa [card_image_of_injective _ inj],?_,?_⟩
  · intro e he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    constructor
    · intro hb
      obtain ⟨d,hd,eq⟩ := step w
      exact ok w hw (mem_image.mpr ⟨(jump M w,d),mem_product.mpr ⟨hb,hd⟩,
        by dsimp; rw [eq,add_sub_cancel_right]⟩)
    · unfold jump
      split
      · rw [abs_of_neg (by linarith : w-M < 0)]
        linarith
      · rw [abs_of_pos (by linarith : 0 < w+M)]
        linarith
  · intro f hf nz e he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    obtain ⟨d,hd,eq⟩ := step w
    rw [eq,show f.1 * (w+d) + f.2 = f.1*w+(f.1*d+f.2) by ring]
    exact aff _ (mem_image.mpr ⟨(f,d),mem_product.mpr ⟨hf,hd⟩,rfl⟩) nz w hw

private theorem separation (D : Finset ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ D, ∀ y ∈ D, ∀ w w' : ℝ, M ≤ |w| → M ≤ |w'| →
      z+w⁻¹ = y+w'⁻¹ → z = y := by
  let S := (D ×ˢ D).image (fun p => 2 / |p.1 - p.2|)
  let M := 1 + ∑ x ∈ S, |x|
  have mp : 0 < M := by unfold M; positivity
  refine ⟨M,mp,?_⟩
  intro z hz y hy w v hw hv eq
  by_contra ne
  have hmem : 2 / |z-y| ∈ S := mem_image.mpr ⟨(z,y),mem_product.mpr ⟨hz,hy⟩,rfl⟩
  have hlt : 2 / |z-y| < M :=
    lt_of_le_of_lt ((le_abs_self _).trans
      (single_le_sum (f:=fun x : ℝ => |x|) (fun _ _ => abs_nonneg _) hmem)) (by unfold M; linarith)
  have lo : 2 / M < |z-y| := by
    rw [div_lt_iff₀ mp,mul_comm]
    exact (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))).mp hlt
  apply not_le.mpr lo
  rw [show z-y = v⁻¹-w⁻¹ by linarith]
  refine (abs_sub _ _).trans ?_
  rw [abs_inv,abs_inv]
  rw [show 2 / M = 1 / M + 1 / M by ring,← one_div,← one_div]
  exact add_le_add (one_div_le_one_div_of_le mp hv) (one_div_le_one_div_of_le mp hw)

def liftDir (b : ℝ × ℝ) (w : ℝ) := b.2 + w⁻¹

/-- Many disjoint perturbations of every center, avoiding a given finite set.
For each row pair the displaced ratio is its central value plus a member
of a common small set. -/
theorem pool (B : Finset (ℝ × ℝ))
    (good : ∀ b ∈ B, (0 < b.1 ∧ b.1 < 1/2) ∧ ∀ i, col b.1 b.2 i ≠ 0)
    (avoid : Finset ℝ) (N : ℕ) :
    ∃ E A : Finset ℝ, N < E.card ∧ A.card ≤ 4 * E.card ∧
      Set.InjOn (fun p : (ℝ × ℝ) × ℝ => (p.1.1,liftDir p.1 p.2)) (↑(B ×ˢ E) : Set _) ∧
      ∀ b ∈ B, ∀ w ∈ E, liftDir b w ∉ avoid ∧ (∀ i, col b.1 (liftDir b w) i ≠ 0) ∧
        ∀ i j, i < j → ∃ u ∈ A, ratio i j b.1 (liftDir b w) = ratio i j b.1 b.2 + u := by
  obtain ⟨M,mp,sep⟩ := separation (B.image Prod.snd)
  let C := (B ×ˢ (univ : Finset (Fin 4 × Fin 4))).image
    (fun p => coeff p.1.1 p.1.2 p.2.1 p.2.2)
  let H := (B ×ˢ avoid).image (fun p => (p.2-p.1.2)⁻¹)
  let G := (B ×ˢ (univ : Finset (Fin 4))).image (fun p =>
    -deriv p.1.1 p.2 / col p.1.1 p.1.2 p.2)
  obtain ⟨E,A,sz,cost,ok,box⟩ := far_affine C (H ∪ G) N mp
  refine ⟨E,A.image Inv.inv,sz,card_image_le.trans cost,?_,?_⟩
  · rintro ⟨⟨t,z⟩,w⟩ hw ⟨⟨s,y⟩,v⟩ hv eq
    obtain ⟨hb,ew⟩ := mem_product.mp hw
    obtain ⟨hc,ev⟩ := mem_product.mp hv
    obtain ⟨rfl,h⟩ := Prod.mk.inj eq
    have hz : z = y := sep _ (mem_image.mpr ⟨_,hb,rfl⟩) _ (mem_image.mpr ⟨_,hc,rfl⟩)
      w v (ok _ ew).2 (ok _ ev).2 h
    subst y
    have : w = v := inv_injective (add_left_cancel h : w⁻¹ = v⁻¹)
    rw [this]
  · intro b hb w hw
    obtain ⟨ht,nz⟩ := good b hb
    have wn := abs_pos.mp (mp.trans_le (ok w hw).2)
    have nh (i : Fin 4) : col b.1 (liftDir b w) i ≠ 0 := by
      intro h
      unfold liftDir at h
      rw [col_add] at h
      have e := congrArg (fun x => x*w) h
      dsimp at e
      rw [add_mul,mul_assoc,inv_mul_cancel₀ wn,mul_one,zero_mul] at e
      apply (ok w hw).1
      apply mem_union_right
      refine mem_image.mpr ⟨(b,i),mem_product.mpr ⟨hb,mem_univ _⟩,?_⟩
      dsimp
      rw [div_eq_iff (nz i),mul_comm w]
      linarith
    refine ⟨?_,nh,?_⟩
    · intro h
      apply (ok w hw).1
      apply mem_union_left
      refine mem_image.mpr ⟨(b,liftDir b w),mem_product.mpr ⟨hb,h⟩,?_⟩
      simp [liftDir]
    · intro i j ij
      have hc : coeff b.1 b.2 i j ∈ C :=
        mem_image.mpr ⟨(b,i,j),mem_product.mpr ⟨hb,mem_univ _⟩,rfl⟩
      have ne : (coeff b.1 b.2 i j).1 ≠ 0 :=
        div_ne_zero (pow_ne_zero _ (nz j)) (det_ne ht b.2 ij)
      exact ⟨_,mem_image_of_mem _ (box _ hc ne w hw),perturbed (nz j) wn (nh j)⟩

end
end MatrixCompletion.Nonadaptive.Four.Diagonal

