import MatrixCompletion.FourDiagonalBound
import MatrixCompletion.FourDiagonalPool

/-! # Passing from paired tests alone to the full collection of projective tests -/

namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Diagonal

/-- The centers may have equal column directions. Only the prescribed
paired ratios have to be small. Perturbation restores independence
and simultaneously controls the two three-plus-one tests. -/
theorem inflate_pairs {edges : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Prop}
    (small : ∀ K : ℝ, 0 < K → ∃ D : Finset Triple, D.Nonempty ∧
      (∀ a ∈ D, (0 < a.1 ∧ a.1 < 1/2) ∧ (∀ i, col a.1 a.2.1 i ≠ 0) ∧
        (∀ i, col a.1 a.2.2 i ≠ 0)) ∧
      ∀ i j u v, i < j → u < v → edges i j u v →
        K * (D.image (pairs i j u v)).card < D.card) : SparsePairs edges := by
  intro K kp
  obtain ⟨D,ne,ok,pr⟩ := small (16*K) (by positivity)
  obtain ⟨N,hn⟩ := exists_nat_gt K
  have dp := card_pos.mpr ne
  have goodL : ∀ b ∈ D.image leftDir, (0 < b.1 ∧ b.1 < 1/2) ∧ ∀ i, col b.1 b.2 i ≠ 0 := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact ⟨(ok _ ha).1,(ok _ ha).2.1⟩
  have goodR : ∀ b ∈ D.image rightDir, (0 < b.1 ∧ b.1 < 1/2) ∧ ∀ i, col b.1 b.2 i ≠ 0 := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact ⟨(ok _ ha).1,(ok _ ha).2.2⟩
  obtain ⟨E,U,he,hu,ein,xe⟩ := pool _ goodL ∅ N
  let X := (D ×ˢ E).image (fun p => liftDir (leftDir p.1) p.2)
  obtain ⟨F,V,hf,hv,fin,yf⟩ := pool _ goodR X N
  have ep : 0 < E.card := (Nat.zero_le N).trans_lt he
  have fp : 0 < F.card := (Nat.zero_le N).trans_lt hf
  let g (p : Triple × ℝ × ℝ) : Triple :=
    (p.1.1, liftDir (leftDir p.1) p.2.1, liftDir (rightDir p.1) p.2.2)
  let T := (D ×ˢ E ×ˢ F).image g
  have inj : Set.InjOn g (↑(D ×ˢ E ×ˢ F) : Set _) := by
    rintro ⟨a,w,p⟩ h ⟨b,v,q⟩ k eq
    obtain ⟨ha,hwp⟩ := mem_product.mp h
    obtain ⟨hb,hvq⟩ := mem_product.mp k
    obtain ⟨hw,hp⟩ := mem_product.mp hwp
    obtain ⟨hv,hq⟩ := mem_product.mp hvq
    have L := ein (x₁:=(leftDir a,w)) (x₂:=(leftDir b,v))
      (mem_product.mpr ⟨mem_image_of_mem _ ha,hw⟩)
      (mem_product.mpr ⟨mem_image_of_mem _ hb,hv⟩) (congrArg leftDir eq)
    have R := fin (x₁:=(rightDir a,p)) (x₂:=(rightDir b,q))
      (mem_product.mpr ⟨mem_image_of_mem _ ha,hp⟩)
      (mem_product.mpr ⟨mem_image_of_mem _ hb,hq⟩) (congrArg rightDir eq)
    simp only [Prod.mk.injEq,leftDir,rightDir] at L R
    exact Prod.ext (Prod.ext L.1.1 (Prod.ext L.1.2 R.1.2)) (Prod.ext L.2 R.2)
  have size : (T.card:ℝ) = (D.card:ℝ) * (E.card * (F.card:ℝ)) := by
    unfold T
    rw [card_image_of_injOn inj,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  refine ⟨T,?_,?_,?_,?_,?_⟩
  · exact card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (by rw [size]; positivity))
  · intro t ht
    obtain ⟨⟨a,w,p⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨ha,hwp⟩ := mem_product.mp h
    obtain ⟨hw,hp⟩ := mem_product.mp hwp
    have l := xe _ (mem_image_of_mem _ ha) _ hw
    have r := yf _ (mem_image_of_mem _ ha) _ hp
    refine ⟨?_,l.2.1,r.2.1⟩
    intro e
    exact r.1 (mem_image.mpr ⟨(a,w),mem_product.mpr ⟨ha,hw⟩,e⟩)
  · have sub : T.image leftDir ⊆ (D ×ˢ E).image
        (fun p => (p.1.1,liftDir (leftDir p.1) p.2)) := by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      obtain ⟨⟨b,w,p⟩,h,rfl⟩ := mem_image.mp ha
      obtain ⟨hb,hwp⟩ := mem_product.mp h
      exact mem_image.mpr ⟨(b,w),mem_product.mpr ⟨hb,(mem_product.mp hwp).1⟩,rfl⟩
    have bh := (card_le_card sub).trans card_image_le
    rw [card_product] at bh
    rw [size,← mul_assoc,mul_comm K]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by exact_mod_cast bh)
      (hn.trans (Nat.cast_lt.mpr hf)) kp.le (by positivity)
  · have sub : T.image rightDir ⊆ (D ×ˢ F).image
        (fun p => (p.1.1,liftDir (rightDir p.1) p.2)) := by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      obtain ⟨⟨b,w,p⟩,h,rfl⟩ := mem_image.mp ha
      obtain ⟨hb,hwp⟩ := mem_product.mp h
      exact mem_image.mpr ⟨(b,p),mem_product.mpr ⟨hb,(mem_product.mp hwp).2⟩,rfl⟩
    have bh := (card_le_card sub).trans card_image_le
    rw [card_product] at bh
    rw [size,mul_comm (E.card:ℝ),← mul_assoc,mul_comm K]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by exact_mod_cast bh)
      (hn.trans (Nat.cast_lt.mpr he)) kp.le (by positivity)
  · intro i j u v ij uv edge
    let P := D.image (pairs i j u v)
    have sub : T.image (pairs i j u v) ⊆ (P ×ˢ U ×ˢ V).image
        (fun p => (p.1.1 + p.2.1,p.1.2 + p.2.2)) := by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      obtain ⟨⟨b,w,p⟩,h,rfl⟩ := mem_image.mp ha
      obtain ⟨hb,hwp⟩ := mem_product.mp h
      obtain ⟨hw,hp⟩ := mem_product.mp hwp
      obtain ⟨x,hx,ex⟩ := (xe _ (mem_image_of_mem _ hb) _ hw).2.2 i j ij
      obtain ⟨z,hz,ez⟩ := (yf _ (mem_image_of_mem _ hb) _ hp).2.2 u v uv
      exact mem_image.mpr ⟨(pairs i j u v b,x,z),mem_product.mpr
        ⟨mem_image_of_mem _ hb,mem_product.mpr ⟨hx,hz⟩⟩,Prod.ext ex.symm ez.symm⟩
    have bh := (card_le_card sub).trans card_image_le
    rw [card_product,card_product] at bh
    have ub := bh.trans (Nat.mul_le_mul_left P.card (Nat.mul_le_mul hu hv))
    rw [size]
    calc
      _ ≤ K * ((P.card:ℝ) * ((4*E.card) * (4*F.card))) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast ub) kp.le
      _ = 16*K*P.card * (E.card * (F.card:ℝ)) := by ring
      _ < _ := mul_lt_mul_of_pos_right (pr i j u v ij uv edge) (by positivity)

end
end MatrixCompletion.Nonadaptive.Four
