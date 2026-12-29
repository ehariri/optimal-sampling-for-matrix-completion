import MatrixCompletion.FrProjectBase

/-! # Padding and deleting a column of codimension one -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Finset Matrix Leverage Projective BorCodim
variable {n m r k : ℕ} {c : ℝ}
namespace Projective

private def colmap (n : ℕ) (f : Fin r → Fin m) : Entry n r → Entry n m :=
  fun e => (e.1,f e.2)

private theorem colmap_inj (n : ℕ) {f : Fin r → Fin m} (inj : Function.Injective f) :
    Function.Injective (colmap n f) :=
  by
    intro x y e
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    exact Prod.ext a (inj b)

open private Grid.pad_score Grid.pad_gram from MatrixCompletion.GridSquare in
/-- Zero columns can be discarded before applying the finite projection test. -/
theorem pad_test (hr : r ≤ m) (hk : k ≤ n*r) (hc : 0 < c)
    (large : ProjectionBound n m r k c) :
    ∃ d : ℝ, 0 < d ∧ ProjectionBound n r r k d := by
  have pos : (0:ℝ) < Fintype.card (Sample n m) := by exact_mod_cast Fintype.card_pos
  refine ⟨c/Fintype.card (Sample n m),by positivity,fun z F hf => ?_⟩
  let pad (X : Mat n r) := X * (Grid.coord hr).transpose
  have inj : Function.Injective pad := by
    intro X Y e
    ext i j
    simpa only [pad,Grid.coord_right] using congrFun (congrFun e i) (Fin.castLE hr j)
  have prof : InProfile r (z.1,lev (Grid.coord hr)) (F.image pad) := by
    intro Y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨S,hs⟩ := hf X hx
    have recn : pad X = S.U * diagonal S.σ * (Grid.coord hr * S.V).transpose := by
      unfold pad
      conv_lhs => lhs; rw [S.reconstruct]
      rw [Matrix.transpose_mul,Matrix.mul_assoc]
    have left := congrArg Prod.fst hs
    exact ⟨⟨S.U,Grid.coord hr*S.V,S.σ,S.orthU,Grid.pad_gram hr S.V S.orthV,S.positive,recn⟩,
      Prod.ext left
        (funext (Grid.pad_score hr S.V (Matrix.mul_eq_one_comm.mp S.orthV)))⟩
  have test := large _ _ prof
  rw [card_image_of_injective _ inj] at test
  let p (A : Sample n r) := A.card = k
  rw [div_mul_eq_mul_div,div_le_iff₀' pos]
  have raw_eq : (∑ A : Sample n r, if A.card = k then ((F.image (sampleProj A)).card : ℝ) else 0) = raw p F := by
    unfold raw
    exact sum_congr rfl fun A _ => by by_cases h : A.card = k <;> simp [p,h]
  rw [raw_eq]
  refine test.trans ?_
  apply sum_bound
  intro Ω
  split
  · next eq =>
    let f := colmap n (Fin.castLE hr)
    let B := univ.filter fun e => f e ∈ Ω
    have sub : B.image f ⊆ Ω := by
      intro e he
      obtain ⟨t,ht,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp ht).2
    have sz := card_le_card sub
    rw [card_image_of_injective _ (colmap_inj n (Fin.castLE_injective hr)),eq] at sz
    obtain ⟨A,hBA,_,card⟩ := exists_subsuperset_card_eq (subset_univ B) sz
      (by simpa [Entry] using hk)
    refine le_trans ?_ (image_le_raw (p:=p) F (Ω:=A) card)
    rw [image_image]
    refine Nat.cast_le.mpr (count_mono _ _ _ ?_)
    intro X _ Y _ same
    apply sample_same.mpr
    rintro ⟨i,j⟩ h
    by_cases he : ∃ t, j = Fin.castLE hr t
    · obtain ⟨t,rfl⟩ := he
      have e := sample_same.mp same (i,t) (hBA (mem_filter.mpr ⟨mem_univ _,h⟩))
      simpa only [Function.comp_apply,pad,Grid.coord_right] using e
    push_neg at he
    simp [pad,Matrix.mul_apply,Grid.coord,he]
  · exact raw_nonneg _ _

open private BorCodim.restore_frame from MatrixCompletion.BorCodim in
private theorem project_minor {X : Mat n m} (S : CompactSVD X r)
    {V : Mat m r} (h : BorGauge V)
    (same : S.V * S.V.transpose = V * V.transpose) :
    let Y := X.submatrix id h.I
    Y * h.A.transpose = X ∧ ∃ T : CompactSVD Y r, scores T = (lev S.U,fun _ => 1) := by
  let D := S.V.submatrix h.I id
  have restore : h.A * D = S.V := BorCodim.restore_frame h S.orthV same
  have unit : IsUnit D := Matrix.isUnit_of_left_inverse
    (show S.V.transpose * h.A * D = 1 by rw [Matrix.mul_assoc,restore,S.orthV])
  have eq : X.submatrix id h.I = S.U * (diagonal S.σ * D.transpose) := by
    conv_lhs => arg 1; rw [S.reconstruct]
    rw [← Matrix.mul_assoc]
    rfl
  dsimp only
  constructor
  · rw [eq,← Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.transpose_mul,restore]
    exact S.reconstruct.symm
  · rw [eq]
    exact full_scores S.orthU ((sigma_unit S).mul ((Matrix.isUnit_transpose _).mpr unit))

/-- Taking the pivot columns of the common right space gives a test of
the same size with right scores one. -/
private theorem reduce_sector {z : Scores n m} (F G : Finset (Mat n m)) (sub : G ⊆ F)
    (small : ProjectionBound n r r k c)
    (norm : ∀ X ∈ G, ∃ S : CompactSVD X r, scores S = z ∧
      ∀ Y ∈ G, ∃ T : CompactSVD Y r, scores T = z ∧
        T.V * T.V.transpose = S.V * S.V.transpose) :
    c * G.card ≤ (Fintype.card (Sample n r):ℝ) * raw (fun Ω => Ω.card = k) F := by
  rcases G.eq_empty_or_nonempty with empty|⟨Y,hy⟩
  · rw [empty,card_empty,Nat.cast_zero,mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (raw_nonneg _ _)
  obtain ⟨S,_,same⟩ := norm Y hy
  obtain ⟨g⟩ := bor_gauge S.V S.orthV
  let f (X : Mat n m) := X.submatrix id g.I
  have prop (X) (hx : X ∈ G) :
      f X * g.A.transpose = X ∧ ∃ T : CompactSVD (f X) r, scores T = (z.1,fun _ => 1) := by
    obtain ⟨T,ht,hg⟩ := same X hx
    have h : lev T.U = z.1 := congrArg Prod.fst ht
    have key := project_minor T g hg
    dsimp only at key
    rw [h] at key
    exact key
  have inj : Set.InjOn f (G : Set _) := fun X hx Z hz eq =>
    (prop X hx).1.symm.trans (by rw [eq,(prop Z hz).1])
  have gp : InProfile r (z.1,fun _ => 1) (G.image f) := by
    intro X hx
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp hx
    exact (prop Z hz).2
  have test := small _ _ gp
  rw [card_image_of_injOn inj] at test
  refine test.trans ?_
  apply sum_bound
  intro Ω
  split
  · next size =>
    let B := Ω.image (colmap n g.I)
    have card : B.card = k := (card_image_of_injective _ (colmap_inj n g.I.injective)).trans size
    refine le_trans ?_ (image_le_raw (p:=fun A => A.card = k) F (Ω:=B) card)
    rw [image_image]
    refine Nat.cast_le.mpr ((count_mono G _ (sampleProj B) ?_).trans
      (card_le_card (image_mono _ sub)))
    intro X _ Z _ eq
    apply sample_same.mpr
    exact fun e he => sample_same.mp eq _ (mem_image_of_mem _ he)
  · exact raw_nonneg _ _

/-- Codimension one allows finitely many right spaces at a profile. -/
theorem minor_test (hm : m ≤ r+1) (hc : 0 < c) (small : ProjectionBound n r r k c) :
    ∃ d : ℝ, 0 < d ∧ ProjectionBound n m r k d := by
  let A := Fintype.card (Fin m → Bool)
  let B := Fintype.card (Sample n r)
  have ap : 0 < A := Fintype.card_pos
  have bp : 0 < B := Fintype.card_pos
  refine ⟨c/(A*B),by positivity,fun z F good => ?_⟩
  choose S ok using good
  let f (X : Mat n m) := if hx : X ∈ F then frameCode z.2 (S X hx).V else (fun _ => false)
  let R := raw (fun Ω => Ω.card = k) F
  have sector (l) : c * (F.filter (fun X => f X = l)).card ≤ B * R := by
    refine reduce_sector (z:=z) F _ (filter_subset _ _) small ?_
    intro X hx
    obtain ⟨x,ax⟩ := mem_filter.mp hx
    refine ⟨S X x,ok _ x,fun Y hy => ?_⟩
    obtain ⟨y,ay⟩ := mem_filter.mp hy
    refine ⟨S Y y,ok _ y,frameCode_eq (z:=z.2) hm (S Y y).orthV (S X x).orthV
      (congrArg Prod.snd (ok _ y)) (congrArg Prod.snd (ok _ x)) ?_⟩
    simpa only [f,dif_pos x,dif_pos y] using ay.trans ax.symm
  have bnd := sum_le_sum (s:=univ) fun l _ => sector l
  rw [← mul_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,sum_const,nsmul_eq_mul] at bnd
  rw [div_mul_eq_mul_div,div_le_iff₀' (by positivity),mul_assoc]
  simp only [mem_univ,filter_true,card_univ] at bnd
  refine bnd.trans_eq ?_
  change (A:ℝ) * (B * R) = _
  congr 2
  unfold R raw
  exact sum_congr rfl fun Ω _ => by by_cases h : Ω.card = k <;> simp [h]

end Projective

/-- Adding a column to a full-column-rank experiment preserves the least
fixed observation count for positive uniform success. -/
theorem projective_padding {d e : ℕ} (hr : 0 < r) (hn : r+1 ≤ n)
    (small : FirstPositive n r r d) (large : FirstPositive n (r+1) r e) : d = e := by
  have room : d ≤ n*r := small.2 ⟨0,le_rfl,zero_lt_one,
    full_feasible .fixed (by omega) hr _ le_rfl⟩
  apply le_antisymm
  · by_contra! lt
    have fit := lt.le.trans room
    have bigger := fit.trans (Nat.mul_le_mul_left n (Nat.le_succ r))
    obtain ⟨c,hc,bd⟩ := (fixed_positive_iff bigger).mp large.1
    exact lt.not_ge (small.2 ((fixed_positive_iff fit).mpr (pad_test (Nat.le_succ r) fit hc bd)))
  · obtain ⟨c,hc,bd⟩ := (fixed_positive_iff room).mp small.1
    exact large.2 ((fixed_positive_iff (room.trans (Nat.mul_le_mul_left n (Nat.le_succ r)))).mpr
      (minor_test le_rfl hc bd))

end
end MatrixCompletion.Nonadaptive
