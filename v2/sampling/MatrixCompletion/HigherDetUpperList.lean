import MatrixCompletion.HigherDetUpperPropagate

/-! # Finite lists from graph observations and one full row and column -/
namespace MatrixCompletion.Nonadaptive.HigherDet
noncomputable section
open Finset Classical Leverage
variable {n m p : ℕ} {u : Fin n → ℝ} {v : Fin m → ℝ} {H : Sample n m}
  {i a : Fin n} {j b : Fin m}

def signature {n : ℕ} (I : Finset (Fin n)) (x : Fin n → ℝ) (k : I) : Bool :=
  decide (0 ≤ x k)

private theorem read_signature {I : Finset (Fin n)} {x y : Fin n → ℝ}
    (h : signature I x = signature I y) (k) (hk : k ∈ I) : (0 ≤ x k) ↔ (0 ≤ y k) := by
  simpa [signature] using congrFun h ⟨k,hk⟩

private theorem recover_axis {X Y : Mat n m} {x y : Fin n → ℝ}
    {I : Finset (Fin n)} (hx : Axis X u i a j b x) (hy : Axis Y u i a j b y)
    (col : ∀ l, X l j = Y l j) (hit : X i b = Y i b) (anchor : X a b = Y a b)
    (eq : signature (insert i (insert a I)) x = signature (insert i (insert a I)) y) :
    ∀ k ∈ I, X k b = Y k b := by
  intro k hk
  exact axis_agree hx hy col hit anchor (read_signature eq i (by simp))
    (read_signature eq a (by simp)) (read_signature eq k (by simp [hk]))

/-- One bit per seed coordinate and four bits for the two pivot rows
and columns distinguish every member of the observation fiber. -/
theorem graph_list (g : HitGraph u v p H) (hi : 0 < u i) (hj : 0 < v j)
    (Z : Mat n m) :
    ∃ L : Finset (Mat n m), L.card ≤ 2^(3*p+4) ∧
      ∀ X : Mat n m, ∀ P : CompactSVD X 2, scores P = (u,v) →
        sampleProj (enriched H i j) X = Z → X ∈ L := by
  let ok (X : Mat n m) := (∃ P : CompactSVD X 2, scores P = (u,v)) ∧
    sampleProj (enriched H i j) X = Z
  let D := {X : Mat n m // ok X}
  by_cases empty : IsEmpty D
  · refine ⟨∅,by simp,fun X P e h => ?_⟩
    exact (empty.false (⟨X,⟨P,e⟩,h⟩ : D)).elim
  obtain ⟨ref⟩ := not_isEmpty_iff.mp empty
  have data (X Y : D) : SameData H i j X.val Y.val :=
    same_of_proj (X.property.2.trans Y.property.2.symm)
  have valid (X : D) : ∃ P : CompactSVD X.val 2, scores P = (u,v) := X.property.1
  choose P hP using valid
  obtain ⟨a,b,A,B,edge,nz,ha,hb,ar,bc⟩ := informative g (P ref) (hP ref) hi hj
  have nn (X : D) : minor X.val i j a b ≠ 0 := by
    rw [(data X ref).det edge]
    exact nz
  obtain ⟨I,J,ci,cj,run⟩ := seed g ha hb
  have axes (X : D) : ∃ x y, Axis X.val u i a j b x ∧ Axis X.val.transpose v j b i a y := by
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := make_axes (P X) i a j b (nn X)
    have eu : lev (P X).U = u := congrArg Prod.fst (hP X)
    have ev : lev (P X).V = v := congrArg Prod.snd (hP X)
    exact ⟨x,y,eu ▸ hx,ev ▸ hy⟩
  choose x y hx hy using axes
  let R := insert i (insert a I)
  let C := insert j (insert b J)
  let code (X : D) := (signature R (x X),signature C (y X))
  have inj : Function.Injective code := by
    intro X Y eq
    have e := data X Y
    have row := recover_axis (I := I) (hx X) (hx Y) e.col (e.row b) (e.edge _ _ edge)
      (congrArg Prod.fst eq)
    have col := recover_axis (I := J) (hy X) (hy Y) e.row (e.col a) (e.edge _ _ edge)
      (congrArg Prod.snd eq)
    apply Subtype.ext
    refine propagate (P X) (P Y) e edge (nn X) ?_ ?_ run row col
    · intro k hk
      obtain ⟨l,he,n⟩ := ar k hk
      exact ⟨l,he,by rwa [(data X ref).det he]⟩
    · intro l hl
      obtain ⟨k,he,n⟩ := bc l hl
      exact ⟨k,he,by rwa [(data X ref).det he]⟩
  haveI : Fintype D := Fintype.ofInjective code inj
  refine ⟨univ.image (fun X : D => X.val),?_,fun X Q e h =>
    mem_image.mpr ⟨⟨X,⟨Q,e⟩,h⟩,mem_univ _,rfl⟩⟩
  refine card_image_le.trans ?_
  rw [card_univ]
  refine (Fintype.card_le_of_injective code inj).trans ?_
  have rlim : R.card ≤ I.card + 2 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
  have clim : C.card ≤ J.card + 2 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end MatrixCompletion.Nonadaptive.HigherDet
