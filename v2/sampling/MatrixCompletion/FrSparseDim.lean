import MatrixCompletion.FrSparseBase

/-! # Dimension of a sparse chart derivative space

The pivot constraints bound the number of coordinates in the left
variation. To sharpen the bound for derivatives detected on few entries,
first span the light rows and only then extend to a spanning set of all
rows. The number of light basis rows pays for all long columns in the
left factor, by the greedy support property.
-/
namespace MatrixCompletion.Nonadaptive.FrSparse
noncomputable section
open Finset Classical Matrix Module

variable {n m r : ℕ} {U : Mat n r}

private def rowSpace (C : Mat n r) (I : Finset (Fin n)) :=
  Submodule.span ℝ (C '' (I : Set (Fin n)))

private theorem row_le (C : Mat n r) {I J : Finset (Fin n)} (sub : I ⊆ J) :
    rowSpace C I ≤ rowSpace C J :=
  Submodule.span_mono (Set.image_mono (coe_subset.mpr sub))

private theorem row_dim (C : Mat n r) (I : Finset (Fin n)) :
    finrank ℝ (rowSpace C I) ≤ I.card := by
  rw [rowSpace,← coe_image]
  exact (finrank_span_finset_le_card (R:=ℝ) _).trans card_image_le

private theorem extend_rows (C : Mat n r) (A B : Finset (Fin n))
    (sub : A ⊆ B) (ind : finrank ℝ (rowSpace C A) = A.card) :
    ∃ J, A ⊆ J ∧ J ⊆ B ∧ finrank ℝ (rowSpace C J) = J.card ∧
      rowSpace C J = rowSpace C B := by
  let F := B.powerset.filter (fun T => A ⊆ T ∧ finrank ℝ (rowSpace C T) = T.card)
  have mem : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr sub,Subset.rfl,ind⟩
  obtain ⟨J,hj,maximal⟩ := exists_max_image F card ⟨A,mem⟩
  obtain ⟨h,jA,jd⟩ := mem_filter.mp hj
  have jb : J ⊆ B := mem_powerset.mp h
  refine ⟨J,jA,jb,jd,le_antisymm (row_le C jb) ?_⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  by_contra bad
  have fresh : i ∉ J := fun hin => bad (Submodule.subset_span ⟨i,hin,rfl⟩)
  have old := subset_insert i J
  have lt : rowSpace C J < rowSpace C (insert i J) :=
    lt_of_le_not_ge (row_le C old) (fun le =>
      bad (le (Submodule.subset_span ⟨i,mem_insert_self _ _,rfl⟩)))
  have dim := Submodule.finrank_lt_finrank_of_lt lt
  have inF : insert i J ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi jb),jA.trans old,
      (row_dim C _).antisymm ?_⟩
    rw [card_insert_of_notMem fresh,← jd]
    exact dim
  have lt' := maximal _ inF
  rw [card_insert_of_notMem fresh] at lt'
  omega

private theorem basis_rows (C : Mat n r) (L : Finset (Fin n)) :
    ∃ I J : Finset (Fin n), I ⊆ L ∧ I ⊆ J ∧
      finrank ℝ (rowSpace C L) = I.card ∧ J.card ≤ r ∧ rowSpace C J = rowSpace C univ := by
  obtain ⟨I,_,il,ind,eq⟩ := extend_rows C ∅ L (empty_subset _) (by simp [rowSpace])
  obtain ⟨J,sub,_,ind',all⟩ := extend_rows C I univ (subset_univ _) ind
  refine ⟨I,J,il,sub,eq ▸ ind,?_,all⟩
  rw [← ind']
  simpa only [finrank_pi,Fintype.card_fin] using (rowSpace C J).finrank_le

private theorem coord_bound (W : Submodule ℝ (Mat n m)) (S : Sample n m)
    (zero : ∀ X ∈ W, (∀ e ∈ S, X e.1 e.2 = 0) → X = 0) :
    finrank ℝ W ≤ S.card := by
  let f : W →ₗ[ℝ] (↥S → ℝ) := {
    toFun := fun X e => X.val e.val.1 e.val.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply zero _ (W.sub_mem x.property y.property)
    intro e he
    exact sub_eq_zero.mpr (congrFun eq ⟨e,he⟩)
  simpa only [finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective inj

private def leftMap (Y : Mat r m) (n : ℕ) : Mat n r →ₗ[ℝ] Mat n m where
  toFun D := D*Y
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

private def rightMap (C : Mat n r) (m : ℕ) : Mat r m →ₗ[ℝ] Mat n m where
  toFun E := C*E
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

private def allowed (P : Sparse U) (j : Fin r) :=
  (supp P.C j).erase (P.pivot j)

private def free (P : Sparse U) : Submodule ℝ (Mat n r) where
  carrier := {D | ∀ i j, i ∉ allowed P j → D i j = 0}
  add_mem' := by
    intro X Y hX hY i j hi
    rw [Matrix.add_apply,hX i j hi,hY i j hi,add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := by
    intro c X hX i j hi
    rw [Matrix.smul_apply,hX i j hi,smul_zero]

private theorem free_bound (P : Sparse U) :
    finrank ℝ (free P) ≤ ∑ j, (allowed P j).card := by
  let f (j : Fin r) := allowed P j ×ˢ ({j} : Finset _)
  refine (coord_bound _ (univ.biUnion f) ?_).trans (card_biUnion_le.trans_eq ?_)
  · intro D hD h
    ext i j
    by_cases hi : i ∈ allowed P j
    · exact h (i,j) (mem_biUnion.mpr
        ⟨j,mem_univ _,mem_product.mpr ⟨hi,mem_singleton_self _⟩⟩)
    · exact hD i j hi
  · simp [f]

private theorem dim_sum (W A B : Submodule ℝ (Mat n m)) (le : W ≤ A ⊔ B) :
    finrank ℝ W ≤ finrank ℝ A + finrank ℝ (W ⊓ B : Submodule ℝ (Mat n m)) := by
  have sub : W ⊔ B ≤ A ⊔ B := sup_le le le_sup_right
  have h := Submodule.finrank_mono sub
  have a := Submodule.finrank_sup_add_finrank_inf_eq W B
  have b := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

private theorem row_cost (C : Mat n r) (W : Submodule ℝ (Mat n m))
    (S : Sample n m) (J : Finset (Fin n)) (all : rowSpace C J = rowSpace C univ)
    (suppW : ∀ X ∈ W, ∀ i j, (i,j) ∉ S → X i j = 0) :
    finrank ℝ (W ⊓ LinearMap.range (rightMap C m) : Submodule ℝ (Mat n m)) ≤
      ∑ i ∈ J, (S.filter fun e => e.1 = i).card := by
  rw [sum_card_fiberwise_eq_card_filter S J Prod.fst]
  apply coord_bound
  rintro X ⟨hX,E,rfl⟩ h
  have zero (i : Fin n) (hi : i ∈ J) : E.vecMulLinear (C i) = 0 := by
    funext j
    by_cases mem : (i,j) ∈ S
    · exact h (i,j) (mem_filter.mpr ⟨mem,hi⟩)
    · exact suppW _ hX i j mem
  have ker : rowSpace C J ≤ LinearMap.ker E.vecMulLinear := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact zero i hi
  rw [all] at ker
  ext i j
  exact congrFun (show E.vecMulLinear (C i) = 0 from
    ker (Submodule.subset_span ⟨i,mem_univ _,rfl⟩)) j

private theorem decompose (P : Sparse U) (Y : Mat r m) (W : Submodule ℝ (Mat n m))
    (repr : ∀ X ∈ W, ∃ (D : Mat n r) (E : Mat r m), X = D * Y + P.C * E ∧
      (∀ i j, P.C i j = 0 → D i j = 0) ∧ (∀ j, D (P.pivot j) j = 0)) :
    finrank ℝ W ≤ (∑ j, (allowed P j).card) +
      finrank ℝ (W ⊓ LinearMap.range (rightMap P.C m) : Submodule ℝ (Mat n m)) := by
  have le : W ≤ (free P).map (leftMap Y n) ⊔ LinearMap.range (rightMap P.C m) := by
    intro X hX
    obtain ⟨D,E,rfl,suppD,piv⟩ := repr X hX
    refine Submodule.mem_sup.mpr ⟨D*Y,⟨D,?_,rfl⟩,P.C*E,⟨E,rfl⟩,rfl⟩
    intro i j hi
    by_cases hp : i = P.pivot j
    · rw [hp,piv]
    · apply suppD
      by_contra ne
      exact hi (mem_erase.mpr ⟨hp,mem_filter.mpr ⟨mem_univ _,ne⟩⟩)
  exact (dim_sum W _ _ le).trans
    (Nat.add_le_add_right ((Submodule.finrank_map_le _ _).trans (free_bound P)) _)

private theorem full_bound (P : Sparse U) (W : Submodule ℝ (Mat n m)) (hrn : r ≤ n) :
    (∑ j, (allowed P j).card) +
      finrank ℝ (W ⊓ LinearMap.range (rightMap P.C m) : Submodule ℝ (Mat n m)) ≤
        r*(n+m-r) := by
  have first : (∑ j, (allowed P j).card) ≤ r*(n-r) := by
    calc
      _ ≤ ∑ _ : Fin r, (n-r) := by
        refine sum_le_sum fun j _ => ?_
        have h := P.size j
        rw [allowed,card_erase_of_mem (show P.pivot j ∈ supp P.C j from (P.first j).1)]
        omega
      _ = _ := by simp
  have second : finrank ℝ (LinearMap.range (rightMap P.C m)) ≤ r*m := by
    simpa [Mat,finrank_matrix] using LinearMap.finrank_range_le (rightMap P.C m)
  refine (Nat.add_le_add first ((Submodule.finrank_mono inf_le_right).trans second)).trans_eq ?_
  rw [← Nat.mul_add,show n-r+m = n+m-r by omega]

private def count (S : Sample n m) (i : Fin n) :=
  (S.filter fun e => e.1 = i).card

private def heavy (S : Sample n m) :=
  univ.filter fun i => Real.sqrt (S.card:ℝ) < (count S i:ℝ)

private theorem heavy_bound (S : Sample n m) :
    ((heavy S).card:ℝ) ≤ Real.sqrt S.card := by
  by_cases nil : S = ∅
  · simp [nil,heavy,count]
  have pos : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr nil)
  have total : (∑ i, count S i) = S.card := by
    unfold count
    rw [sum_card_fiberwise_eq_card_filter S univ Prod.fst]
    simp
  apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr pos)).mp
  rw [Real.mul_self_sqrt pos.le]
  calc
    _ = ∑ _ ∈ heavy S, Real.sqrt (S.card:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ heavy S, (count S i:ℝ) := sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
    _ ≤ ∑ i, (count S i:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    _ = _ := by exact_mod_cast total

private theorem left_count (P : Sparse U) (S : Sample n m) (I : Finset (Fin n))
    (dim : finrank ℝ (rowSpace P.C (heavy S)ᶜ) = I.card) :
    ((∑ j, (allowed P j).card : ℕ):ℝ) ≤ I.card*(n:ℝ) + r*Real.sqrt S.card := by
  let J := univ.filter fun j => (heavy S).card < (supp P.C j).card
  have thin : J.card ≤ I.card := by
    rw [← dim,rowSpace,coe_compl]
    exact P.thin _
  have bound (j) : (allowed P j).card ≤ (supp P.C j).card := card_le_card (erase_subset _ _)
  have ub : (∑ j ∈ J, (allowed P j).card) ≤ I.card*n := by
    calc
      _ ≤ ∑ _ ∈ J, n := sum_le_sum fun j _ =>
        (bound j).trans ((card_le_univ _).trans_eq (Fintype.card_fin n))
      _ = J.card*n := by simp
      _ ≤ _ := Nat.mul_le_mul_right n thin
  have lb : (∑ j ∈ univ \ J, (allowed P j).card) ≤ r*(heavy S).card := by
    calc
      _ ≤ ∑ _ ∈ univ \ J, (heavy S).card := by
        refine sum_le_sum fun j hj => (bound j).trans (le_of_not_gt fun gt => ?_)
        exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,gt⟩)
      _ = (univ \ J).card*(heavy S).card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin r))
  rw [← sum_sdiff (subset_univ J),Nat.cast_add,add_comm]
  refine add_le_add (by exact_mod_cast ub) ((Nat.cast_le.mpr lb).trans ?_)
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (heavy_bound S) (Nat.cast_nonneg _)

private theorem right_count (S : Sample n m) (hmn : m ≤ n) (I J : Finset (Fin n))
    (il : I ⊆ (heavy S)ᶜ) (ij : I ⊆ J) (jr : J.card ≤ r) :
    ((∑ i ∈ J, count S i : ℕ):ℝ) ≤ ((r:ℝ)-I.card)*n + r*Real.sqrt S.card := by
  have light : ((∑ i ∈ I, count S i : ℕ):ℝ) ≤ r*Real.sqrt S.card := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ I, Real.sqrt (S.card:ℝ) := by
        refine sum_le_sum fun i hi => le_of_not_gt fun bad => ?_
        exact (mem_compl.mp (il hi)) (mem_filter.mpr ⟨mem_univ _,bad⟩)
      _ = I.card*Real.sqrt (S.card:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((card_le_card ij).trans jr)) (Real.sqrt_nonneg _)
  have rest : (∑ i ∈ J \ I, count S i) ≤ (r-I.card)*n := by
    calc
      _ ≤ ∑ _ ∈ J \ I, n := by
        refine sum_le_sum fun i _ => ?_
        have sub : (S.filter fun e => e.1 = i) ⊆
            ({i} : Finset _) ×ˢ (univ : Finset (Fin m)) :=
          fun _ he => mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp he).2, mem_univ _⟩
        exact (card_le_card sub).trans (by simpa using hmn)
      _ = (J \ I).card*n := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by rw [card_sdiff_of_subset ij]; omega)
  rw [← sum_sdiff ij,Nat.cast_add,← Nat.cast_sub ((card_le_card ij).trans jr)]
  exact add_le_add (by exact_mod_cast rest) light

/-- Both dimension bounds apply to any subspace admitting the indicated
derivative representation. The representation need not be chosen linearly. -/
theorem bounds (P : Sparse U) (Y : Mat r m) (W : Submodule ℝ (Mat n m)) (S : Sample n m)
    (hrn : r ≤ n) (hmn : m ≤ n)
    (suppW : ∀ X ∈ W, ∀ i j, (i,j) ∉ S → X i j = 0)
    (repr : ∀ X ∈ W, ∃ (D : Mat n r) (E : Mat r m), X = D * Y + P.C * E ∧
      (∀ i j, P.C i j = 0 → D i j = 0) ∧ (∀ j, D (P.pivot j) j = 0)) :
    finrank ℝ W ≤ r*(n+m-r) ∧
      (finrank ℝ W : ℝ) ≤ (r:ℝ)*n + 2*r*Real.sqrt S.card := by
  have base := decompose P Y W repr
  refine ⟨base.trans (full_bound P W hrn),?_⟩
  obtain ⟨I,J,il,ij,dim,jr,all⟩ := basis_rows P.C (heavy S)ᶜ
  have rc : finrank ℝ (W ⊓ LinearMap.range (rightMap P.C m) : Submodule ℝ (Mat n m)) ≤
      ∑ i ∈ J, count S i := row_cost P.C W S J all suppW
  have low := base.trans (Nat.add_le_add_left rc _)
  refine (Nat.cast_le.mpr low).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add (left_count P S I dim) (right_count S hmn I J il ij jr)).trans_eq (by ring)

end
end MatrixCompletion.Nonadaptive.FrSparse
