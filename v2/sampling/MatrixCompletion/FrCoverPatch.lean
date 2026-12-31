import MatrixCompletion.FrCoverPerturb
import MatrixCompletion.BorLower

/-! # A full-dimensional smooth family with common upper bounds

Choose orthonormal flat frames U,V. The free variables are the entries
of a core C and perturbations of each frame in the orthogonal complement
of its column space. Multiplication by Uᵀ and V recovers the core, and
then the two perturbed frames are recovered by inversion.
-/
namespace MatrixCompletion.Nonadaptive.FrCover
noncomputable section
open Classical Minimax BorPatch Filter Topology Module Leverage
open scoped Matrix.Norms.Operator
variable {n m r d : ℕ} {α : ℝ}

private abbrev Params (n m r : ℕ) := Mat n r × Mat m r × Mat r r

private def constraint (U : Mat n r) (V : Mat m r) :
    Params n m r →ₗ[ℝ] Mat r r × Mat r r where
  toFun p := (U.transpose * p.1,V.transpose * p.2.1)
  map_add' := by intros; simp [Matrix.mul_add]
  map_smul' := by intros; simp [Matrix.mul_smul]

private theorem parametrization (U : Mat n r) (V : Mat m r)
    (hd : d = r*(n+m-r)) :
    ∃ L : PatchDomain d →L[ℝ] Params n m r,
      Function.Injective L ∧ ∀ x, U.transpose * (L x).1 = 0 ∧ V.transpose * (L x).2.1 = 0 := by
  let f := constraint U V
  have room : d ≤ finrank ℝ (LinearMap.ker f) := by
    have a := LinearMap.finrank_range_add_finrank_ker f
    have b := Submodule.finrank_le (LinearMap.range f)
    simp only [Params, Mat, finrank_prod, finrank_matrix, Fintype.card_fin,
      finrank_self, mul_one] at a b ⊢
    rw [hd, Nat.mul_sub, Nat.mul_add, Nat.mul_comm r n, Nat.mul_comm r m]
    omega
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank room
  let J := (Fintype.linearCombination ℝ v).toContinuousLinearMap
  let L := (LinearMap.ker f).subtypeL.comp J
  refine ⟨L,fun x y e => hv.fintypeLinearCombination_injective (Subtype.ext e),fun x => ?_⟩
  have h := LinearMap.mem_ker.mp (J x).property
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

private theorem smooth_entries {A : PatchDomain d → Mat n r}
    (h : ContDiff ℝ 1 A) : Smooth Set.univ A :=
  fun i j => ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.comp h).contDiffOn

private theorem side_slack (hr : 0 < r) (hrn : r ≤ n) (ha : 1 < α)
    (U : Mat n r) (hu : U.transpose * U = 1) (le : ∀ i, energy U i ≤ (r:ℝ)/n)
    (A : PatchDomain d → Mat n r) (hA : Smooth Set.univ A) (h0 : A 0 = U) :
    ∀ᶠ x in 𝓝 0, IsUnit ((A x).transpose * A x) ∧
      ∀ i, (A x * ((A x).transpose * A x)⁻¹ * (A x).transpose) i i < α*r/n := by
  let S := {x | IsUnit ((A x).transpose * A x)}
  have v : S ∈ 𝓝 (0 : PatchDomain d) := hA.gram.open_units.mem_nhds (by simp [h0,hu])
  have sm : Smooth S A := fun i j => (hA i j).mono (Set.subset_univ _)
  have proj := (sm.mul (sm.gram.inv fun _ h => h)).mul sm.transpose
  refine Eventually.and v (eventually_all.mpr fun i => ?_)
  refine ((proj i i).contDiffAt v).continuousAt.eventually_lt continuousAt_const ?_
  have hn := hr.trans_le hrn
  have strict : (r:ℝ)/n < α*r/n :=
    div_lt_div_of_pos_right (lt_mul_of_one_lt_left (by positivity) ha) (by positivity)
  dsimp only
  rw [h0,hu,inv_one,Matrix.mul_one]
  simpa only [energy,Matrix.mul_apply,Matrix.transpose_apply,pow_two] using (le i).trans_lt strict


private theorem recover {U A A' : Mat n r} {V B B' : Mat m r} {C C' : Mat r r}
    (ua : U.transpose * A = 1) (ua' : U.transpose * A' = 1)
    (vb : V.transpose * B = 1) (vb' : V.transpose * B' = 1)
    (hc : IsUnit C) (eq : A*C*B.transpose = A'*C'*B'.transpose) :
    A = A' ∧ B = B' ∧ C = C' := by
  have right : B.transpose * V = 1 := by
    rw [← Matrix.transpose_transpose V, ← Matrix.transpose_mul, vb, Matrix.transpose_one]
  have right' : B'.transpose * V = 1 := by
    rw [← Matrix.transpose_transpose V, ← Matrix.transpose_mul, vb', Matrix.transpose_one]
  have left := congrArg (fun X : Mat n m => X*V) eq
  simp only [Matrix.mul_assoc,right,right',Matrix.mul_one] at left
  have e := congrArg (fun X : Mat n r => U.transpose * X) left
  simp only [← Matrix.mul_assoc,ua,ua',Matrix.one_mul] at e
  subst C'
  have ee := (Matrix.isUnit_iff_isUnit_det _).mp hc
  have a := congrArg (fun X : Mat n r => X*C⁻¹) left
  simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ee,Matrix.mul_one] at a
  have b := congrArg (fun X : Mat n m => U.transpose * X) eq
  simp only [← Matrix.mul_assoc,ua,ua',Matrix.one_mul] at b
  have b' := congrArg (fun X : Mat r m => C⁻¹ * X) b
  simp only [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ee,Matrix.one_mul] at b'
  exact ⟨a,Matrix.transpose_injective b',rfl⟩

/-- On a nonempty open patch of dimension r(n+m-r), the same constant
upper vectors admit every target. No target-dependent scores are used. -/
theorem patch (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α)
    (hd : d = r*(n+m-r)) :
    ∃ (O : Set (PatchDomain d)) (X : PatchDomain d → Mat n m), IsOpen O ∧ O.Nonempty ∧
      Set.InjOn X O ∧ (∀ i j, ContDiffOn ℝ 1 (fun x => X x i j) O) ∧
      ∀ x ∈ O, ∃ S : CompactSVD (X x) r, Incoherent S α := by
  obtain ⟨U,hu,lu⟩ := flatFrame hr (hrm.trans hmn)
  obtain ⟨V,hv,lv⟩ := flatFrame hr hrm
  obtain ⟨L,inj,hL⟩ := parametrization U V hd
  let A (x) := U + (L x).1
  let B (x) := V + (L x).2.1
  let C (x) := 1 + (L x).2.2
  let X (x) := A x * C x * (B x).transpose
  have sa : Smooth Set.univ A := smooth_entries (contDiff_const.add L.contDiff.fst)
  have sb : Smooth Set.univ B := smooth_entries (contDiff_const.add L.contDiff.snd.fst)
  have sc : Smooth Set.univ C := smooth_entries (contDiff_const.add L.contDiff.snd.snd)
  have sx : Smooth Set.univ X := (sa.mul sc).mul sb.transpose
  have pa := side_slack hr (hrm.trans hmn) ha U hu lu A sa (by simp [A])
  have pb := side_slack hr hrm ha V hv lv B sb (by simp [B])
  have pc : ∀ᶠ x in 𝓝 0, IsUnit (C x) := sc.open_units.mem_nhds (by simp [C])
  obtain ⟨O,sub,op,z⟩ := mem_nhds_iff.mp (pa.and (pb.and pc))
  refine ⟨O,X,op,⟨_,z⟩,?_,fun i j => (sx i j).mono (Set.subset_univ _),?_⟩
  · have ua (x) : U.transpose * A x = 1 := by
      unfold A
      rw [
        Matrix.mul_add,hu,(hL x).1,add_zero]
    have vb (x) : V.transpose * B x = 1 := by
      unfold B
      rw [Matrix.mul_add,hv,(hL x).2,add_zero]
    intro x hx y _ e
    obtain ⟨a,b,c⟩ := recover (ua x) (ua y) (vb x) (vb y) (sub hx).2.2 e
    exact inj (Prod.ext (add_left_cancel a) (Prod.ext (add_left_cancel b) (add_left_cancel c)))
  intro x hx
  obtain ⟨⟨a,la⟩,⟨b,lb⟩,c⟩ := sub hx
  obtain ⟨S,eq⟩ := chart_svd (A x) (B x) (C x) a b c
  refine ⟨S,?_,?_⟩
  · intro i
    change (scores S).1 i ≤ _
    rw [eq]
    exact (la i).le
  · intro i
    change (scores S).2 i ≤ _
    rw [eq]
    exact (lb i).le

end
end MatrixCompletion.Nonadaptive.FrCover

