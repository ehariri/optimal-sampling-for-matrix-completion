import Fast.ComparisonPlus

/-!
# Ordered singular blocks of arbitrary prescribed width

A full singular decomposition can include zero singular values. To
avoid division there, extend an isometry of the range of the square
root to the ambient Euclidean space. The prefix of an ordered basis
then supplies the leading block used for a Gaussian start.
-/

open Fast.Recovery Fast.Transport Fast.Numerics ContinuousLinearMap
open scoped RealInnerProductSpace InnerProduct
noncomputable section
namespace Fast.Comparison.Ordered

variable {n r : ℕ} {Y : Sq n}

/-- Equal lengths on every input give an orthogonal map on the left,
including when neither operator is injective. -/
theorem polar {X Z : Sq n} (h : ∀ x, ‖Z x‖ = ‖X x‖) :
    ∃ U : Sq n, Ortho U ∧ Z = U.comp X := by
  let A := X.toLinearMap
  obtain ⟨f, hf⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have he (y : LinearMap.range A) : X (f y) = y.val :=
    congrArg Subtype.val (DFunLike.congr_fun hf y)
  let L : LinearMap.range A →ₗᵢ[ℝ] Row n := {
    toLinearMap := Z.toLinearMap.comp f
    norm_map' := fun y => (h (f y)).trans (congrArg norm (he y)) }
  refine ⟨L.extend.toContinuousLinearMap, L.extend.norm_map, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  let y := A.rangeRestrict x
  change Z x = L.extend y.val
  rw [L.extend_apply]
  change Z x = Z (f y)
  apply sub_eq_zero.mp
  rw [← map_sub, ← norm_eq_zero, h, map_sub, he]
  change ‖X x - X x‖ = 0
  rw [sub_self,norm_zero]

theorem onto {U : Sq n} (hu : Ortho U) : U.comp (U†) = ContinuousLinearMap.id ℝ (Row n) := by
  have hi : Function.Injective U.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change U x = 0 at hx
    exact norm_eq_zero.mp ((hu x).symm.trans (by rw [hx,norm_zero]))
  have hs : Function.Surjective U := LinearMap.surjective_of_injective hi
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := hs x
  rw [comp_apply, ← comp_apply (U†), hu.gram, id_apply, id_apply]

structure Decomposition (Y : Sq n) where
  U : Sq n
  V : Sq n
  s : Fin n → ℝ
  pos : ∀ i, 0 ≤ s i
  ordered : Antitone s
  left : Ortho U
  right : Ortho V
  forward : Y.comp V = U.comp (weight s)

namespace Decomposition

theorem exists_full (Y : Sq n) : Nonempty (Decomposition Y) := by
  let T := ((Y†).comp Y).toLinearMap
  have hs : T.IsSymmetric := by
    intro x y
    change ⟪(Y†) (Y x),y⟫ = ⟪x, (Y†) (Y y)⟫
    rw [adjoint_inner_left, adjoint_inner_right]
  have hn : Module.finrank ℝ (Row n) = n := by simp [Row, Vec]
  let b := hs.eigenvectorBasis hn
  let d := hs.eigenvalues hn
  let s (i : Fin n) := Real.sqrt (d i)
  let V : Sq n := b.repr.symm.toContinuousLinearEquiv
  have hv : Ortho V := b.repr.symm.norm_map
  have hd (i : Fin n) : 0 ≤ d i := by
    have hi : (Y†) (Y (b i)) = d i • b i := by
      simpa only [RCLike.ofReal_real_eq_id,id_eq] using hs.apply_eigenvectorBasis hn i
    have h : ‖Y (b i)‖^2 = d i := by
      rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_left, hi, real_inner_smul_left,
        real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]
    exact h ▸ sq_nonneg _
  have he : ((Y†).comp Y).comp V = V.comp ((weight s).comp (weight s)) := by
    apply ContinuousLinearMap.ext
    intro x
    apply b.repr.injective
    ext i
    have h : b.repr (T (V x)) i = d i * b.repr (V x) i := by
      simpa only [RCLike.ofReal_real_eq_id,id_eq] using hs.eigenvectorBasis_apply_self_apply hn (V x) i
    have hV (z : Row n) : b.repr (V z) = z := b.repr.apply_symm_apply z
    change b.repr (T (V x)) i = b.repr (V (weight s (weight s x))) i
    rw [h,hV,hV,weight_apply,weight_apply,← mul_assoc,← sq,Real.sq_sqrt (hd i)]
  have hl (x : Row n) : ‖(Y.comp V) x‖ = ‖weight s x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [comp_apply, ← real_inner_self_eq_norm_sq, ← adjoint_inner_left,
      ← comp_apply, ← comp_apply, he, comp_apply, hv.inner, comp_apply,
      ← adjoint_inner_right, Selection.symmetric, real_inner_self_eq_norm_sq]
  obtain ⟨U,hu,hf⟩ := polar hl
  exact ⟨⟨U,V,s,fun _ => Real.sqrt_nonneg _,
    fun _ _ hij => Real.sqrt_le_sqrt (hs.eigenvalues_antitone hn hij),hu,hv,hf⟩⟩

variable (d : Decomposition Y)

theorem factorization : Y = d.U.comp ((weight d.s).comp (d.V†)) := by
  rw [← comp_assoc, ← d.forward, comp_assoc, onto d.right, comp_id]

theorem backward : (Y†).comp d.U = d.V.comp (weight d.s) := by
  conv_lhs => lhs; rw [d.factorization]
  rw [adjoint_comp, adjoint_comp, adjoint_adjoint, Selection.symmetric,
    comp_assoc, d.left.gram, comp_id]

def take (hr : r ≤ n) : Numerics.Block r n := LinearMap.toContinuousLinearMap {
  toFun x := WithLp.toLp 2 fun j => x (Fin.castLE hr j)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl }

theorem take_gram (hr : r ≤ n) : (take hr).comp ((take hr)†) = ContinuousLinearMap.id ℝ (Row r) := by
  have he (j : Fin r) : take hr (EuclideanSpace.single (Fin.castLE hr j) 1) =
      EuclideanSpace.single j 1 := by
    ext i
    change EuclideanSpace.single (Fin.castLE hr j) (1:ℝ) (Fin.castLE hr i) = _
    simp only [EuclideanSpace.single_apply, (Fin.castLE_injective hr).eq_iff]
  apply ContinuousLinearMap.ext
  intro x
  ext i
  have h := adjoint_inner_left (take hr) (EuclideanSpace.single (Fin.castLE hr i) 1) x
  rw [he, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
    conj_trivial, conj_trivial, one_mul, one_mul] at h
  exact h

theorem take_ortho (hr : r ≤ n) : Ortho ((take hr)†) :=
  Selection.of_gram (by rw [adjoint_adjoint, take_gram])

theorem intertwine (hr : r ≤ n) :
    (weight d.s).comp ((take hr)†) = ((take hr)†).comp (weight (d.s ∘ Fin.castLE hr)) := by
  have he : (take hr).comp (weight d.s) = (weight (d.s ∘ Fin.castLE hr)).comp (take hr) := by
    apply ContinuousLinearMap.ext
    intro x
    ext i
    rfl
  have h := congrArg (fun F : Numerics.Block r n => F†) he
  simp only [adjoint_comp, Selection.symmetric] at h
  exact h

def leading (hr : r ≤ n) : Band Y r where
  U := d.U.comp ((take hr)†)
  V := d.V.comp ((take hr)†)
  S := weight (d.s ∘ Fin.castLE hr)
  left := fun x => (d.left _).trans (take_ortho hr x)
  right := fun x => (d.right _).trans (take_ortho hr x)
  symmetric := Selection.symmetric _
  forward := by rw [← comp_assoc, d.forward, comp_assoc, d.intertwine, ← comp_assoc]
  backward := by rw [← comp_assoc, d.backward, comp_assoc, d.intertwine, ← comp_assoc]

theorem tail (hr : r ≤ n) (j : Fin r) : ‖(d.leading hr).rest‖ ≤ d.s (Fin.castLE hr j) := by
  let V := (d.leading hr).V
  let c := d.s (Fin.castLE hr j)
  have hc : 0 ≤ c := d.pos _
  have hg : (V†).comp (off V) = 0 := by
    rw [off,comp_sub,comp_id,Fast.Numerics.onto,← comp_assoc (V†),(d.leading hr).right.gram,
      id_comp,sub_self]
  rw [← Band.right_low]
  apply opNorm_le_bound _ hc
  intro x
  let z := (d.V†) (off V x)
  have hz : take hr z = 0 := by
    have he : (V†) = (take hr).comp (d.V†) := by
      change (d.V.comp ((take hr)†))† = _
      rw [adjoint_comp,adjoint_adjoint]
    rw [he] at hg
    exact DFunLike.congr_fun hg x
  have hb : ‖z‖ ≤ ‖x‖ :=
    (le_of_opNorm_le _ d.right.dual _).trans (by
      rw [one_mul]
      exact (le_of_opNorm_le _ (d.leading hr).right.compl _).trans_eq (one_mul _))
  have h₁ : ‖weight d.s z‖ ≤ c * ‖z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [weight_apply]
    by_cases hi : i.val < r
    · have he : z i = 0 := congrArg (fun y : Row r => y ⟨i.val, hi⟩) hz
      rw [he]; simp
    · have hs : d.s i ≤ c := d.ordered (show Fin.castLE hr j ≤ i from
        show j.val ≤ i.val by omega)
      rw [norm_mul,Real.norm_eq_abs (d.s i),abs_of_nonneg (d.pos i),mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (d.pos i) hs 2) (sq_nonneg _)
  change ‖Y (off V x)‖ ≤ _
  conv_lhs => rw [d.factorization, comp_apply, d.left, comp_apply]
  exact h₁.trans (mul_le_mul_of_nonneg_left hb hc)

theorem ordered_leading (hr : r ≤ n) (x : Row r) :
    ‖(d.leading hr).rest‖ * ‖x‖ ≤ ‖(d.leading hr).S x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change _ ≤ ‖weight (d.s ∘ Fin.castLE hr) x‖^2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [weight_apply, Function.comp_apply, norm_mul, Real.norm_eq_abs (d.s _),
    abs_of_nonneg (d.pos _), mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (d.tail hr i) 2) (sq_nonneg _)

end Decomposition

theorem leading_exists (Y : Sq n) (hr : r ≤ n) :
    ∃ b : Band Y r, ∀ x, ‖b.rest‖ * ‖x‖ ≤ ‖b.S x‖ := by
  obtain ⟨d⟩ := Decomposition.exists_full Y
  exact ⟨d.leading hr, d.ordered_leading hr⟩

end Fast.Comparison.Ordered
