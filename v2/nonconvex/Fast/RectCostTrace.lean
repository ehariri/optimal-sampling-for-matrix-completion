import Fast.RectCostPivot
import Fast.RectCore
import Fast.NumericsCompression

/-!
# Using only the compressed pivot arrays

For a rectangular active core D, the two Gram routines use D and its
adjoint. Each active column is identified at every iteration and the
threshold selects the same ordered list. The damped product is a sum
over precisely the small array. None of these formulas needs the
unused columns of an ambient completion.
-/

open scoped RealInnerProductSpace InnerProduct
open Fast.Recovery Fast.Numerics Fast.Numerics.Pivot Finset ContinuousLinearMap
noncomputable section
namespace Fast.RectPivot

variable {N m q b c : ℕ} {C : Sq N} {D : Block m q} {P : Block N m} {W : Block N q}

theorem small_symmetric (D : Block m q) :
    (smallInverse D)† = smallInverse D := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left]
  conv => lhs; lhs; rw [← small_equation D x]
  conv => rhs; rhs; rw [← small_equation D y]
  rw [inner_add_left,inner_add_right,adjoint_inner_left,adjoint_inner_right]

theorem all_active (D : Block m q) :
    Padded (smallInverse D) univ (EuclideanSpace.basisFun (Fin q) ℝ) :=
  fun k hk => (hk (mem_univ k)).elim

def small (D : Block m q) (t : ℕ) : ONB q :=
  (evolve (small_symmetric D) (all_active D) t).val

theorem trace_coordinates (hu : Ortho P) (hw : Ortho W)
    (hk : (off W).comp (C†) = 0) (hd : C.comp W = P.comp D)
    (hq : q ≤ N) (hb : q ≤ b) (c t : ℕ) :
    Aligned hq W ((fromBlock C b c W hw hk hq hb).V t) (small D t) := by
  let U := (completion hw hq).choose
  have he := (completion hw hq).choose_spec
  have ha : Aligned hq W U (EuclideanSpace.basisFun (Fin q) ℝ) := by
    intro i
    rw [EuclideanSpace.basisFun_apply]
    exact he i
  exact evolve_eq hw (RectCore.inverse_intertwine hu hw hd) ha
    (gram_symmetric hk) (small_symmetric D) (padded_compressed C hq he) (all_active D) t

def diagonal (D : Block m q) (t : ℕ) (i : Fin q) :=
  ⟪small D t i,smallInverse D (small D t i)⟫

def keep (D : Block m q) (t : ℕ) := univ.filter fun i => diagonal D t i ≤ 4/5

variable {ζ : ℝ} {j : Jacobi C ζ} {t : ℕ} {hq : q ≤ N}

theorem diagonal_eq (hw : Ortho W) (hc : ∀ x, j.B (W x) = W (smallInverse D x))
    (hv : Aligned hq W j.V (small D t)) (i : Fin q) :
    j.d (Fin.castLE hq i) = diagonal D t i := by
  rw [Jacobi.d,hv i,hc,hw.inner,diagonal]

theorem kept_eq (hw : Ortho W) (hc : ∀ x, j.B (W x) = W (smallInverse D x))
    (hv : Aligned hq W j.V (small D t)) (hp : Padded j.B (active hq) j.V) :
    j.kept = (keep D t).image (Fin.castLE hq) := by
  ext k
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp (j.kept_subset hp h)
    apply mem_image.mpr
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    rw [← diagonal_eq hw hc hv]
    exact (mem_filter.mp h).2
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [diagonal_eq hw hc hv]
    exact (mem_filter.mp hi).2

theorem basisPart_col (U : ONB N) (s : Finset (Fin N)) (k : Fin s.card) :
    basisPart U s (EuclideanSpace.single k 1) = U (s.orderEmbOfFin rfl k) := by
  have ha : ((chooseRows s)†) (EuclideanSpace.single k 1) =
      EuclideanSpace.single (s.orderEmbOfFin rfl k) 1 := by
    apply ext_inner_right ℝ
    intro z
    rw [adjoint_inner_left,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_left,
      chooseRows_apply]
  rw [basisPart,comp_apply,ha]
  exact U.repr_symm_single _

theorem selected (hw : Ortho W) (hc : ∀ x, j.B (W x) = W (smallInverse D x))
    (hv : Aligned hq W j.V (small D t)) (hp : Padded j.B (active hq) j.V) :
    ∃ h : (keep D t).card = j.kept.card, ∀ k : Fin j.kept.card,
      j.screen.Q (EuclideanSpace.single k 1) = W (small D t ((keep D t).orderEmbOfFin h k)) := by
  have he := kept_eq hw hc hv hp
  have hl : (keep D t).card = j.kept.card := by
    rw [he,card_image_of_injective _ (Fin.castLE_injective hq)]
  let f (k : Fin j.kept.card) := Fin.castLE hq ((keep D t).orderEmbOfFin hl k)
  have hf : f = j.kept.orderEmbOfFin rfl := by
    apply orderEmbOfFin_unique
    · intro k
      have hz : f k ∈ (keep D t).image (Fin.castLE hq) :=
        mem_image.mpr ⟨_,(keep D t).orderEmbOfFin_mem hl k,rfl⟩
      exact he.symm ▸ hz
    · exact fun _ _ h => ((keep D t).orderEmbOfFin hl).strictMono h
  refine ⟨hl,fun k => ?_⟩
  change basisPart j.V j.kept _ = _
  rw [basisPart_col,← hf]
  exact hv _

theorem damped {j : Jacobi C (1/(N:ℝ)^100)}
    (hw : Ortho W) (hc : ∀ x, j.B (W x) = W (smallInverse D x))
    (hv : Aligned hq W j.V (small D t)) (hp : Padded j.B (active hq) j.V)
    (hd : C.comp W = P.comp D) (c : ℕ) (x : Row N) :
    C (j.B (j.multiplier c x)) =
    P (∑ i, (Gevrey.approxCore c (diagonal D t i) * ⟪small D t i,(W†) x⟫) •
      D (smallInverse D (small D t i))) := by
  rw [j.active_product hp,active,sum_image (Fin.castLE_injective hq).injOn,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diagonal_eq hw hc hv,hv i,hc,← comp_apply,hd,comp_apply,adjoint_inner_right,map_smul]

end Fast.RectPivot

