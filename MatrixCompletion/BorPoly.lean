import MatrixCompletion.BorPolyCompress
import MatrixCompletion.BorPolyPerturb
import MatrixCompletion.BorPolyReduction

/-! # Finite lists of regular solutions of polynomial chart equations

The equations may outnumber the variables. Each finite family of regular
zeros has a common linear compression to a square system. Perturbing its
coordinates by pure powers preserves distinct real zeros. On this last
system monomial reduction gives the required cardinality bound.
-/

namespace MatrixCompletion.Nonadaptive
open Finset Classical MvPolynomial
variable {ι κ : Type} [Fintype ι] [Fintype κ] {D : ℕ}

omit [Fintype ι] in
private theorem bor_linear_poly (hd : 0 < D) (F : (ι → ℝ) → (κ → ℝ))
    (poly : ∀ j, ∃ p : MvPolynomial ι ℝ, p.totalDegree < D ∧ ∀ z, F z j = eval z p)
    (A : (κ → ℝ) →L[ℝ] (ι → ℝ)) (i : ι) :
    ∃ g : MvPolynomial ι ℝ, g.totalDegree < D ∧ ∀ z, A (F z) i = eval z g := by
  choose p deg val using poly
  let a (j : κ) : κ → ℝ := Pi.single j (1:ℝ)
  refine ⟨∑ j, C (A (a j) i) * p j,?_,fun z => ?_⟩
  · apply lt_of_le_of_lt (totalDegree_finset_sum _ _)
    exact (Finset.sup_lt_iff hd).mpr fun j _ => (totalDegree_mul _ _).trans_lt
      (by rw [totalDegree_C,zero_add]; exact deg j)
  have dec : F z = ∑ j, F z j • a j := by
    funext k
    simp [sum_apply,a,Pi.single_apply]
  rw [dec,map_sum,sum_apply,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,
    map_mul,eval_C,val,mul_comm]

/-- A system of any finite number of real polynomial equations of total
degrees strictly below D in k variables has at most D^k regular zeros. -/
theorem bor_poly_card (hd : 0 < D) (F : (ι → ℝ) → (κ → ℝ))
    (poly : ∀ j, ∃ p : MvPolynomial ι ℝ, p.totalDegree < D ∧ ∀ z, F z j = eval z p)
    (S : Finset (ι → ℝ)) (zero : ∀ z ∈ S, F z = 0)
    (reg : ∀ z ∈ S, ∃ L : (ι → ℝ) →L[ℝ] (κ → ℝ),
      HasStrictFDerivAt F L z ∧ Function.Injective L) :
    S.card ≤ D ^ Fintype.card ι := by
  obtain ⟨P,der⟩ := bor_compress S F reg
  choose p degree val using bor_linear_poly hd F poly P
  let G : (ι → ℝ) → (ι → ℝ) := fun z i => z i ^ D
  have smooth : ContDiff ℝ 1 G := by unfold G; fun_prop
  obtain ⟨t,ht,y,inj,root⟩ := bor_perturb (fun z => P (F z)) G smooth S
    (fun z hz => by simp [zero z hz]) der
  let q (i : ι) := C (-t⁻¹) * p i
  have lower (i : ι) : (q i).totalDegree < D :=
    (totalDegree_mul _ _).trans_lt (by rw [totalDegree_C,zero_add]; exact degree i)
  have powers (j : ↥S) (i : ι) : y j i ^ D = eval (y j) (q i) := by
    have eq := congrFun (root j) i
    change P (F (y j)) i + t * (y j i ^ D) = 0 at eq
    rw [val] at eq
    unfold q
    rw [map_mul,eval_C,neg_mul,← mul_neg,← eq_neg_of_add_eq_zero_right eq,inv_mul_cancel_left₀ ht.ne']
  simpa using bor_box_card q lower y inj powers

/-- Polynomial coordinate presentations give strict differentiability
throughout the chart. -/
theorem bor_poly_smooth (F : (ι → ℝ) → (κ → ℝ))
    (poly : ∀ j, ∃ p : MvPolynomial ι ℝ, p.totalDegree < D ∧ ∀ z, F z j = eval z p) :
    ContDiff ℝ 1 F := by
  have smooth (p : MvPolynomial ι ℝ) : ContDiff ℝ 1 (fun z => eval z p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [eval_C]; exact contDiff_const
    | add p q a b => simp only [map_add]; exact a.add b
    | mul_X p i a => simp only [map_mul,eval_X]; exact a.mul (by fun_prop)
  apply contDiff_pi.mpr
  intro j
  obtain ⟨p,_,eq⟩ := poly j
  simp_rw [eq]
  exact smooth p

/-- The entire regular fiber over any observation vector is finite, with
the same bound even if the singular fiber is infinite. -/
theorem bor_poly_regular (hd : 0 < D) (F : (ι → ℝ) → (κ → ℝ))
    (poly : ∀ j, ∃ p : MvPolynomial ι ℝ, p.totalDegree < D ∧ ∀ z, F z j = eval z p)
    (v : κ → ℝ) :
    let S := {z | F z = v ∧ Function.Injective (fderiv ℝ F z)}
    S.Finite ∧ S.ncard ≤ D ^ Fintype.card ι := by
  let S := {z | F z = v ∧ Function.Injective (fderiv ℝ F z)}
  let G (z : ι → ℝ) := F z - v
  have pol (j : κ) : ∃ p : MvPolynomial ι ℝ,
      p.totalDegree < D ∧ ∀ z, G z j = eval z p := by
    obtain ⟨p,hp,val⟩ := poly j
    refine ⟨p + C (-(v j)),(totalDegree_add _ _).trans_lt
      (max_lt hp (by rw [totalDegree_C]; exact hd)),fun z => ?_⟩
    simp [G,val,sub_eq_add_neg]
  have bound (T : Finset (ι → ℝ)) (sub : ↑T ⊆ S) : T.card ≤ D ^ Fintype.card ι := by
    refine bor_poly_card hd G pol T (fun z hz => sub_eq_zero.mpr (sub hz).1) ?_
    intro z hz
    refine ⟨fderiv ℝ F z,?_,(sub hz).2⟩
    exact ((bor_poly_smooth F poly).hasStrictFDerivAt (x:=z) le_rfl).sub_const v
  have fin : S.Finite := by
    by_contra inf
    obtain ⟨T,sub,eq⟩ := Set.Infinite.exists_subset_card_eq inf (D ^ Fintype.card ι + 1)
    exact (Nat.lt_succ_self _).not_ge (eq ▸ bound T sub)
  refine ⟨fin,?_⟩
  rw [Set.ncard_eq_toFinset_card S fin]
  exact bound _ (fun _ h => fin.mem_toFinset.mp h)

end MatrixCompletion.Nonadaptive
