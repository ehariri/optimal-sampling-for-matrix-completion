import MatrixCompletion.FrTreeLaw
import MatrixCompletion.FrTreeGeom
import MatrixCompletion.HigherEntropyFirst

/-!
# Deriving ordered-list descent from a geometric support bound

The unresolved subspace consists of those directions in the target's
certificate that vanish on all observed entries. Its dimension decreases
whenever we see any entry in its coordinate support.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Module Leverage SampleReuse FrUpper

variable {n m r : ℕ} {α : ℝ}

private theorem linear_detection {u : Fin n → ℝ} {v : Fin m → ℝ} (π : Law n m)
    (bp : 0 < B n m r α)
    (dom : ∀ e : Entry n m, min (u e.1) 1 + min (v e.2) 1 ≤ 4*B n m r α * π.prob e)
    {X : Mat n m} (S : CompactSVD X r)
    (hu : ∀ i, (scores S).1 i ≤ u i) (hv : ∀ j, (scores S).2 j ≤ v j)
    (V : Submodule ℝ (Mat n m)) (sub : V ≤ tangentSpace S) :
    (finrank ℝ V:ℝ) / (4*B n m r α) ≤ ∑ e, if detects V e then π.prob e else 0 := by
  apply (div_le_iff₀' (by positivity)).mpr
  refine (tangent_detects S V sub).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  by_cases h : detects V e
  · rw [if_pos h,if_pos h]
    exact (add_le_add (le_min (hu _) (fr_lev_cap S.U S.orthU _))
      (le_min (hv _) (fr_lev_cap S.V S.orthV _))).trans (dom e)
  · rw [if_neg h,if_neg h,mul_zero]

private theorem quadratic_detection (π : Law n m) (hr : 0 < r) (hm : 0 < m) (hmn : m ≤ n)
    (uniform : ∀ e : Entry n m, 1/(2*(n:ℝ)*m) ≤ π.prob e)
    (V : Submodule ℝ (Mat n m))
    (size : ((finrank ℝ V - r*n : ℕ):ℝ)^2 ≤
      4*(r:ℝ)^2 * ((univ.filter (detects V)).card:ℝ)) :
    ((finrank ℝ V - r*n : ℕ):ℝ)^2 / (8*((r:ℝ)*n)^2) ≤
      ∑ e, if detects V e then π.prob e else 0 := by
  have hn := hm.trans_le hmn
  let t := univ.filter (detects V)
  rw [← sum_filter]
  refine le_trans ?_ (sum_le_sum (s := t) fun e _ => uniform e)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity)
    (by positivity)]
  calc
    _ ≤ (4*(r:ℝ)^2 * (t.card:ℝ)) * (2*n*n) :=
      mul_le_mul size (mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

open private unseen unseen_cons from MatrixCompletion.HigherEntropyFirst

/-- A common geometric list with large support for every residual subspace
supplies both dimension descent estimates for one fixed draw law. -/
theorem FrTreeGeom.ordered (h : FrTreeGeom n m r) (hr : 2 ≤ r) (hrm : r ≤ m)
    (hmn : m ≤ n) (ha : 1 ≤ α) : OrderedLists n m r α := by
  intro u v su sv real
  have rh : 0 < r := by omega
  have hm := rh.trans_le hrm
  have hn := hm.trans_le hmn
  have bp : 0 < B n m r α := lt_of_lt_of_le (by positivity) (B_ge hrm ha)
  obtain ⟨π,dom,uniform⟩ := ordered_law rh hrm hmn ha u v su sv real
  obtain ⟨N,hN,size,L,meas,ok⟩ := h
  refine ⟨π,dom,N,hN,size,fun _ x => L (univ.image x),fun _ x => meas (univ.image x),?_⟩
  intro X S hu hv
  obtain ⟨W,sub,dim,supp,hit⟩ := ok X S
  let d (k : ℕ) (x : Fin k → Entry n m) := finrank ℝ (unseen W k x)
  have le (k x) : unseen W k x ≤ W := fun _ h => h.1
  have prob (k x) :
      (∑ i, if detects (unseen W k x) i then π.prob i else 0) ≤
      ∑ i, if d (k+1) (Fin.cons i x) < d k x then π.prob i else 0 := by
    refine sum_le_sum fun i _ => ?_
    by_cases active : detects (unseen W k x) i
    · have strict : unseen W (k+1) (Fin.cons i x) < unseen W k x := by
        obtain ⟨Z,hZ,nz⟩ := active
        refine lt_of_le_not_ge (unseen_cons W x i) (fun back => nz ?_)
        simpa using (back hZ).2 0
      have drop : d (k+1) (Fin.cons i x) < d k x :=
        Submodule.finrank_lt_finrank_of_lt strict
      rw [if_pos active,if_pos drop]
    rw [if_neg active]
    exact ite_nonneg (π.nonneg i) le_rfl
  refine ⟨d,fun x => (Submodule.finrank_mono (le 0 x)).trans dim,
    fun _ x i => Submodule.finrank_mono (unseen_cons W x i),?_,?_,?_⟩
  · exact fun k x =>
      (linear_detection π bp dom S hu hv _ ((le k x).trans sub)).trans (prob k x)
  · exact fun k x =>
      (quadratic_detection π rh hm hmn uniform _ (supp _ (le k x))).trans (prob k x)
  · intro k x hx
    have zero : unseen W k x = ⊥ := Submodule.finrank_eq_zero.mp hx
    apply hit (univ.image x)
    apply (observes_iff_injOn _ _).mp
    intro Z hZ miss
    have mem : Z ∈ unseen W k x :=
      ⟨hZ,fun i => miss (x i) (mem_image_of_mem _ (mem_univ i))⟩
    rwa [zero,Submodule.mem_bot] at mem

end
end MatrixCompletion.Nonadaptive
