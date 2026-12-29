import MatrixCompletion.BorAtlasSide
import MatrixCompletion.BorDimensionChart
import MatrixCompletion.BorEnumKer
import MatrixCompletion.BorEnumPoly
import MatrixCompletion.BorLower

/-! # Regular polynomial chart cover at the score dimension -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax Leverage MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r d : ℕ} {δ b : ℝ}

open BorCoord BorDimension
set_option maxHeartbeats 1000000

theorem bor_atlas (hrm : r ≤ m) (hmn : m ≤ n) :
    BorCharts n m r (scoreDimension n m r) := by
  intro z _
  refine ⟨Index n m r,Ix n m r,EqIx n m r,inferInstance,inferInstance,inferInstance,
    card_index n m r,card_ix hrm hmn,fun Ω i => chart i.1 i.2.1 i.2.2.1 i.2.2.2 z Ω,?_⟩
  intro X S he
  subst z
  obtain ⟨g⟩ := bor_gauge S.U S.orthU
  obtain ⟨l⟩ := bor_gauge S.V S.orthV
  obtain ⟨a,ha,da⟩ := gauge_labels g
  obtain ⟨b,hb,db⟩ := gauge_labels l
  obtain ⟨T,hT,eT⟩ := gauge_core S g l
  obtain ⟨W,sub,dim,move⟩ := directions_exist S g.I l.I g.A g.B l.A l.B T
    g.proj l.proj g.dual l.dual g.pivot l.pivot
  refine ⟨W,sub,dim,?_⟩
  intro Ω inj
  let x := pack g.A g.B l.A l.B T
  refine ⟨(g.I,l.I,a,b),x,eT.symm,?_,?_⟩
  · have e := chart_solution (T := T) Ω ha hb
    rw [← eT] at e
    exact e
  · change Function.Injective (fderiv ℝ (chart g.I l.I a b (scores S) Ω).system x)
    apply (injective_iff_map_eq_zero _).mpr
    intro h zero
    obtain ⟨k,j,van⟩ := chart_ker zero
    simp only [x,A_pack,B_pack,U_pack,V_pack,C_pack] at k j van
    have mem := move (A h) (B h) (U h) (V h) (C h) k.pivot j.pivot
      (da _ _ k) (db _ _ j)
    have obs : sampleProj Ω (0 : Mat n m) = 0 := by ext i j; simp [sampleProj]
    have hz := inj mem W.zero_mem (van.trans obs.symm)
    obtain ⟨ah,uh,ch⟩ := motion_zero g.pivot l.pivot k.pivot j.pivot hT hz
    exact unpack_zero ah (gauge_pair_zero g k ah) uh (gauge_pair_zero l j uh) ch

theorem bor_tangent_lists (hrm : r ≤ m) (hmn : m ≤ n) :
    BorTangentLists n m r (scoreDimension n m r) 14 :=
  (bor_atlas hrm hmn).tangentLists hmn

theorem scoreDimension_room (hrm : r ≤ m) (hmn : m ≤ n) :
    (scoreDimension n m r : ℝ) ≤ 2*(r*(n:ℝ)) := by
  have h := (scoreDimension_le hrm hmn).trans
    ((bor_cross_size hrm hmn).trans (min_le_right _ _))
  rw [mul_comm n r] at h
  exact_mod_cast h

theorem bor_lists (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) :
    BorLists n m r (scoreDimension n m r) (r*(n:ℝ)) 14 :=
  (bor_tangent_lists hrm hmn).lists hr hrm hmn (scoreDimension_room hrm hmn)

end
end MatrixCompletion.Nonadaptive
