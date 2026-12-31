import MatrixCompletion.BorEnumChart
import MatrixCompletion.BorPoly

/-! # Finite Borel lists from polynomial charts -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Finset
variable {n m r D : ℕ} {α ι κ : Type} [Fintype ι] [Fintype κ]

/-- Distinct candidate matrices require distinct regular solutions. -/
theorem BorPolynomialChart.card (A : BorPolynomialChart n m ι κ)
    (Y : Mat n m) (F : Finset (Mat n m)) (mem : ∀ X ∈ F, (Y,X) ∈ A.pairs) :
    F.card ≤ 4^Fintype.card ι := by
  have lifts (X) (hx : X ∈ F) :
      ∃ z, A.value z = X ∧ A.system z = A.data Y ∧ Function.Injective (fderiv ℝ A.system z) :=
    mem X hx
  choose! u val zero reg using lifts
  have inj : Set.InjOn u (F : Set (Mat n m)) := by
    intro X hX Z hZ eq
    exact (val X hX).symm.trans ((congrArg A.value eq).trans (val Z hZ))
  rw [← card_image_of_injOn inj]
  refine bor_poly_card (by norm_num : 0 < 4) (fun z => A.system z - A.data Y)
    (A.shifted Y) _ ?_ ?_
  · intro z hz
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hz
    exact sub_eq_zero.mpr (zero X hX)
  · intro z hz
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hz
    exact ⟨_,(A.smooth.hasStrictFDerivAt le_rfl).sub_const _,reg X hX⟩

private theorem chart_union_card [Fintype α] (A : α → BorPolynomialChart n m ι κ)
    (Y : Mat n m) (F : Finset (Mat n m))
    (mem : ∀ X ∈ F, (Y,X) ∈ ⋃ a, (A a).pairs) :
    F.card ≤ Fintype.card α * 4^Fintype.card ι := by
  let piece (a) := F.filter fun X => (Y,X) ∈ (A a).pairs
  have cover : F ⊆ univ.biUnion piece := by
    intro X hX
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (mem X hX)
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hX,ha⟩⟩
  refine ((card_le_card cover).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _a : α, 4^Fintype.card ι :=
      sum_le_sum fun a _ => (A a).card Y _ (fun _ h => (mem_filter.mp h).2)
    _ = _ := by simp

/-- The chart count and variable count imply an exponential bound on all
finite tests. Each chart contributes a σ-compact relation. -/
theorem BorCharts.sigmaLists (h : BorCharts n m r D) (hmn : m ≤ n) :
    BorSigmaLists n m r D 14 := by
  intro z hz
  obtain ⟨J,I,K,jf,ifin,kf,charts,vars,A,cover⟩ := h z hz
  refine ⟨borChartSize n m r,by unfold borChartSize; positivity,bor_chart_size hmn,
    fun Ω => ⋃ a, (A Ω a).pairs, fun Ω => isSigmaCompact_iUnion _ fun a => (A Ω a).sigma,
    ?_, ?_⟩
  · intro Ω Y F hf
    exact (chart_union_card (A Ω) Y F hf).trans
      (Nat.mul_le_mul charts (Nat.pow_le_pow_right (by norm_num) vars))
  · intro X S hs
    obtain ⟨W,sub,dim,hit⟩ := cover X S hs
    exact ⟨W,sub,dim,fun Ω inj => Set.mem_iUnion.mpr (hit Ω inj)⟩

/-- From a regular chart cover to the measurable lists needed for sampling. -/
theorem BorCharts.tangentLists (h : BorCharts n m r D) (hmn : m ≤ n) :
    BorTangentLists n m r D 14 := (h.sigmaLists hmn).tangentLists

end
end MatrixCompletion.Nonadaptive
