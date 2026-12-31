import MatrixCompletion.LeadBounds
import MatrixCompletion.LeadHierarchy

/-! # Finite-family variational descriptions

A finite-family optimum is the largest level attained by a single vector
on all required subfamilies. A family with no required nonempty subfamily
imposes no restriction and has no finite maximum. Such families do not
appear among the finite values whose greatest lower bound we take.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage
open private Cube closed_exists_cube from MatrixCompletion.LeadValue
variable {n m r d : ℕ} {b ε : ℝ}

/-- A nonempty finite family on one common score profile. -/
def LeadFamily (r : ℕ) (F : Finset (Mat n m)) : Prop :=
  F.Nonempty ∧ ∃ z, InProfile r z F

private theorem family_inf {ι : Type} (good : ι → Prop) (L : ι → Set ℝ)
    (cl : ∀ i, IsClosed (L i))
    (down : ∀ i x y, x ≤ y → y ∈ L i → x ∈ L i)
    {z : ℝ} (best : IsGreatest {x | ∀ i, good i → x ∈ L i} z) :
    IsGLB {y | ∃ i, good i ∧ IsGreatest (L i) y} z := by
  constructor
  · rintro y ⟨i,hi,h⟩
    exact h.2 (best.1 i hi)
  · intro x hx
    apply best.2
    intro i hi
    by_contra out
    have bd : BddAbove (L i) :=
      ⟨x,fun y hy => le_of_not_ge fun xy => out (down i x y xy hy)⟩
    have top : IsGreatest (L i) (sSup (L i)) :=
      ⟨(cl i).csSup_mem ⟨z,best.1 i hi⟩ bd, fun _ hy => le_csSup bd hy⟩
    exact out (down i _ _ (hx ⟨i,hi,top⟩) top.1)

/-- The variational definition of η as an infimum of projection ratios. -/
theorem leadEta_inf (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (d : ℕ) :
    IsGLB {v : ℝ | ∃ G : Finset (Mat n m), LeadFamily r G ∧
      v = (∑ A : Sample n m, if A.card = d then
        ((G.image (sampleProj A)).card:ℝ) else 0) / G.card} (leadEta n m r d) := by
  have existsG : ∃ G : Finset (Mat n m), LeadFamily r G := by
    obtain ⟨D⟩ := geometry hr hrm hmn
    obtain ⟨X,S,eq⟩ := flat_realized (hr.trans_le (hrm.trans hmn))
      (hr.trans_le hrm) (D.family (Equiv.refl _))
    exact ⟨{X},singleton_nonempty _,_,fun Y hy => by rw [mem_singleton.mp hy]; exact ⟨S,eq⟩⟩
  have zero : ProjectionBound n m r d 0 := by
    intro z G _
    rw [zero_mul]
    exact sum_nonneg fun _ _ => ite_nonneg (Nat.cast_nonneg _) le_rfl
  refine ⟨?_,?_⟩
  · rintro _ ⟨G,⟨ne,z,good⟩,rfl⟩
    have gp : (0:ℝ) < G.card := by exact_mod_cast card_pos.mpr ne
    exact csSup_le ⟨0,zero⟩ fun _ test => (le_div_iff₀ gp).mpr (test z G good)
  · intro x hx
    obtain ⟨F,ne,z,hF⟩ := existsG
    have fp : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr ne
    have bd : BddAbove {c : ℝ | ProjectionBound n m r d c} :=
      ⟨_,fun c test => (le_div_iff₀ fp).mpr (test z F hF)⟩
    refine le_csSup bd ?_
    intro z G good
    rcases G.eq_empty_or_nonempty with e | ne
    · simp [e]
    have gp : (0:ℝ) < G.card := by exact_mod_cast card_pos.mpr ne
    exact (le_div_iff₀ gp).mp (hx ⟨G,⟨ne,z,good⟩,rfl⟩)

/-- Levels achieved by a single simplex allocation on all eligible subfamilies. -/
def leadLevels (d : ℕ) (ε : ℝ) (F : Finset (Mat n m)) : Set ℝ :=
  {h | ∃ x : Entry n m → ℝ, (∀ e, 0 ≤ x e) ∧ (∑ e, x e) = 1 ∧
    ∀ G ⊆ F, leadLow d G ≤ ε * G.card → h * G.card ≤ leadTerm d x G}

private theorem leadLevels_closed (d : ℕ) (ε : ℝ) (F : Finset (Mat n m)) :
    IsClosed (leadLevels d ε F) := by
  let P (h : ℝ) (x : Cube n m) := (∑ e, (x e : ℝ)) = 1 ∧ ∀ G ⊆ F,
    leadLow d G ≤ ε * G.card → h * G.card ≤ leadTerm d (fun e => x e) G
  have eq : leadLevels d ε F = {h | ∃ x : Cube n m, P h x} := by
    ext h
    constructor
    · rintro ⟨x,hx,one,ok⟩
      exact ⟨fun e => ⟨x e,hx e,(single_le_sum (f:=x)
        (fun i _ => hx i) (mem_univ e)).trans one.le⟩,one,ok⟩
    · rintro ⟨x,one,ok⟩
      exact ⟨fun e => x e,fun e => (x e).property.1,one,ok⟩
  rw [eq]
  apply closed_exists_cube
  unfold P
  rw [Set.setOf_and]
  simp only [Set.setOf_forall]
  apply IsClosed.inter
  · exact isClosed_eq (continuous_finset_sum _ fun e => by fun_prop) continuous_const
  refine isClosed_iInter fun G => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (continuous_finset_sum _ fun A => ?_)
  by_cases e : A.card = d <;> simp only [e,if_true,if_false] <;> fun_prop

/-- If at least one nonempty subfamily is eligible, the inner maximum is
finite and attained. -/
theorem leadLevels_maximum (hn : 0 < n) (hm : 0 < m) (F G : Finset (Mat n m))
    (sub : G ⊆ F) (ne : G.Nonempty) (low : leadLow d G ≤ ε * G.card) :
    IsGreatest (leadLevels d ε F) (sSup (leadLevels d ε F)) := by
  have nonempty : (leadLevels d ε F).Nonempty := by
    let a := ((n:ℝ)*m)⁻¹
    have ap : 0 ≤ a := by unfold a; positivity
    refine ⟨0,fun _ => a,fun _ => ap,?_,fun H _ _ => ?_⟩
    · simp [a,Entry]; field_simp
    · rw [zero_mul]
      exact sum_nonneg fun A _ =>
        ite_nonneg (mul_nonneg (prod_nonneg fun _ _ => ap) (Nat.cast_nonneg _)) le_rfl
  have gp : (0:ℝ) < G.card := by exact_mod_cast card_pos.mpr ne
  have bd : BddAbove (leadLevels d ε F) := by
    refine ⟨leadTerm d (fun _ => 1) G / G.card,?_⟩
    rintro h ⟨x,hx,one,ok⟩
    refine (le_div_iff₀ gp).mpr ((ok G sub low).trans (sum_le_sum fun A _ => ?_))
    split
    · exact mul_le_mul_of_nonneg_right (prod_le_prod (fun e _ => hx e)
        (fun e _ => (single_le_sum (f:=x) (fun i _ => hx i) (mem_univ e)).trans one.le))
        (Nat.cast_nonneg _)
    · exact le_rfl
  exact ⟨(leadLevels_closed d ε F).csSup_mem nonempty bd,fun _ hs => le_csSup bd hs⟩

/-- Hε is the infimum of the finite-family maxima. -/
theorem leadAt_inf (hn : 0 < n) (hm : 0 < m) (dp : 0 < d) (dim : d ≤ n*m)
    (large : ∃ c : ℝ, 0 < c ∧ ProjectionBound n m r d c)
    (small : ∀ c : ℝ, 0 < c → ¬ ProjectionBound n m r (d-1) c) (ep : 0 < ε) :
    IsGLB {y | ∃ F : Finset (Mat n m), LeadFamily r F ∧ IsGreatest (leadLevels d ε F) y}
      (leadAt n m r d ε) := by
  refine family_inf _ _ (leadLevels_closed d ε) ?_ ?_
  · rintro F x y xy ⟨p,hp,one,ok⟩
    exact ⟨p,hp,one,fun G sub low =>
      (mul_le_mul_of_nonneg_right xy (Nat.cast_nonneg _)).trans (ok G sub low)⟩
  have eq : {h | ∀ F : Finset (Mat n m), LeadFamily r F → h ∈ leadLevels d ε F} =
      {h | LeadTest n m r d ε h} := by
    ext h
    constructor
    · intro ok z _ F good
      rcases F.eq_empty_or_nonempty with e|ne
      · let a := ((n:ℝ)*m)⁻¹
        refine ⟨fun _ => a,fun _ => by unfold a; positivity,?_,fun G sub _ => ?_⟩
        · simp [a,Entry]; field_simp
        · have eg := subset_empty.mp (e ▸ sub)
          simp [eg,leadTerm]
      exact ok F ⟨ne,z,good⟩
    · rintro test F ⟨⟨X,hX⟩,z,good⟩
      exact test z ⟨X,good X hX⟩ F good
  have cl : IsClosed {h | LeadTest n m r d ε h} := by
    rw [← eq]
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun F => isClosed_iInter fun _ => leadLevels_closed d ε F
  obtain ⟨c,_,ok⟩ := large
  have bd : BddAbove {h | LeadTest n m r d ε h} :=
    ⟨1 / (d.factorial:ℝ),fun _ h => LeadTest.factorial h hn hm dp dim ep small⟩
  rw [eq]
  exact ⟨cl.csSup_mem ⟨_,ok.lead hn hm ε⟩ bd,fun _ h => le_csSup bd h⟩

private theorem bernLevel_one {q : ℝ} {F : Finset (Mat n m)}
    (ne : F.Nonempty) (h : q ∈ bernLevels b F) : q ≤ 1 := by
  obtain ⟨X,hX⟩ := ne
  obtain ⟨p,_,_,_,pass⟩ := h
  simpa [ObservationCut,bern_total] using pass {X} (singleton_subset_iff.mpr hX)

/-- Every nonempty finite test has an attained maximum success probability. -/
theorem bernLevels_maximum (hb : 0 ≤ b) {F : Finset (Mat n m)} (ne : F.Nonempty) :
    IsGreatest (bernLevels b F) (sSup (bernLevels b F)) := by
  have bd : BddAbove (bernLevels b F) := ⟨1,fun _ h => bernLevel_one ne h⟩
  have nz : (bernLevels b F).Nonempty := by
    refine ⟨0,fun _ => 0,fun _ => le_rfl,fun _ => zero_le_one,by simpa using hb,?_⟩
    intro G _
    unfold ObservationCut
    rw [zero_mul]
    exact sum_nonneg fun A _ => mul_nonneg
      ((bern_law _ (fun _ => le_rfl) (fun _ => zero_le_one)).1 A) (Nat.cast_nonneg _)
  exact ⟨(bernLevels_closed b F).csSup_mem nz bd,fun _ h => le_csSup bd h⟩

/-- The optimal probability equals the infimum of the individual finite
maxima, without requiring a single finite family to realize that infimum. -/
theorem bernValue_inf (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n) (hb : 0 ≤ b) :
    IsGLB {y | ∃ F : Finset (Mat n m), LeadFamily r F ∧ IsGreatest (bernLevels b F) y}
      (bernValue n m r b) := by
  refine family_inf _ _ (bernLevels_closed b) ?_ ?_
  · rintro F x y xy ⟨p,hp,up,cost,ok⟩
    exact ⟨p,hp,up,cost,fun G sub =>
      (mul_le_mul_of_nonneg_right xy (Nat.cast_nonneg _)).trans (ok G sub)⟩
  have best := bern_maximum n m r hb
  constructor
  · rintro F ⟨⟨X,hX⟩,z,good⟩
    have pass := (bern_iff_cuts (sub_le_self _ best.1.1)).mp best.1.2.2
    simpa only [sub_sub_cancel] using pass z ⟨X,good X hX⟩ F good
  · intro q hq
    rcases le_total q 0 with neg|pos
    · exact neg.trans best.1.1
    have qu : q ≤ 1 := by
      obtain ⟨D⟩ := geometry hr hrm hmn
      obtain ⟨X,S,eq⟩ := flat_realized (hr.trans_le (hrm.trans hmn))
        (hr.trans_le hrm) (D.family (Equiv.refl _))
      exact bernLevel_one (singleton_nonempty X) (hq {X} ⟨singleton_nonempty _,_,
        fun Y hy => by rw [mem_singleton.mp hy]; exact ⟨S,eq⟩⟩)
    refine best.2 ⟨pos,qu,(bern_iff_cuts (sub_le_self _ pos)).mpr ?_⟩
    intro z _ F good
    rw [sub_sub_cancel]
    rcases F.eq_empty_or_nonempty with e|ne
    · refine ⟨fun _ => 0,fun _ => le_rfl,fun _ => zero_le_one,by simpa using hb,?_⟩
      intro G sub
      have eg := subset_empty.mp (e ▸ sub)
      simp [ObservationCut,eg]
    exact hq F ⟨ne,z,good⟩

end
end MatrixCompletion.Nonadaptive
