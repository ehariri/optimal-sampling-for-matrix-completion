import MatrixCompletion.FourBalanced
import MatrixCompletion.FourGlobal
import MatrixCompletion.Lead

/-! # A local test on 36 balanced observations

Arbitrarily large simultaneous multiplicities, not just a collision
on every mask, characterize failure of four observations. A witness
may depend on the requested multiplicity. -/
namespace MatrixCompletion.Nonadaptive.Four
noncomputable section
open Classical Finset Leverage Projective
variable {n : ℕ} {profiles : Scores n 2 → Prop} {K : ℕ} {F : Finset (Mat n 2)}

/-- Every nonempty fiber of every balanced observation contains at
least K elements of the same family. -/
def Deep (K : ℕ) (F : Finset (Mat n 2)) : Prop :=
  ∀ Ω : Sample n 2, Balanced Ω → ∀ y ∈ F.image (obs Ω),
    K ≤ (F.filter (fun X => obs Ω X = y)).card

/-- One profile per witness. No measurability or genericity assumption. -/
def Cores (profiles : Scores n 2 → Prop) : Prop :=
  ∀ K : ℕ, ∃ (z : Scores n 2) (s : Sample n 2) (F : Finset (Mat n 2)),
    profiles z ∧ F.Nonempty ∧ InProfile 2 z F ∧ (∀ X ∈ F, supp X = s) ∧
      (∀ X ∈ F, normal X = X) ∧ Deep K F

private theorem deep_size (h : Deep K F) {Ω : Sample n 2} (b : Balanced Ω) :
    K * (F.image (obs Ω)).card ≤ F.card := by
  have g := sum_le_sum (s:=F.image (obs Ω)) (h Ω b)
  rw [sum_const,smul_eq_mul,mul_comm,sum_card_fiberwise_eq_card_filter] at g
  exact g.trans (card_filter_le ..)

private def cost (F : Finset (Mat n 2)) :=
  ∑ Ω ∈ univ.filter (Balanced (n:=n)), (F.image (obs Ω)).card

/-- Deleting a fiber with fewer than K elements costs one image value
and cannot create new image values for the other masks. -/
private theorem extract (small : K * cost F < F.card) :
    ∃ G ⊆ F, G.Nonempty ∧ Deep K G := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h : Deep K F
    · exact ⟨F,Subset.rfl,card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) small),h⟩
    unfold Deep at h
    push_neg at h
    obtain ⟨Ω,b,y,hy,sz⟩ := h
    let A := F.filter (fun X => obs Ω X ≠ y)
    have sub : A ⊆ F := filter_subset _ _
    have len : (F.filter (fun X => obs Ω X = y)).card + A.card = F.card :=
      filter_card_add_filter_neg_card_eq_card ..
    have pos : 0 < (F.filter (fun X => obs Ω X = y)).card := by
      obtain ⟨X,hX,eq⟩ := mem_image.mp hy
      exact card_pos.mpr ⟨X,mem_filter.mpr ⟨hX,eq⟩⟩
    have less : A ⊂ F := ⟨sub,by
      intro h
      have := card_le_card h
      omega⟩
    have drop : cost A < cost F := by
      unfold cost
      refine sum_lt_sum (fun U _ => card_le_card (image_mono _ sub)) ?_
      refine ⟨Ω,mem_filter.mpr ⟨mem_univ _,b⟩,card_lt_card ?_⟩
      refine ⟨image_mono _ sub,fun inc => ?_⟩
      obtain ⟨X,hX,eq⟩ := mem_image.mp (inc hy)
      exact (mem_filter.mp hX).2 eq
    have next : K * cost A < A.card := by
      have t := Nat.mul_le_mul_left K drop
      rw [Nat.mul_succ] at t
      omega
    obtain ⟨G,hG,ne,d⟩ := ih A less next
    exact ⟨G,hG.trans sub,ne,d⟩

theorem cores_iff :
    Cores profiles ↔ ¬ ∃ c : ℝ, 0 < c ∧
      ProjBound (fun Ω : Sample n 2 => Ω.card = 4) profiles c := by
  constructor
  · rintro h ⟨c,hc,pr⟩
    let D := Fintype.card (Sample n 2)
    obtain ⟨K,hk⟩ := exists_nat_gt (98*(D:ℝ)/c)
    have kp : 0 < (K:ℝ) := lt_of_le_of_lt (by positivity) hk
    obtain ⟨z,s,F,hz,ne,prof,sup,can,d⟩ := h K
    have b := thick_bound hc pr hz prof sup can
      (show 0 ≤ (F.card:ℝ)/K by positivity)
      (fun Ω hΩ => (le_div_iff₀' kp).mpr (by exact_mod_cast deep_size d hΩ))
    have fp : 0 < (F.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
    have ch := (div_lt_iff₀ hc).mp hk
    change _ ≤ 98*(D:ℝ)*_ at b
    rw [← mul_div_assoc,le_div_iff₀ kp] at b
    exact (mul_lt_mul_of_pos_right ch fp).not_ge (by linarith only [b])
  intro no K
  let D := Fintype.card (Sample n 2)
  have dp : 0 < D := Fintype.card_pos
  have nn : ¬ ∃ c : ℝ, 0 < c ∧ ProjBound Balanced profiles c := by
    rintro ⟨c,hc,pr⟩
    apply no
    refine ⟨c,hc,fun z hz s F prof sup can => (pr z hz s F prof sup can).trans ?_⟩
    apply sum_le_sum
    intro Ω _
    split
    · next h => exact (if_pos (And.intro (balanced_card h.1) h.2)).symm.le
    · split <;> positivity
  obtain ⟨z,hz,s,F,ne,prof,sup,can,lt⟩ :=
    (projective_zero _ _).mp (mt (projective_reduction _ _).mp nn)
      (1/((K+1:ℝ)*D)) (by positivity)
  have nz (j : Fin 2) : ∃ i, (i,j) ∈ s := by
    obtain ⟨X,hx⟩ := ne
    obtain ⟨S,_⟩ := prof X hx
    obtain ⟨i,hi⟩ := col_nonzero S j
    exact ⟨i,by rw [← sup X hx]; exact mem_supp.mpr hi⟩
  have est : (cost F : ℝ) ≤ D * test Balanced s F := by
    unfold cost
    rw [Nat.cast_sum,sum_filter]
    apply sum_bound
    intro Ω
    split
    · next hb => exact paired_change sup nz hb
    · exact sum_nonneg fun _ _ => ite_nonneg (Nat.cast_nonneg _) le_rfl
  rw [one_div,inv_mul_eq_div,lt_div_iff₀' (by positivity)] at lt
  have bound : K * cost F < F.card := by
    have m := mul_le_mul_of_nonneg_left est (show 0 ≤ (K:ℝ)+1 by positivity)
    have : (K:ℝ) * cost F < F.card := by linarith only [m,lt,Nat.cast_nonneg (α:=ℝ) (cost F)]
    exact_mod_cast this
  obtain ⟨G,sub,g,d⟩ := extract bound
  exact ⟨z,s,G,hz,g,fun X h => prof X (sub h),fun X h => sup X (sub h),fun X h => can X (sub h),d⟩

theorem four_cores :
    (FirstPositive 4 2 2 5 ↔ Cores (n:=4) (fun _ => True)) ∧
    (FirstPositive 4 3 2 5 ↔ Cores (n:=4) (fun _ => True)) ∧
    (FirstPositive 4 2 2 4 ↔ ¬ Cores (n:=4) (fun _ => True)) ∧
    (FirstPositive 4 3 2 4 ↔ ¬ Cores (n:=4) (fun _ => True)) := by
  have eq : Cores (n:=4) (fun _ => True) ↔ GlobalSparse := by
    rw [cores_iff,← four_global_test,fixed_positive_projective (by decide : 4 ≤ 4*2)]
  rw [eq]
  exact four_global_iff

/-- The alternative determines the fixed-shape Bernoulli equivalent. -/
theorem four_bern {m : ℕ} (hm : m = 2 ∨ m = 3) :
    let d : ℕ := if Cores (n:=4) (fun _ => True) then 5 else 4
    0 < leadStar 4 m 2 d ∧
      Asymptotics.IsEquivalent (nhdsWithin 0 (Set.Ioi 0))
        (fun q => budget .bernoulli 4 m 2 (1-q))
        (fun q => (q/leadStar 4 m 2 d)^((1:ℝ)/d)) := by
  intro d
  have sd : FirstPositive 4 m 2 d := by
    unfold d
    split
    · next h => rcases hm with rfl|rfl
                · exact four_cores.1.mpr h
                · exact four_cores.2.1.mpr h
    · next h => rcases hm with rfl|rfl
                · exact four_cores.2.2.1.mpr h
                · exact four_cores.2.2.2.mpr h
  have ht := bern_leading_equiv (by decide) (by omega) (by omega) sd
  exact ⟨ht.1,ht.2.2⟩

end
end MatrixCompletion.Nonadaptive.Four
