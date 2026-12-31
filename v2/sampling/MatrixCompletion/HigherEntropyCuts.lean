import MatrixCompletion.HigherEntropy

/-! # Two batches from a finite projection condition

The short lists may depend on the entire finite test. They only have to cover
a fixed fraction of targets in expectation, averaged over that test.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r k ℓ : ℕ} {a b B L δ : ℝ}
  {F : Finset (Mat n m)} {z : Scores n m} {p : Law n m}

namespace Entropy

private theorem restrict_proj {Ω T : Sample n m} (sub : Ω ⊆ T) (X : Mat n m) :
    sampleProj Ω (sampleProj T X) = sampleProj Ω X := by
  ext i j
  by_cases h : (i,j) ∈ Ω
  · simp [sampleProj,h,sub h]
  simp [sampleProj,h]

/-- Group a finite test by the first batch, then distinguish the remaining
candidates by their second-batch values. -/
private theorem project_fibers (G : Finset (Mat n m)) (sub : G ⊆ F)
    {Ω T U : Sample n m} (hΩ : Ω ⊆ U) (hT : T ⊆ U) :
    (∑ Y ∈ G.image (sampleProj Ω), (((G.filter fun X => sampleProj Ω X = Y).image
      (sampleProj T)).card:ℝ)) ≤ ((F.image (sampleProj U)).card:ℝ) := by
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card (image_mono (f:=sampleProj U) sub)))
  have maps : Set.MapsTo (sampleProj Ω) (↑(G.image (sampleProj U)))
      (↑(G.image (sampleProj Ω))) := by
    intro Y hy
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hy
    rw [restrict_proj hΩ]
    exact mem_image_of_mem _ hX
  rw [← Nat.cast_sum,Nat.cast_le,card_eq_sum_card_fiberwise maps]
  refine sum_le_sum fun Y _ => ?_
  apply card_le_card_of_surjOn (sampleProj T)
  intro Z hz
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
  exact ⟨sampleProj U X,mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,
    (restrict_proj hΩ X).trans (mem_filter.mp hx).2⟩, restrict_proj hT X⟩

private theorem short_gain (h : InProfile r z F) (hr : 0 < r) (hB : 1 ≤ B)
    (dom : ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e)
    (hL : 0 ≤ L) (size : (F.card:ℝ) ≤ Real.exp L) (ℓ : ℕ) :
    F.card * Real.exp (-(2*r) - L * Real.exp (-(ℓ:ℝ)/B)) ≤
        ∑ y : Fin ℓ → Entry n m, (∏ t, p.prob (y t)) *
          ((F.image (sampleProj (univ.image y))).card:ℝ) := by
  refine le_trans ?_ (list_gain h hr hB dom ℓ)
  rcases F.eq_empty_or_nonempty with emp|ne
  · simp [emp]
  have fp : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have log := (Real.log_le_iff_le_exp fp).mpr size
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub_left ?_ _)) fp.le
  have decay_le : decay B ≤ Real.exp (-1/B) := by
    rw [decay,sub_eq_add_neg,add_comm,← neg_div]
    exact Real.add_one_le_exp _
  rw [mul_comm L]
  have pow := pow_le_pow_left₀ (decay_nn hB) decay_le ℓ
  rw [← Real.exp_nat_mul,← mul_div_assoc,mul_neg_one] at pow
  exact (mul_le_mul_of_nonneg_left (show Real.log F.card - 2*r ≤ L by
    linarith [Nat.cast_nonneg (α:=ℝ) r]) (pow_nonneg (decay_nn hB) ℓ)).trans
      (mul_le_mul_of_nonneg_right pow hL)

private theorem conditioned_cut (h : InProfile r z F) (hr : 0 < r) (hB : 1 ≤ B)
    (dom : ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e)
    (x : Fin k → Entry n m) (G : Finset (Mat n m)) (sub : G ⊆ F)
    (hL : 0 ≤ L) (size : ∀ Y : Mat n m,
      ((G.filter fun X => sampleProj (univ.image x) X = Y).card:ℝ) ≤ Real.exp L) (ℓ : ℕ) :
    G.card * Real.exp (-(2*r) - L * Real.exp (-(ℓ:ℝ)/B)) ≤
        ∑ y : Fin ℓ → Entry n m, (∏ t, p.prob (y t)) *
          ((F.image (sampleProj (univ.image (Fin.append x y)))).card:ℝ) := by
  let f := sampleProj (univ.image x)
  let H := fun Y => G.filter (fun X => f X = Y)
  have eq : G.card = ∑ Y ∈ G.image f, (H Y).card :=
    card_eq_sum_card_fiberwise (s:=G) (f:=f) (t:=G.image f)
      (fun _ hx => mem_image_of_mem _ hx)
  rw [eq,Nat.cast_sum,sum_mul]
  calc
    _ ≤ ∑ Y ∈ G.image f, ∑ y : Fin ℓ → Entry n m, (∏ t, p.prob (y t)) *
          (((H Y).image (sampleProj (univ.image y))).card:ℝ) := by
      refine sum_le_sum fun Y _ => ?_
      exact short_gain (fun X hx => h X (sub (mem_filter.mp hx).1)) hr hB dom hL (size Y) ℓ
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => p.nonneg _)
      apply project_fibers G sub
      · intro e he
        obtain ⟨i,_,rfl⟩ := mem_image.mp he
        exact mem_image.mpr ⟨Fin.castAdd ℓ i,mem_univ _,by simp⟩
      intro e he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact mem_image.mpr ⟨Fin.natAdd k i,mem_univ _,by simp⟩

/-- A first batch of size k may select a subfamily G of each finite test.
The entropy contraction from ℓ additional draws turns this list test into an
ordinary projection cut on the full record. -/
theorem two_batch_cut (h : InProfile r z F) (hr : 0 < r) (hB : 1 ≤ B)
    (dom : ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e)
    (G : (Fin k → Entry n m) → Finset (Mat n m)) (sub : ∀ x, G x ⊆ F)
    (hL : 0 ≤ L) (size : ∀ x (Y : Mat n m),
      (((G x).filter fun X => sampleProj (univ.image x) X = Y).card:ℝ) ≤ Real.exp L)
    (avg : a * F.card ≤ ∑ x, (∏ t, p.prob (x t)) * ((G x).card:ℝ)) (ℓ : ℕ) :
    (a * Real.exp (-(2*r) - L * Real.exp (-(ℓ:ℝ)/B))) * F.card ≤
      ∑ t : Fin (k+ℓ) → Entry n m, (∏ i, p.prob (t i)) *
        ((F.image (sampleProj (univ.image t))).card:ℝ) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Entry n m) k ℓ),
    Fintype.sum_prod_type,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right avg (Real.exp_pos _).le).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (conditioned_cut h hr hB dom x (G x)
    (sub x) hL (size x) ℓ) (prod_nonneg fun _ _ => p.nonneg _)).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Fin.prod_univ_add]
  simp [Fin.appendEquiv,mul_assoc]

end Entropy

/-- A sufficient condition for a single decoder, even when the lists depend
on the finite test family and are never supplied to the decoder. -/
theorem iid_via_list_tests (P : Plan n m) (hr : 0 < r) (hB : 1 ≤ B) (hL : 0 ≤ L)
    (dom : ∀ z, Realized r z → ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * (P z).prob e)
    (lists : ∀ z : Scores n m, ∀ F : Finset (Mat n m), InProfile r z F →
      ∃ G : (Fin k → Entry n m) → Finset (Mat n m), (∀ x, G x ⊆ F) ∧
        (∀ x (Y : Mat n m),
          (((G x).filter fun X => sampleProj (univ.image x) X = Y).card:ℝ) ≤ Real.exp L) ∧
        a * F.card ≤ ∑ x, (∏ t, (P z).prob (x t)) * ((G x).card:ℝ))
    (hu : δ ≤ 1) (target : 1-δ ≤ a * Real.exp (-(2*r) - L * Real.exp (-(ℓ:ℝ)/B))) :
    ∃ A : Decoder n m (k+ℓ), ∀ X : Mat n m, ∀ S : CompactSVD X r, error P A S ≤ δ := by
  apply (iid_plan_iff_cuts P hu).mpr
  intro z F h
  rcases F.eq_empty_or_nonempty with emp|⟨X,hx⟩
  · simp [emp]
  obtain ⟨S,hs⟩ := h X hx
  obtain ⟨G,sub,size,avg⟩ := lists z F h
  exact (mul_le_mul_of_nonneg_right target (Nat.cast_nonneg _)).trans
    (Entropy.two_batch_cut h hr hB (dom z ⟨X,S,hs⟩) G sub hL size avg ℓ)

end
end MatrixCompletion.Nonadaptive
