import MatrixCompletion.HigherEntropyStep

/-! # Counting distinct projection values after additional independent draws -/
namespace MatrixCompletion.Nonadaptive.Entropy
noncomputable section
open Finset Classical Leverage
variable {n m r : ℕ} {F : Finset (Mat n m)} {z : Scores n m} {p : Law n m} {B : ℝ}

private theorem split (e : Entry n m) (f : Finset (Mat n m) → ℝ) :
    ∑ X ∈ F, f (piece F e (atEntry e X)) =
    ∑ y ∈ F.image (atEntry e), ((piece F e y).card:ℝ) * f (piece F e y) := by
  conv_rhs =>
    enter [2,y]
    rw [← nsmul_eq_mul,← sum_const,piece,sum_filter]
  rw [sum_comm (t := F)]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_eq_single_of_mem (atEntry e y) (mem_image_of_mem _ hy)]
  · rw [if_pos rfl]
    rfl
  exact fun _ _ h => if_neg (Ne.symm h)

private theorem projection (F : Finset (Mat n m)) (e : Entry n m)
    {k : ℕ} (x : Fin k → Entry n m) :
    (∑ y ∈ F.image (atEntry e), (((piece F e y).image
      (sampleProj (univ.image x))).card:ℝ)) ≤
      ((F.image (sampleProj (univ.image (Fin.cons e x)))).card:ℝ) := by
  let f := sampleProj (univ.image (Fin.cons e x))
  let g := sampleProj (univ.image x)
  have read (X : Mat n m) : atEntry e (f X) = atEntry e X := by
    have he : e ∈ univ.image (Fin.cons e x) := mem_image.mpr ⟨0,mem_univ _,by simp⟩
    simp [atEntry,f,sampleProj,he]
  have forget (X : Mat n m) : g (f X) = g X := by
    ext i j
    by_cases hi : (i,j) ∈ univ.image x
    · obtain ⟨a,_,eq⟩ := mem_image.mp hi
      have he : (i,j) ∈ univ.image (Fin.cons e x) :=
        mem_image.mpr ⟨a.succ,mem_univ _,by simpa using eq⟩
      simp [g,f,sampleProj,he,hi]
    simp [g,sampleProj,hi]
  have maps : Set.MapsTo (atEntry e) (↑(F.image f)) (↑(F.image (atEntry e))) := by
    intro Y hY
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hY
    rw [read]
    exact mem_image_of_mem _ hX
  rw [← Nat.cast_sum,Nat.cast_le,card_eq_sum_card_fiberwise maps]
  refine sum_le_sum fun y _ => ?_
  apply card_le_card_of_surjOn g
  intro Z hZ
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hZ
  exact ⟨f X,mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,
    (read X).trans (mem_filter.mp hx).2⟩, forget X⟩

/-- A lower bound on the mean number of distinct observations in a finite test. -/
theorem list_gain (h : InProfile r z F) (hr : 0 < r) (hB : 1 ≤ B)
    (dom : ∀ e : Entry n m, z.1 e.1 + z.2 e.2 ≤ B * p.prob e) (k : ℕ) :
    (F.card:ℝ) * gain r B k F ≤ ∑ x : Fin k → Entry n m,
      (∏ t, p.prob (x t)) * ((F.image (sampleProj (univ.image x))).card:ℝ) := by
  induction k generalizing F with
  | zero =>
    rcases F.eq_empty_or_nonempty with emp|ne
    · simp [emp]
    have fp : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr ne
    rw [gain,pow_zero,one_mul,show -(2*(r:ℝ)) - (Real.log F.card - 2*r) =
        -Real.log F.card by ring,Real.exp_neg,Real.exp_log fp,mul_inv_cancel₀ fp.ne',
        Fintype.sum_unique,Fin.prod_univ_zero,one_mul]
    exact_mod_cast card_pos.mpr (ne.image _)
  | succ k ih =>
    let a := Fin.consEquiv (n := k) (fun _ => Entry n m)
    rw [← a.sum_comp,Fintype.sum_prod_type]
    refine (gain_step h hr hB dom k).trans (sum_le_sum fun e _ => ?_)
    rw [split e (gain r B k)]
    calc
      _ ≤ p.prob e * ∑ y ∈ F.image (atEntry e), ∑ x : Fin k → Entry n m,
          (∏ t, p.prob (x t)) * (((piece F e y).image (sampleProj (univ.image x))).card:ℝ) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (p.nonneg e)
        exact ih (fun X hx => h X (mem_filter.mp hx).1)
      _ ≤ _ := by
        rw [sum_comm,mul_sum]
        refine sum_le_sum fun x _ => ?_
        rw [← mul_sum,← mul_assoc,Fin.prod_univ_succ]
        simp only [a,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]
        exact mul_le_mul_of_nonneg_left (projection F e x)
          (mul_nonneg (p.nonneg e) (prod_nonneg fun _ _ => p.nonneg _))

end
end MatrixCompletion.Nonadaptive.Entropy
