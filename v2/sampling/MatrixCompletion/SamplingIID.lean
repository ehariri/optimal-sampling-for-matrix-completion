import MatrixCompletion.SamplingBase
import MatrixCompletion.SamplingPoisson

/-! # Uniform draws with replacement

Count ordered tuples whose range lies in a given set.  Poissonizing their
length makes the inclusion indicators independent Bernoulli variables.
Equality on all subset tests determines the law, by induction on the mask.
-/

namespace MatrixCompletion.Sampling
noncomputable section
open Finset Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Success on the distinct elements of an ordered tuple of `m` uniform draws. -/
def iidSuccess (m : ℕ) (E : Finset α → Prop) : ℝ :=
  (∑ f : Fin m → α, if E (univ.image f) then (1 : ℝ) else 0) / (Fintype.card α : ℝ)^m

theorem iidSuccess_nonneg (m : ℕ) (E : Finset α → Prop) : 0 ≤ iidSuccess m E := by
  unfold iidSuccess
  positivity

theorem iidSuccess_le_one (m : ℕ) (E : Finset α → Prop) : iidSuccess m E ≤ 1 := by
  unfold iidSuccess
  have h : (∑ f : Fin m → α, if E (univ.image f) then (1 : ℝ) else 0) ≤
      (Fintype.card α : ℝ)^m := by
    calc
      _ ≤ ∑ _f : Fin m → α, (1 : ℝ) :=
        sum_le_sum fun f _ => by split <;> norm_num
      _ = _ := by simp
  exact (div_le_div_of_nonneg_right h (by positivity)).trans (div_self_le_one _)

/-- Group the tuples according to their exact support. -/
private theorem iid_sum (m : ℕ) (A : Finset (Finset α)) :
    ∑ s ∈ A, iidSuccess m (· = s) = iidSuccess m (· ∈ A) := by
  unfold iidSuccess
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro f _
  trans (∑ s ∈ A, if univ.image f = s then (1 : ℝ) else 0)
  · exact sum_congr rfl fun s _ => by by_cases h : univ.image f = s <;> simp [h]
  · rw [sum_ite_eq]
    by_cases h : univ.image f ∈ A <;> simp [h]

/-- A tuple has range inside `s` precisely when it is a tuple in `s`. -/
private theorem iid_subset (m : ℕ) (s : Finset α) :
    iidSuccess m (· ∈ s.powerset) = (s.card : ℝ)^m / (Fintype.card α : ℝ)^m := by
  let e : {f : Fin m → α // univ.image f ∈ s.powerset} ≃ (Fin m → ↥s) :=
    { toFun := fun f i => ⟨f.val i, mem_powerset.mp f.property
        (mem_image_of_mem f.val (mem_univ i))⟩
      invFun := fun g => ⟨fun i => (g i).val, mem_powerset.mpr (by
        intro a ha
        obtain ⟨i, _, rfl⟩ := mem_image.mp ha
        exact (g i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold iidSuccess
  congr 1
  trans (∑ f : Fin m → α, if univ.image f ∈ s.powerset then (1 : ℝ) else 0)
  · apply sum_congr rfl
    intro f _
    by_cases h : univ.image f ∈ s.powerset <;> simp only [h, if_true, if_false]
  · rw [sum_boole, ← Fintype.card_subtype, Fintype.card_congr e]
    simp

omit [DecidableEq α] in
private theorem bern_subset (p : ℝ) (s : Finset α) :
    ∑ u ∈ s.powerset, p ^ u.card * (1-p)^(Fintype.card α - u.card) =
      (1-p)^(Fintype.card α - s.card) := by
  calc
    _ = (∑ u ∈ s.powerset, p ^ u.card * (1-p)^(s.card - u.card)) *
          (1-p)^(Fintype.card α - s.card) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro u hu
      have := card_le_card (mem_powerset.mp hu)
      have := card_le_univ s
      rw [mul_assoc, ← pow_add, show s.card - u.card + (Fintype.card α - s.card) =
        Fintype.card α - u.card by omega]
    _ = _ := by rw [sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow, one_mul]

variable [Nonempty α]

theorem iidSuccess_mono {E : Finset α → Prop} (hE : Monotone E) :
    Monotone (fun k => iidSuccess k E) := by
  apply monotone_nat_of_le_succ
  intro m
  have hN : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  let e := Fin.consEquiv (n := m) (fun _ => α)
  let w (k : ℕ) (f : Fin k → α) : ℝ := if E (univ.image f) then 1 else 0
  have h : (∑ f : Fin m → α, w m f) * Fintype.card α ≤
      ∑ f : Fin (m+1) → α, w (m+1) f := by
    rw [← e.sum_comp, Fintype.sum_prod_type, mul_comm]
    calc
      _ = ∑ _a : α, ∑ f : Fin m → α, w m f := by simp
      _ ≤ _ := by
        refine sum_le_sum fun a _ => sum_le_sum fun f _ => ?_
        have hsub : univ.image f ⊆ univ.image (e (a,f)) := by
          intro x hx
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx
          exact mem_image.mpr ⟨i.succ, mem_univ _, Fin.cons_succ (α := fun _ => α) a f i⟩
        unfold w
        by_cases he : E (univ.image f)
        · simp [he, hE hsub he]
        · simp [he]; split <;> norm_num
  change (∑ f, w m f) / (Fintype.card α : ℝ)^m ≤
    (∑ f, w (m+1) f) / (Fintype.card α : ℝ)^(m+1)
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (Fintype.card α : ℝ)^m by positivity)]

private theorem poissonized_subset (t : ℝ) (s : Finset α) :
    HasSum (fun m => ∑ u ∈ s.powerset, pois (t * Fintype.card α) m * iidSuccess m (· = u))
      (∑ u ∈ s.powerset, (1 - Real.exp (-t)) ^ u.card *
        (1 - (1 - Real.exp (-t)))^(Fintype.card α - u.card)) := by
  have hN : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [bern_subset, sub_sub_cancel, ← Real.exp_nat_mul, Nat.cast_sub (card_le_univ s),
    show ((Fintype.card α : ℝ) - s.card) * (-t) =
      t * Fintype.card α * ((s.card : ℝ) / Fintype.card α) - t * Fintype.card α by
        field_simp; ring]
  refine (hasSum_pois_pow _ _).congr_fun fun m => ?_
  rw [← mul_sum, iid_sum, iid_subset, div_pow]

private theorem poissonized_mask (t : ℝ) (s : Finset α) :
    HasSum (fun m => pois (t * Fintype.card α) m * iidSuccess m (· = s))
      ((1 - Real.exp (-t)) ^ s.card * (1 - (1 - Real.exp (-t)))^(Fintype.card α - s.card)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hs : s ∈ s.powerset := mem_powerset.mpr (Subset.refl _)
    have h := (poissonized_subset t s).sub
      (hasSum_sum (s := s.powerset.erase s) (fun u hu =>
        ih u (Finset.ssubset_iff_subset_ne.mpr
          ⟨mem_powerset.mp (mem_erase.mp hu).2, (mem_erase.mp hu).1⟩)))
    simpa only [sum_erase_eq_sub hs, sub_sub_cancel] using h

/-- Poissonizing with mean `t * N` gives the Bernoulli law, even before
assuming that the success event is monotone. -/
theorem poissonized_iid (t : ℝ) (E : Finset α → Prop) :
    HasSum (fun m => pois (t * Fintype.card α) m * iidSuccess m E)
      (bernSuccess (1 - Real.exp (-t)) E) := by
  unfold bernSuccess
  rw [← sum_filter]
  refine (hasSum_sum (s := univ.filter E) (fun s _ => poissonized_mask t s)).congr_fun fun m => ?_
  rw [← mul_sum, iid_sum]
  simp

/-- Transfer a small failure probability to a fixed number of draws. -/
theorem iid_transfer {m : ℕ} {t : ℝ} {E : Finset α → Prop}
    (hE : Monotone E) (ht : 0 ≤ t) (hm : 2 * t * (Fintype.card α : ℝ) ≤ m) :
    1 - iidSuccess m E ≤ 2 * (1 - bernSuccess (1 - Real.exp (-t)) E) := by
  rw [← (poissonized_iid t E).tsum_eq]
  rw [mul_assoc] at hm
  exact poisson_transfer (iidSuccess_mono hE) (fun k => iidSuccess_nonneg k E)
    (fun k => iidSuccess_le_one k E) (by positivity) hm

/-- Transfer a small success probability to a fixed number of draws. -/
theorem iid_success_le {m : ℕ} {t : ℝ} {E : Finset α → Prop}
    (hE : Monotone E) (ht : 0 ≤ t) (hm : 2 * (m : ℝ) ≤ t * (Fintype.card α : ℝ)) :
    iidSuccess m E ≤ 2 * bernSuccess (1 - Real.exp (-t)) E := by
  rw [← (poissonized_iid t E).tsum_eq]
  exact poisson_success_le_of_two_mul (iidSuccess_mono hE) (fun k => iidSuccess_nonneg k E)
    (fun k => iidSuccess_le_one k E) (by positivity) hm

end
end MatrixCompletion.Sampling
