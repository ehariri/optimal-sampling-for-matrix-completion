import Fast.RectLawBase

/-!
# Physical Bernoulli masks
-/

open Finset Fast.MaskAverage
open scoped Classical
noncomputable section
namespace Fast.RectLaw
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Forgetting extra coordinates does not change any product statistic. -/
theorem factor_mask (p : ℝ) (e : I ↪ J) (s t : I → ℝ) :
    MaskAverage.bernoulli p
      (fun Θ => ∏ i, if i ∈ mask e Θ then s i else t i) =
    MaskAverage.bernoulli p (fun Ω => ∏ i, if i ∈ Ω then s i else t i) := by
  let extend (g : I → ℝ) := Function.extend e g (fun _ => 1)
  have h₁ (g : I → ℝ) (i : I) : extend g (e i) = g i :=
    e.injective.extend_apply _ _ _
  have h₂ (g : I → ℝ) (j : J) (hj : j ∉ univ.map e) : extend g j = 1 :=
    Function.extend_apply' _ _ _ (by simpa using hj)
  have hid (Θ : Finset J) :
      (∏ i, if i ∈ mask e Θ then s i else t i) =
      ∏ j, if j ∈ Θ then extend s j else extend t j := by
    rw [← prod_subset (subset_univ (univ.map e)) (f := fun j =>
      if j ∈ Θ then extend s j else extend t j)
      (fun j _ hj => by simp [h₂ _ j hj]), prod_map]
    simp only [mem_mask,h₁]
  simp only [MaskAverage.bernoulli, hid]
  rw [factor, factor]
  rw [← prod_subset (subset_univ (univ.map e))
    (f := fun j => p * extend s j + (1-p) * extend t j)
    (fun j _ hj => by simp [h₂ _ j hj]), prod_map]
  simp only [h₁]

theorem test_eq (T Ω : Finset I) :
    (∏ i, if i ∈ Ω then (if i ∈ T then (1:ℝ) else 0) else
        (if i ∈ T then 0 else 1)) = if Ω = T then 1 else 0 := by
  by_cases h : Ω = T
  · subst Ω
    rw [if_pos rfl]
    refine prod_eq_one fun i _ => ?_
    by_cases hi : i ∈ T <;> simp [hi]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.ext h)
    refine prod_eq_zero (mem_univ i) ?_
    by_cases h₁ : i ∈ Ω <;> by_cases h₂ : i ∈ T <;> simp_all

theorem point_mask (p : ℝ) (e : I ↪ J) (T : Finset I) :
    MaskAverage.bernoulli p (fun Θ => if mask e Θ = T then 1 else 0) = weight p T := by
  have he := factor_mask p e (fun i => if i ∈ T then 1 else 0)
    (fun i => if i ∈ T then 0 else 1)
  simp only [test_eq] at he
  refine he.trans ?_
  simp [MaskAverage.bernoulli]

/-- Exact distribution of the physical mask for arbitrary functions,
including conditional probabilities over the independent seed. -/
theorem mask_law (p : ℝ) (e : I ↪ J) (f : Finset I → ℝ) :
    MaskAverage.bernoulli p (fun Θ => f (mask e Θ)) = MaskAverage.bernoulli p f := by
  let g (T : Finset I) (Θ : Finset J) : ℝ := (if mask e Θ = T then 1 else 0) * f T
  have hf (Θ : Finset J) : f (mask e Θ) = ∑ T, g T Θ := by simp [g]
  simp only [hf]
  rw [bernoulli_sum _ _ g]
  unfold MaskAverage.bernoulli
  refine sum_congr rfl fun T _ => ?_
  unfold g
  rw [← point_mask p e T, MaskAverage.bernoulli, sum_mul]
  simp only [mul_assoc]

end Fast.RectLaw
