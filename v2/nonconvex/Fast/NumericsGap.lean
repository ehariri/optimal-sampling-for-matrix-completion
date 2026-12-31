import Fast.NumericsStarts

/-!
# Spectral comparisons for the two power starts

All operators use the new scale as unit. A dimension argument and two
orthogonal decompositions transfer a tail bound or a floor to the
corresponding ordered block, without choosing individual singular vectors
at a multiple singular value.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Transport
noncomputable section
namespace Fast.Numerics

variable {n q r s : ℕ} {Y Z : Sq n} {W : Block n s} {α β : ℝ}

theorem Ortho.pythagoras (h : Ortho W) (x : Row n) :
    ‖x‖^2 = ‖(W†) x‖^2 + ‖off W x‖^2 := by
  change _ = _ + ‖x - W ((W†) x)‖^2
  rw [norm_sub_sq_real, h, ← adjoint_inner_left, real_inner_self_eq_norm_sq]
  ring

theorem off_zero {x : Row n} (h : (W†) x = 0) : off W x = x := by
  change x - W ((W†) x) = x
  rw [h, map_zero, sub_zero]

theorem overlap {U : Block n r}
    (hu : Ortho U) (hU : ∀ x, α * ‖U x‖ ≤ ‖Y (U x)‖)
    (hl : ∀ x, (W†) x = 0 → ‖Y x‖ ≤ β * ‖x‖) (hgap : β < α) :
    Function.Injective ((W†).comp U).toLinearMap := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hn
  have he := (hU x).trans (hl (U x) hx)
  rw [hu] at he
  exact (mul_lt_mul_of_pos_right hgap (norm_pos_iff.mpr hn)).not_ge he

theorem overlap_surjective {U : Block n r}
    (h : Function.Injective ((W†).comp U).toLinearMap) (hd : s ≤ r) :
    Function.Surjective ((W†).comp U) := by
  have he : r ≤ s := by simpa [Row, Vec] using LinearMap.finrank_le_finrank_of_injective h
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Row, Vec, le_antisymm he hd] :
      Module.finrank ℝ (Row r) = Module.finrank ℝ (Row s))).mp h

namespace Band
variable (b : Band Y r)

theorem pythagoras (x : Row n) :
    ‖Y x‖^2 = ‖b.S ((b.V†) x)‖^2 + ‖b.rest x‖^2 := by
  have he : b.U (b.S ((b.V†) x)) + b.rest x = Y x := by
    change (b.top + b.rest) x = Y x
    rw [rest, add_sub_cancel]
  have ho : (b.U†) (b.rest x) = 0 := by
    change ((b.U†).comp b.rest) x = 0
    rw [b.annihilate, zero_apply]
  rw [← he, norm_add_sq_real, b.left, ← adjoint_inner_right, ho, inner_zero_right]
  ring

theorem high (hf : ∀ x, α * ‖x‖ ≤ ‖b.S x‖) (x : Row r) :
    α * ‖b.V x‖ ≤ ‖Y (b.V x)‖ := by
  change _ ≤ ‖(Y.comp b.V) x‖
  rw [b.right, b.forward, comp_apply, b.left]
  exact hf x

theorem low (ht : ‖b.rest‖ ≤ β) (x : Row n) (hx : (b.V†) x = 0) :
    ‖Y x‖ ≤ β * ‖x‖ := by
  have he := b.rest.le_of_opNorm_le ht x
  rw [← b.right_low, comp_apply, off_zero hx] at he
  exact he

theorem restricted_tail (x : Row n) : b.rest (off b.V x) = b.rest x := by
  change (b.rest.comp (off b.V)) x = _
  rw [b.low_right]

/-- If Y is small on the kernel of a test map with at most r rows,
and b lies above that threshold, the rest is below that threshold. -/
theorem tail_bound (hf : ∀ x, α * ‖x‖ ≤ ‖b.S x‖)
    (hl : ∀ x, (W†) x = 0 → ‖Y x‖ ≤ β * ‖x‖) (hgap : β < α)
    (hβ : 0 ≤ β) (hd : s ≤ r) : ‖b.rest‖ ≤ β := by
  have hs := overlap_surjective (overlap b.right (b.high hf) hl hgap) hd
  apply opNorm_le_bound _ hβ
  intro x
  obtain ⟨y, hy⟩ := hs ((W†) x)
  let z := x - b.V y
  have hz : (W†) z = 0 := by
    unfold z
    rw [map_sub, ← comp_apply, hy, sub_self]
  have he : off b.V z = off b.V x := by
    unfold z
    rw [map_sub, ← comp_apply (off b.V), b.right.exact, zero_apply, sub_zero]
  have hr : b.rest z = b.rest x := by
    rw [← b.restricted_tail z, he, b.restricted_tail]
  have hp := pow_le_pow_left₀ (norm_nonneg _) (hl z hz) 2
  rw [b.pythagoras, hr, mul_pow, b.right.pythagoras z, he, mul_add] at hp
  have hh := pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_right hgap.le (norm_nonneg _)).trans (hf ((b.V†) z))) 2
  rw [mul_pow] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, b.right.pythagoras x, mul_add]
  linarith only [hp, hh, mul_nonneg (sq_nonneg β) (sq_nonneg ‖(b.V†) x‖)]

/-- Converse comparison from an s-dimensional subspace with a large
minimum gain to the retained block. -/
theorem floor_bound (hw : Ortho W)
    (hh : ∀ x, α * ‖W x‖ ≤ ‖Y (W x)‖)
    (ht : ‖b.rest‖ < α) (hd : r ≤ s) (x : Row r) : α * ‖x‖ ≤ ‖b.S x‖ := by
  have hs := overlap_surjective (overlap hw hh (b.low le_rfl) ht) hd
  obtain ⟨y, hy⟩ := hs x
  change (b.V†) (W y) = x at hy
  have ha : 0 ≤ α := (norm_nonneg _).trans ht.le
  have hp := pow_le_pow_left₀ (by positivity) (hh y) 2
  rw [b.pythagoras, mul_pow, b.right.pythagoras, hy, mul_add] at hp
  have hl := pow_le_pow_left₀ (norm_nonneg _) (b.rest.le_of_opNorm_le ht.le
    (off b.V (W y))) 2
  rw [b.restricted_tail, mul_pow] at hl
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  linarith only [hp, hl]

end Band

namespace Plus
variable (u : Plus Y q)

theorem floor (x : Row q) : 1/4 * ‖x‖ ≤ ‖u.S x‖ := by
  have h := (u.R†).le_of_opNorm_le ((adjoint.norm_map _).le.trans u.inverse_bound) (u.S x)
  have he : (u.R†).comp u.S = ContinuousLinearMap.id ℝ (Row q) := by
    simpa only [adjoint_comp, u.symmetric, adjoint_id] using
      congrArg (fun D : Sq q => D†) u.inv
  rw [← comp_apply, he, id_apply] at h
  linarith only [h]

/-- At unoccupied scales the true singular values are at least 16 or at
most 1/8 in normalized units. The perturbation is at most 1/100. -/
theorem unoccupied (hw : Ortho W)
    (hf : ∀ x, 16 * ‖W x‖ ≤ ‖Z (W x)‖)
    (ht : ∀ x, (W†) x = 0 → ‖Z x‖ ≤ 1/8 * ‖x‖) (he : ‖Y-Z‖ ≤ 1/100) :
    q = s ∧ (∀ x, 15 * ‖x‖ ≤ ‖u.S x‖) ∧ ‖u.toBand.rest‖ ≤ 14/100 := by
  have hh (x : Row s) : 15 * ‖W x‖ ≤ ‖Y (W x)‖ := by
    have h := (Y-Z).le_of_opNorm_le he (W x)
    rw [sub_apply, norm_sub_rev] at h
    linarith only [h, hf x, norm_le_norm_sub_add (Z (W x)) (Y (W x)),
      norm_nonneg (W x)]
  have hl (x : Row n) (hx : (W†) x = 0) : ‖Y x‖ ≤ 14/100 * ‖x‖ := by
    have h := (Y-Z).le_of_opNorm_le he x
    rw [sub_apply] at h
    linarith only [h, ht x hx, norm_le_norm_sub_add (Y x) (Z x), norm_nonneg x]
  have hq : q ≤ s := by
    simpa [Row, Vec] using LinearMap.finrank_le_finrank_of_injective
      (overlap u.right (u.toBand.high u.floor) hl (by norm_num))
  have hs : s ≤ q := by
    simpa [Row, Vec] using LinearMap.finrank_le_finrank_of_injective
      (overlap hw hh (u.toBand.low u.tail) (by norm_num))
  exact ⟨le_antisymm hq hs, u.toBand.floor_bound hw hh (u.tail.trans_lt (by norm_num)) hq,
    u.toBand.tail_bound u.floor hl (by norm_num) (by norm_num) hs⟩

/-- At occupied scales the rank-r leading singular block has a tail
no larger than the perturbation. -/
theorem leading_tail (b : Band Y r)
    (hf : ∀ x, ‖b.rest‖ * ‖x‖ ≤ ‖b.S x‖)
    {V : Block n r} (hz : ∀ x, (V†) x = 0 → Z x = 0)
    (he : ‖Y-Z‖ ≤ 1/100) : ‖b.rest‖ ≤ 1/100 := by
  by_contra! ht
  apply ht.not_ge
  apply b.tail_bound (W := V) hf _ ht (by norm_num) le_rfl
  intro x hx
  have h := (Y-Z).le_of_opNorm_le he x
  rw [sub_apply, hz x hx, sub_zero] at h
  exact h

/-- Containment in any singular block of the same matrix whose
complement lies strictly below the selection threshold. -/
theorem inside (b : Band Y r) (hb : ‖b.rest‖ < 1/4) :
    u.V = b.V.comp ((b.V†).comp u.V) := by
  have hf : ((off b.U).comp u.U).comp u.S = b.rest.comp ((off b.V).comp u.V) := by
    rw [comp_assoc, ← u.forward, ← comp_assoc (off b.U), b.left_low,
      ← comp_assoc b.rest, b.low_right]
  have ha : ((off b.V).comp u.V).comp u.S = (b.rest†).comp ((off b.U).comp u.U) := by
    have hlow : (b.rest†).comp (off b.U) = b.rest† := by
      simpa only [adjoint_comp, off_adjoint] using congrArg (fun A : Sq n => A†) b.low_left
    rw [comp_assoc, ← u.backward, ← comp_assoc (off b.V), ← b.reduce_adj,
      ← comp_assoc (b.rest†), hlow]
    rw [← b.left_low, adjoint_comp, off_adjoint]
  have bound {A : Sq n} {L R : Block n q} (h : L.comp u.S = A.comp R)
      (hn : ‖A‖ = ‖b.rest‖) : ‖L‖ ≤ ‖b.rest‖ * ‖R‖ * 4 := by
    have h₁ : (A.comp R).comp u.R = L := by rw [← h, comp_assoc, u.inv, comp_id]
    rw [← h₁, ← hn]
    exact (opNorm_comp_le _ _).trans (mul_le_mul (opNorm_comp_le _ _)
      u.inverse_bound (norm_nonneg _) (by positivity))
  have h₁ := bound hf rfl
  have h₂ := bound ha (adjoint.norm_map _)
  have heq : (off b.V).comp u.V = 0 := by
    by_contra hx
    have hx' : 0 < ‖(off b.U).comp u.U‖ + ‖(off b.V).comp u.V‖ :=
      add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr hx)
    linarith only [h₁, h₂, mul_lt_mul_of_pos_right hb hx']
  rw [split, sub_eq_zero] at heq
  exact heq

end Plus
end Fast.Numerics
