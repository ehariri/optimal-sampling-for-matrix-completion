import Fast.Lower.RectSeed
import Fast.Lower.RectBase

/-!
Adapted from the local proof project `optimal-sampling-for-matrix-completion-four`,
module `MatrixCompletion.RectFrame`. This copy uses the present project's
definitions of masks, compact singular decompositions and incoherence.
-/

/-! # Equal-leverage frames and padding on the shorter side -/

namespace MatrixCompletion.Minimax
noncomputable section
open Finset Classical

/-- With width rounded up from d/r we can always fit at least half the columns. -/
private theorem blocks_fit {d r : ℕ} (hr : 0 < r) (hrd : r ≤ d) :
    ((r+1)/2) * ⌈(d:ℝ)/r⌉₊ ≤ d := by
  let w := ⌈(d:ℝ)/r⌉₊
  change ((r+1)/2) * w ≤ d
  by_cases hw : w ≤ 1
  · exact (Nat.mul_le_mul_left _ hw).trans (by omega)
  have rr : (0:ℝ) < r := by exact_mod_cast hr
  have lo : ((w - 1 : ℕ):ℝ) < d / (r:ℝ) := Nat.lt_ceil.mp (by change w-1 < w; omega)
  have hd : (w-1)*r < d := by exact_mod_cast (lt_div_iff₀ rr).mp lo
  have aux : (w-1)*r + r = w*r := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (by nlinarith)]
  have w2 : 2 ≤ w := by omega
  have r1 : 1 ≤ r := hr
  nlinarith [Nat.mul_le_mul_left w (show 2*((r+1)/2) ≤ r+1 by omega)]

/-- Put ⌈r/2⌉ localized columns first, in the same order for every frame. -/
theorem localized_frame {d r : ℕ} (hr : 0 < r) (hrd : r ≤ d) :
    Nonempty (LocalizedFrame d r ((r:ℝ)/d) (⌈(d:ℝ)/r⌉₊ : ℝ)) := by
  let w := ⌈(d:ℝ)/r⌉₊
  have hd := hr.trans_le hrd
  have rr : (0:ℝ) < r := by exact_mod_cast hr
  have hw : 1 ≤ w := Nat.one_le_ceil_iff.mpr (by positivity)
  have high : d ≤ w*r := by exact_mod_cast (div_le_iff₀ rr).mp (Nat.le_ceil ((d:ℝ)/r))
  obtain ⟨U,B,f,g,e,disj,size,supp⟩ := localize_blocks hd hrd
    (show (r+1)/2 ≤ r by omega) hw (blocks_fit hr hrd) high
  let j : Fin ((r+1)/2) ↪ Fin r :=
    ⟨locIndex, fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin r → ℕ) eq)⟩
  have hp := Equiv.Perm.isMultiplyPretransitive (Fin r) ((r+1)/2)
  obtain ⟨σ,hσ⟩ := (MulAction.isMultiplyPretransitive_iff.mp hp) j f
  let V : Mat d r := fun a l => U a (σ l)
  refine ⟨⟨V,?_,?_,B,disj,?_,?_⟩⟩
  · ext i l
    simpa [V,Matrix.mul_apply,Matrix.one_apply,σ.injective.eq_iff]
      using congrFun (congrFun g (σ i)) (σ l)
  · intro a
    change ∑ l, (U a (σ l))^2 ≤ _
    rw [Equiv.sum_comp σ (fun l => (U a l)^2)]
    exact (e a).le
  · intro b
    exact le_of_eq (congrArg (Nat.cast : ℕ → ℝ) (size b))
  · intro b a ha
    have hb : σ (locIndex (r:=r) b) = f b :=
      congrArg (fun t : Fin ((r+1)/2) ↪ Fin r => t b) hσ
    simp only [V,hb,supp b a ha]


/-- Zero padding preserves orthonormality and the sizes of all designated supports. -/
private theorem pad_localized {d s r : ℕ} {a w lev width : ℝ}
    (F : LocalizedFrame d r a w) (hds : d ≤ s)
    (hlev : a ≤ lev) (h0 : 0 ≤ lev) (hw : w ≤ width) :
    Nonempty (LocalizedFrame s r lev width) := by
  let e : (Fin d ⊕ Fin (s-d)) ≃ Fin s := Fintype.equivFinOfCardEq (by simp; omega)
  let f : Fin d ↪ Fin s := ⟨fun i => e (.inl i), e.injective.comp Sum.inl_injective⟩
  let P : (Fin d ⊕ Fin (s-d)) → Fin r → ℝ
    | .inl i => F.U i
    | .inr _ => 0
  let V : Mat s r := fun i => P (e.symm i)
  refine ⟨⟨V,?_,?_,fun j => (F.blocks j).map f,?_,?_,?_⟩⟩
  · ext j k
    change (∑ i, P (e.symm i) j * P (e.symm i) k) = _
    rw [e.symm.sum_comp (fun i => P i j * P i k), Fintype.sum_sum_type]
    simpa [P,Matrix.mul_apply] using congrFun (congrFun F.gram j) k
  · intro i
    change (∑ j, (P (e.symm i) j)^2) ≤ lev
    cases e.symm i with
    | inl a => exact (F.leverage a).trans hlev
    | inr _ => simpa [P] using h0
  · intro i j ne
    exact (Finset.disjoint_map f).mpr (F.disj i j ne)
  · intro i
    rw [card_map]
    exact (F.size i).trans hw
  · intro j i hi
    obtain ⟨x,rfl⟩ := e.surjective i
    simp only [V,e.symm_apply_apply]
    cases x with
    | inl a => exact F.supp j a (fun ha => hi (mem_map.mpr ⟨a,ha,rfl⟩))
    | inr _ => rfl

/-- The short-side frame uses max(r,⌈s/μ⌉) rows and leaves the others zero.
The width bound saturates when μr reaches s. -/
theorem short_frame {s r : ℕ} {μ : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hμ : 1 ≤ μ) :
    Nonempty (LocalizedFrame s r (μ*r/s) (2*s/min (μ*r) (s:ℝ))) := by
  let d := max r ⌈(s:ℝ)/μ⌉₊
  let h := min (μ*r) (s:ℝ)
  have rr : (0:ℝ) < r := by exact_mod_cast hr
  have sr : (0:ℝ) < s := by exact_mod_cast hr.trans_le hrs
  have mp : 0 < μ := zero_lt_one.trans_le hμ
  have hp : 0 < h := by unfold h; positivity
  have hrd : r ≤ d := le_max_left _ _
  have hds : d ≤ s :=
    max_le hrs (Nat.ceil_le.mpr ((div_le_iff₀ mp).mpr (le_mul_of_one_le_right sr.le hμ)))
  obtain ⟨F⟩ := localized_frame hr hrd
  refine pad_localized F hds ?_ (by positivity) ?_
  · have dp : (0:ℝ) < d := by exact_mod_cast hr.trans_le hrd
    have sd : (s:ℝ)/μ ≤ d := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    apply (div_le_div_iff₀ dp sr).mpr
    nlinarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ mp).mp sd) rr.le]
  · let m := ⌈(s:ℝ)/h⌉₊
    have one : 1 ≤ (s:ℝ)/h := (one_le_div hp).mpr (min_le_right _ _)
    have m1 : 1 ≤ m := Nat.one_le_ceil_iff.mpr (by positivity)
    have fit : d ≤ m*r := by
      apply max_le (le_mul_of_one_le_left (Nat.zero_le _) m1)
      apply Nat.ceil_le.mpr
      rw [Nat.cast_mul]
      apply (div_le_iff₀ mp).mpr
      have sm : (s:ℝ) ≤ m*h := (div_le_iff₀ hp).mp (Nat.le_ceil _)
      have hm : h ≤ μ*r := min_le_left _ _
      nlinarith only [sm,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) m)]
    have width : ⌈(d:ℝ)/r⌉₊ ≤ m := Nat.ceil_le.mpr ((div_le_iff₀ rr).mpr (by exact_mod_cast fit))
    refine (Nat.cast_le.mpr width : (⌈(d:ℝ)/r⌉₊:ℝ) ≤ m).trans ?_
    change (m:ℝ) ≤ 2*s/h
    rw [mul_div_assoc]
    have ub : (m:ℝ) < s/h + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [ub,one]

end
end MatrixCompletion.Minimax
