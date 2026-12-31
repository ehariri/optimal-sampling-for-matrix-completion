import MatrixCompletion.FrUnitTower

/-! # Quantizing the errors of a Minkowski box -/

namespace MatrixCompletion.Nonadaptive.FrUnit
noncomputable section
open Module NumberField NumberField.InfinitePlace Finset Classical

/-- A geometric weight gives a uniform count for vectors of small total size. -/
private theorem short_codes {ι : Type} [Fintype ι] {m : ℕ} (A : Finset (ι → ℕ))
    (small : ∀ x ∈ A, ∑ i, x i ≤ m) : A.card ≤ 2^(Fintype.card ι + m) := by
  let g (i : ι) (j : ℕ) := ((1:ℝ)/2)^j
  let T := range (m+1)
  have sub : A ⊆ Fintype.piFinset (fun _ => T) := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have le := single_le_sum (f:=x) (s:=univ) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact mem_range.mpr (Nat.lt_succ_of_le (le.trans (small x hx)))
  have s : ∑ i ∈ T, ((1:ℝ)/2)^i ≤ 2 := by
    unfold T
    rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1),div_le_iff_of_neg (by norm_num)]
    linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (m+1)]
  have le : (A.card:ℝ) * (1/2)^m ≤ 2^Fintype.card ι := by
    calc
      _ = ∑ _x ∈ A, ((1:ℝ)/2)^m := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ A, ∏ i, g i (x i) := by
        refine sum_le_sum fun x hx => ?_
        unfold g
        rw [prod_pow_eq_pow_sum]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (small x hx)
      _ ≤ ∑ x ∈ Fintype.piFinset (fun _ => T), ∏ i, g i (x i) :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
          prod_nonneg fun _ _ => by unfold g; positivity
      _ ≤ 2^Fintype.card ι := by
        rw [sum_prod_piFinset T g]
        unfold g
        rw [prod_const,card_univ]
        exact pow_le_pow_left₀ (sum_nonneg fun i _ => by positivity) s _
  rw [one_div_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),← pow_add] at le
  exact_mod_cast le

namespace FieldData
variable {f M : ℕ} {L : Type} [Field L] [NumberField L] {B : ℝ}
  (D : FieldData L f B)

/-- A box records a single nonzero algebraic integer at each target. -/
structure Boxes (M : ℕ) where
  b : (Fin f → Fin M) → 𝓞 L
  nz : ∀ t, b t ≠ 0
  bound : ∀ t (w : InfinitePlace L), w (b t : L) < 4*B * Real.exp (D.target t w)

theorem boxes (hB : 1 ≤ B) (M : ℕ) : Nonempty (Boxes D M) := by
  choose b nz h using D.box (M:=M) hB
  exact ⟨⟨b,nz,h⟩⟩

namespace Boxes
variable {D} (P : D.Boxes M)

theorem pos (t : Fin f → Fin M) (w : InfinitePlace L) : 0 < w (P.b t : L) :=
  InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr (P.nz t))

def slack (t : Fin f → Fin M) (w : InfinitePlace L) : ℝ :=
  Real.log (4*B) + D.target t w - Real.log (w (P.b t : L))

theorem slack_pos (hB : 1 ≤ B) (t : Fin f → Fin M) (w : InfinitePlace L) :
    0 < P.slack t w := by
  have b := zero_lt_one.trans_le hB
  have h := Real.log_lt_log (P.pos t w) (P.bound t w)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at h
  exact sub_pos.mpr h

theorem slack_sum (t : Fin f → Fin M) :
    ∑ w, P.slack t w ≤ 3 * f * Real.log (4*B) := by
  have nz : Ideal.span ({P.b t} : Set (𝓞 L)) ≠ ⊥ := by
    rw [Ne,Ideal.span_singleton_eq_bot,← Ne]
    exact P.nz t
  have hi : 1 ≤ ∏ w : InfinitePlace L, w (P.b t : L)^w.mult := by
    rw [norm_prod]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp nz)
  have lo := Real.log_nonneg hi
  rw [Real.log_prod _ _ (fun w _ => (pow_pos (P.pos t w) _).ne')] at lo
  have z := D.target_sum t
  simp only [D.complex,Real.log_pow,Nat.cast_ofNat,← mul_sum] at lo z
  unfold slack
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,D.card,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat]
  linarith only [lo,z]

def code (t : Fin f → Fin M) (w : InfinitePlace L) := ⌊P.slack t w⌋₊

def errorBase (B : ℝ) : ℕ := 2^(3 + 3 * ⌈Real.log (4*B)⌉₊)

theorem code_count (hB : 1 ≤ B) :
    (univ.image P.code).card ≤ (errorBase B)^f := by
  let m := 3 * f * ⌈Real.log (4*B)⌉₊
  have small (t) : ∑ w, P.code t w ≤ m := by
    rw [← Nat.cast_le (α:=ℝ),Nat.cast_sum]
    apply le_trans (sum_le_sum (fun w _ => Nat.floor_le (P.slack_pos hB t w).le))
    apply le_trans (P.slack_sum t)
    unfold m
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have bnd := short_codes (m:=m) (univ.image P.code) (by
    rintro y hy
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    exact small t)
  rw [D.card] at bnd
  rw [errorBase,← pow_mul]
  convert bnd using 2
  unfold m
  ring

theorem close (hB : 1 ≤ B) {s t} (h : P.code t = P.code s) (w : InfinitePlace L) :
    |P.slack t w - P.slack s w| < 1 := by
  have eq : ⌊P.slack t w⌋₊ = ⌊P.slack s w⌋₊ := congrFun h w
  have h₁ := Nat.floor_le (P.slack_pos hB t w).le
  have h₂ := Nat.lt_floor_add_one (P.slack t w)
  rw [eq] at h₁ h₂
  rw [abs_lt]
  constructor <;> linarith only [h₁,h₂,Nat.floor_le (P.slack_pos hB s w).le,
    Nat.lt_floor_add_one (P.slack s w)]

end Boxes
end FieldData
end
end MatrixCompletion.Nonadaptive.FrUnit
