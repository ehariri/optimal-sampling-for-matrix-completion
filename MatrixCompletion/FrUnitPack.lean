import Mathlib

/-! # Packing algebraic integers by the maximum of their conjugates -/

namespace MatrixCompletion.Nonadaptive.FrUnit
noncomputable section
open Module NumberField NumberField.InfinitePlace Classical Finset
variable {L : Type} [Field L] [NumberField L]

theorem norm_prod (a : 𝓞 L) :
    ∏ w : InfinitePlace L, w (a : L) ^ w.mult = (Ideal.absNorm (Ideal.span {a}) : ℝ) := by
  rw [prod_eq_abs_norm,Ideal.absNorm_span_singleton,← Algebra.coe_norm_int]
  rw [Int.cast_natAbs,Int.cast_abs,Rat.cast_abs,Rat.cast_intCast]

theorem absNorm_le {a : 𝓞 L} {R : ℝ} (h : ∀ w : InfinitePlace L, w (a : L) ≤ R) :
    (Ideal.absNorm (Ideal.span {a}) : ℝ) ≤ R ^ finrank ℚ L := by
  rw [← norm_prod,← sum_mult_eq,← Finset.prod_pow_eq_pow_sum]
  exact prod_le_prod (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w _ =>
    pow_le_pow_left₀ (apply_nonneg _ _) (h w) _

private theorem separated {a b : 𝓞 L}
    (h : ∀ w : InfinitePlace L, ‖w.embedding (a : L) - w.embedding (b : L)‖ < 1) :
    a = b := by
  by_contra ne
  have nz : Ideal.span ({a-b} : Set (𝓞 L)) ≠ ⊥ := by
    rwa [Ne,Ideal.span_singleton_eq_bot,sub_eq_zero]
  have pos : 1 ≤ (Ideal.absNorm (Ideal.span {a-b}) : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp nz))
  rw [← norm_prod] at pos
  apply (not_lt_of_ge pos)
  have small (w : InfinitePlace L) : w ((↑(a-b)) : L) < 1 := by
    simpa only [← map_sub,norm_embedding_eq,RingOfIntegers.coe_eq_algebraMap] using h w
  have pp (w : InfinitePlace L) : 0 < w (↑(a-b) : L) :=
    InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr (sub_ne_zero.mpr ne))
  rw [← show ∏ _w : InfinitePlace L, (1:ℝ) = 1 by simp]
  exact prod_lt_prod_of_nonempty (fun w _ => pow_pos (pp w) _) (fun w _ =>
    pow_lt_one₀ (pp w).le (small w) mult_pos.ne') univ_nonempty

private def cell {R x : ℝ} (h : |x| ≤ R) : Fin (⌊4 * R⌋₊ + 1) :=
  ⟨⌊2*(x+R)⌋₊,Nat.lt_succ_of_le (Nat.floor_mono (by linarith only [le_trans (le_abs_self x) h]))⟩

private theorem close {R x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R)
    (eq : cell hx = cell hy) : |x-y| < 1/2 := by
  have ne : ⌊2*(x+R)⌋₊ = ⌊2*(y+R)⌋₊ := congrArg Fin.val eq
  have xlo := Nat.floor_le (show 0 ≤ 2*(x+R) by linarith only [(abs_le.mp hx).1])
  have ylo := Nat.floor_le (show 0 ≤ 2*(y+R) by linarith only [(abs_le.mp hy).1])
  have xhi := Nat.lt_floor_add_one (2*(x+R))
  rw [ne] at xlo xhi
  rw [abs_lt]
  constructor <;> linarith only [xlo,ylo,xhi,Nat.lt_floor_add_one (2*(y+R))]

/-- Count a set of algebraic integers given a bound at every infinite place. -/
theorem pack {R : ℝ} (A : Finset (𝓞 L)) (h : ∀ a ∈ A, ∀ w : InfinitePlace L, w (a : L) ≤ R) :
    A.card ≤ ((⌊4*R⌋₊+1)^2)^Fintype.card (InfinitePlace L) := by
  let z (a : A) (w : InfinitePlace L) := w.embedding (a.val : L)
  have bnd (a : A) (w : InfinitePlace L) : ‖z a w‖ ≤ R := by
    rw [show z a w = w.embedding (a.val : L) from rfl,norm_embedding_eq]
    exact h a.val a.property w
  let f (a : A) (w : InfinitePlace L) :=
    (cell ((Complex.abs_re_le_norm (z a w)).trans (bnd a w)),
      cell ((Complex.abs_im_le_norm (z a w)).trans (bnd a w)))
  have inj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    apply separated
    intro w
    have same := congrFun eq w
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    rw [Complex.sub_re,Complex.sub_im]
    have re : |(z a w).re - (z b w).re| < 1/2 :=
      close ((Complex.abs_re_le_norm (z a w)).trans (bnd a w))
        ((Complex.abs_re_le_norm (z b w)).trans (bnd b w)) (congrArg Prod.fst same)
    have im : |(z a w).im - (z b w).im| < 1/2 :=
      close ((Complex.abs_im_le_norm (z a w)).trans (bnd a w))
        ((Complex.abs_im_le_norm (z b w)).trans (bnd b w)) (congrArg Prod.snd same)
    exact (add_lt_add re im).trans_eq (by norm_num)
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,pow_two]
    using Fintype.card_le_of_injective f inj

theorem packed_real {R : ℝ} (u : 1 ≤ R) (A : Finset (𝓞 L))
    (h : ∀ a ∈ A, ∀ w : InfinitePlace L, w (a : L) ≤ R) :
    (A.card : ℝ) ≤ (5*R)^(2*Fintype.card (InfinitePlace L)) := by
  apply le_trans (Nat.cast_le.mpr (pack A h))
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  linarith only [u,Nat.floor_le (show 0 ≤ 4*R by linarith)]

end
end MatrixCompletion.Nonadaptive.FrUnit
