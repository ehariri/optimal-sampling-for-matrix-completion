import Mathlib

/-! # Counting Gaussian integer boxes and circles -/

namespace MatrixCompletion.Nonadaptive.Gauss
open Finset Classical
local notation "ℤ[i]" => GaussianInt

def height (x : ℤ[i]) : ℕ := max x.re.natAbs x.im.natAbs

def line (h : ℕ) : Finset ℤ := Icc (-(h:ℤ)) h

def square (h : ℕ) : Finset ℤ[i] :=
  ((line h) ×ˢ (line h)).image fun p => ⟨p.1,p.2⟩

def shell (h : ℕ) : Finset ℤ[i] := square h \ square (h-1)

def circle (h : ℕ) (d : ℤ[i]) : Finset ℤ[i] :=
  (square (2*h)).filter fun x => x.norm = d.norm

theorem square_card (h : ℕ) : (square h).card = (2*h+1)^2 := by
  have hl : (line h).card = 2*h+1 := by rw [line, Int.card_Icc]; omega
  unfold square
  rw [card_image_of_injective, card_product, hl, sq]
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  exact Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)

theorem mem_square {x : ℤ[i]} {h : ℕ} : x ∈ square h ↔ height x ≤ h := by
  rw [square, mem_image]
  constructor
  · rintro ⟨⟨r,i⟩, hm, rfl⟩
    simp only [mem_product, line, mem_Icc] at hm
    change max r.natAbs i.natAbs ≤ h
    omega
  · intro hm
    refine ⟨(x.re,x.im), ?_, rfl⟩
    unfold height at hm
    simp only [line, mem_product, mem_Icc]
    omega

theorem mem_shell {x : ℤ[i]} {h : ℕ} (hp : 0 < h) : x ∈ shell h ↔ height x = h := by
  rw [shell, mem_sdiff, mem_square, mem_square]
  omega

theorem shell_card {h : ℕ} (hp : 0 < h) : (shell h).card ≤ 12*h := by
  have sub : square (h-1) ⊆ square h :=
    fun _ hx => mem_square.mpr ((mem_square.mp hx).trans (Nat.sub_le _ _))
  rw [shell, card_sdiff_of_subset sub, square_card, square_card]
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [Nat.succ_sub_one, Nat.sub_le_iff_le_add]
  nlinarith

theorem circle_card {h : ℕ} (hp : 0 < h) (d : ℤ[i]) : (circle h d).card ≤ 10*h := by
  let code (x : ℤ[i]) := (x.re, decide (0 ≤ x.im))
  have hcode : (circle h d).card ≤ ((line (2*h)) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn code
    · intro x hx
      have b := mem_square.mp (mem_filter.mp hx).1
      unfold height at b
      simp only [code, mem_coe, mem_product, line, mem_Icc, mem_univ, and_true]
      omega
    intro x hx y hy e
    have hr : x.re = y.re := congrArg Prod.fst e
    have hi : (0 ≤ x.im) ↔ (0 ≤ y.im) := by
      simpa only [code,decide_eq_decide] using congrArg Prod.snd e
    have hn := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hs : x.im ^ 2 = y.im ^ 2 := by
      simp only [Zsqrtd.norm,hr] at hn
      nlinarith
    apply Zsqrtd.ext hr
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h <;> omega
  refine hcode.trans ?_
  rw [card_product, card_univ, Fintype.card_bool, line, Int.card_Icc]
  omega

theorem height_sq (x : ℤ[i]) :
    (height x : ℤ)^2 ≤ x.norm ∧ x.norm ≤ 2 * (height x : ℤ)^2 := by
  have a : x.re ^ 2 ≤ (height x : ℤ)^2 := by
    rw [sq_le_sq, abs_of_nonneg (by positivity : (0:ℤ) ≤ height x)]
    rw [← Int.natCast_natAbs]
    unfold height
    omega
  have b : x.im ^ 2 ≤ (height x : ℤ)^2 := by
    rw [sq_le_sq, abs_of_nonneg (by positivity : (0:ℤ) ≤ height x)]
    rw [← Int.natCast_natAbs]
    unfold height
    omega
  have c : (height x : ℤ)^2 = x.re^2 ∨ (height x : ℤ)^2 = x.im^2 := by
    unfold height
    rcases le_total x.re.natAbs x.im.natAbs with h | h
    · right; rw [max_eq_right h, Int.natCast_natAbs, sq_abs]
    · left; rw [max_eq_left h, Int.natCast_natAbs, sq_abs]
  simp only [Zsqrtd.norm]
  rcases c with c | c <;> constructor <;> nlinarith [sq_nonneg x.re,sq_nonneg x.im]

theorem height_pos {x : ℤ[i]} (h : x ≠ 0) : 0 < height x := by
  by_contra! hn
  have hz : height x = 0 := by omega
  have hu := (height_sq x).2
  rw [hz] at hu
  have hn' := GaussianInt.norm_pos.mpr h
  norm_num at hu
  omega

theorem mem_circle {d e : ℤ[i]} (he : e.norm = d.norm) : e ∈ circle (height d) d := by
  refine mem_filter.mpr ⟨mem_square.mpr ?_, he⟩
  have ht := (height_sq e).1.trans (he.le.trans (height_sq d).2)
  have hh : (height e:ℤ) ≤ 2 * (height d:ℤ) := by
    nlinarith [Int.natCast_nonneg (height d), Int.natCast_nonneg (height e)]
  exact_mod_cast hh

theorem height_mul {M : ℕ} {d a : ℤ[i]}
    (h : (d*a).norm ≤ 2 * (M:ℤ)^2) : height a * height d ≤ 2*M := by
  have b := mul_le_mul (height_sq d).1 (height_sq a).1 (sq_nonneg _) (GaussianInt.norm_nonneg _)
  rw [Zsqrtd.norm_mul] at h
  have hs : ((height a:ℤ) * (height d:ℤ))^2 ≤ (2 * (M:ℤ))^2 := by
    rw [mul_pow, mul_pow, mul_comm ((height a:ℤ)^2)]
    nlinarith [sq_nonneg (M:ℤ)]
  rw [sq_le_sq, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hs
  exact_mod_cast hs

end MatrixCompletion.Nonadaptive.Gauss
