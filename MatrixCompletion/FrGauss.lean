import MatrixCompletion.FrGaussCount

/-! # A fourth-power bound for Gaussian integer rotation graphs

Factoring a pair of columns by its Gaussian gcd leaves a pair of
coprime directions. The two multipliers of those directions have
the same norm. We first count in shells for the original multiplier
and then sum an inverse-square bound by telescoping.
-/

namespace MatrixCompletion.Nonadaptive
open Finset Classical
local notation "ℤ[i]" => GaussianInt

namespace Gauss

private theorem decompose {z u w v : ℤ[i]} (hz : z ≠ 0) (he : w*u = v*z) (hn : w.norm = z.norm) :
    ∃ d e a b : ℤ[i], z = d*a ∧ u = d*b ∧ w = e*a ∧ v = e*b ∧ e.norm = d.norm := by
  let d := EuclideanDomain.gcd z u
  let r := EuclideanDomain.gcdA z u
  let s := EuclideanDomain.gcdB z u
  let e := w*r + v*s
  have hd : d = z*r + u*s := EuclideanDomain.gcd_eq_gcd_ab z u
  obtain ⟨a,ha⟩ := (show d ∣ z from EuclideanDomain.gcd_dvd_left _ _)
  obtain ⟨b,hb⟩ := (show d ∣ u from EuclideanDomain.gcd_dvd_right _ _)
  have hd0 : d ≠ 0 := left_ne_zero_of_mul (ha ▸ hz)
  have ha0 : a ≠ 0 := right_ne_zero_of_mul (ha ▸ hz)
  have hw : w = e*a := by
    apply mul_left_cancel₀ hd0
    calc
      d*w = e*z := by rw [hd]; unfold e; linear_combination s * he
      _ = d*(e*a) := by rw [ha]; ring
  have hv : v = e*b := by
    apply mul_left_cancel₀ hd0
    calc
      d*v = e*u := by rw [hd]; unfold e; linear_combination -r * he
      _ = d*(e*b) := by rw [hb]; ring
  refine ⟨d,e,a,b,ha,hb,hw,hv,?_⟩
  rw [ha,hw,Zsqrtd.norm_mul,Zsqrtd.norm_mul] at hn
  exact mul_right_cancel₀ (GaussianInt.norm_pos.mpr ha0).ne' hn

private def family (M h : ℕ) (d : ℤ[i]) : Finset (ℤ[i] × ℤ[i] × ℤ[i] × ℤ[i]) :=
  let q := 2*M/h
  (circle h d ×ˢ square q ×ˢ square q).image fun p =>
    (d*p.2.1, d*p.2.2, p.1*p.2.1, p.1*p.2.2)

private def block (M h : ℕ) : Finset (ℤ[i] × ℤ[i] × ℤ[i] × ℤ[i]) :=
  (shell h).biUnion (family M h)

private theorem cover {M : ℕ} {z u w v : ℤ[i]} (hz : z ≠ 0) (he : w*u = v*z)
    (hn : w.norm = z.norm) (hz' : z.norm ≤ 2 * (M:ℤ)^2) (hu : u.norm ≤ 2 * (M:ℤ)^2) :
    (z,u,w,v) ∈ (range (2*M)).biUnion (fun i => block M (i+1)) := by
  obtain ⟨d,e,a,b,ha,hb,hw,hv,hde⟩ := decompose hz he hn
  have hd0 : d ≠ 0 := left_ne_zero_of_mul (ha ▸ hz)
  have ha0 : a ≠ 0 := right_ne_zero_of_mul (ha ▸ hz)
  have hd := height_pos hd0
  have ha' := height_pos ha0
  rw [ha] at hz'
  rw [hb] at hu
  have hle := height_mul hz'
  have hdu : height d ≤ 2*M := (Nat.le_mul_of_pos_left _ ha').trans hle
  refine mem_biUnion.mpr ⟨height d - 1, mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel hd, block]
  refine mem_biUnion.mpr ⟨d,(mem_shell hd).mpr rfl,?_⟩
  refine mem_image.mpr ⟨(e,a,b),mem_product.mpr ⟨mem_circle hde, mem_product.mpr ⟨?_,?_⟩⟩,?_⟩
  · exact mem_square.mpr ((Nat.le_div_iff_mul_le hd).mpr hle)
  · exact mem_square.mpr ((Nat.le_div_iff_mul_le hd).mpr (height_mul hu))
  · exact Prod.ext ha.symm (Prod.ext hb.symm (Prod.ext hw.symm hv.symm))

private theorem block_card {M h : ℕ} (hp : 0 < h) (hm : h ≤ 2*M) :
    (block M h).card ≤ 120*h^2*(3*(2*M/h))^4 := by
  let q := 2*M/h
  have qpos : 1 ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hm)
  have hf (d : ℤ[i]) (_ : d ∈ shell h) : (family M h d).card ≤ 10*h*(3*q)^4 := by
    apply card_image_le.trans
    rw [card_product, card_product, square_card]
    apply Nat.mul_le_mul (circle_card hp d)
    change (2*q+1)^2 * (2*q+1)^2 ≤ (3*q)^4
    rw [← pow_add]
    exact Nat.pow_le_pow_left (by omega) _
  refine (card_biUnion_le_card_mul _ _ _ hf).trans ?_
  refine (Nat.mul_le_mul_right _ (shell_card hp)).trans ?_
  unfold q
  exact le_of_eq (by ring)

private theorem block_le {M i : ℕ} (hi : i < 2*M) :
    ((block M (i+1)).card : ℝ) ≤
      311040 * (M:ℝ)^4 * (1/((i:ℝ)+1) - 1/(((i+1:ℕ):ℝ)+1)) := by
  let h := i+1
  let q := 2*M/h
  have hb : ((block M (i+1)).card : ℝ) ≤ 120*(h:ℝ)^2 * (3*(q:ℝ))^4 := by
    exact_mod_cast block_card (h:=h) (Nat.succ_pos i) (Nat.succ_le_of_lt hi)
  have hq : (q:ℝ) * h ≤ 2 * M := by exact_mod_cast Nat.div_mul_le_self (2*M) h
  have hh : 1 ≤ (h:ℝ) := by exact_mod_cast Nat.succ_pos i
  have hp : 0 < (h:ℝ) := by linarith
  refine hb.trans ?_
  calc
    _ = 9720 * ((q:ℝ) * h)^4 / (h:ℝ)^2 := by field_simp; ring
    _ ≤ 9720 * (2 * (M:ℝ))^4 / (h:ℝ)^2 := by gcongr
    _ = 155520 * (M:ℝ)^4 * (1/(h:ℝ)^2) := by ring
    _ ≤ 155520 * (M:ℝ)^4 * (2 * (1/(h:ℝ) - 1/((h:ℝ)+1))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      field_simp
      nlinarith
    _ = _ := by unfold h; push_cast; ring

end Gauss

open Gauss in
/-- Gaussian integer pairs related by the same rotation, with the original
two columns bounded in squared norm by twice the squared box radius. -/
theorem fr_gauss_bound (M : ℕ) (_hM : 0 < M) (S : Finset (ℤ[i] × ℤ[i] × ℤ[i] × ℤ[i]))
    (h : ∀ x ∈ S, x.1 ≠ 0 ∧ x.2.2.1 * x.2.1 = x.2.2.2 * x.1 ∧
      x.2.2.1.norm = x.1.norm ∧ x.1.norm ≤ 2*(M:ℤ)^2 ∧ x.2.1.norm ≤ 2*(M:ℤ)^2) :
    S.card ≤ 311040 * M^4 := by
  have sub : S ⊆ (range (2*M)).biUnion (fun i => block M (i+1)) := by
    intro x hx
    obtain ⟨hz,he,hn,hz',hu⟩ := h x hx
    exact cover hz he hn hz' hu
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  suffices (∑ i ∈ range (2*M), ((block M (i+1)).card : ℝ)) ≤ 311040 * (M:ℝ)^4 by
    exact_mod_cast this
  apply (sum_le_sum fun i hi => block_le (mem_range.mp hi)).trans
  rw [← mul_sum, sum_range_sub' (fun i : ℕ => 1/((i:ℝ)+1))]
  apply mul_le_of_le_one_right (by positivity)
  rw [Nat.cast_zero, zero_add, div_one]
  exact sub_le_self _ (by positivity)

end MatrixCompletion.Nonadaptive
