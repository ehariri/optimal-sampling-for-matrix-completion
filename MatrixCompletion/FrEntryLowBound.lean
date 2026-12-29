import MatrixCompletion.FrEntryLowMiss
import MatrixCompletion.FrEntryLowRare
import MatrixCompletion.FrEntryLowScalar
import MatrixCompletion.HigherEntryTransfer

/-! # Lower bounds shared by the two distinct-entry models -/
namespace MatrixCompletion.Nonadaptive.FrEntry
noncomputable section
open Finset Classical Leverage
variable {n m r k : ℕ} {α β δ b : ℝ} {v : Weight n m}

private theorem width_bounds (ht : 2 ≤ β) (hm : β ≤ m) :
    (⌈(m:ℝ)/β⌉₊:ℝ) ≤ 2*m/β ∧ 2*⌈(m:ℝ)/β⌉₊ ≤ m+2 := by
  have hp : 0 < β := by linarith only [ht]
  have one := (one_le_div hp).mpr hm
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)/β by positivity)
  have small := div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by norm_num : (0:ℝ)<2) ht
  constructor
  · rw [mul_div_assoc]
    linarith only [one,ceil]
  exact_mod_cast (show 2*(⌈(m:ℝ)/β⌉₊:ℝ) ≤ (m:ℝ)+2 by linarith only [small,ceil])

private theorem beta_rank (hr : 2 ≤ r) (hrm : r ≤ m) (ha : 1 < α) :
    2 ≤ min (α*r) (m:ℝ) := by
  have two : (2:ℝ) ≤ r := by exact_mod_cast hr
  exact le_min (two.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ha.le))
    (by exact_mod_cast hr.trans hrm)

/-- A single exponential tilt yields the term B q^(1/R), uniformly
for arbitrary positive success. -/
theorem value_low (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α)
    (hd : 0 < δ) (hu : δ < 1) (hv : IsLaw v) (dom : FrMoment v b)
    (ok : HiddenSolves r α δ v) :
    n * min (α*r) (m:ℝ) * Real.exp (Real.log (1-δ)/((r:ℝ)*n)) ≤ 12*b := by
  have rp : 0 < r := by omega
  have mp := rp.trans_le hrm
  have np := mp.trans_le hmn
  have qp := sub_pos.mpr hu
  have qu := sub_le_self (1:ℝ) hd.le
  let β := min (α*r) (m:ℝ)
  by_cases wide : 2*(r:ℝ) < β
  · obtain ⟨F,hF⟩ := fr_cover_full hr hrm hmn ha wide ok
    exact dom.full hv qp qu np mp rp (lt_trans (by positivity) wide)
      (width_bounds (beta_rank hr hrm ha) (min_le_right _ _)).1 F hF
  have h := dom.floor hv qp qu (Nat.mul_pos np rp) (fr_cover_floor hr hrm hmn ha ok)
  rw [Nat.cast_mul,mul_comm (n:ℝ) (r:ℝ)] at h
  have le : n*β ≤ 2*(r*(n:ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt wide) (Nat.cast_nonneg (α:=ℝ) n)]
  exact (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le).trans (by linarith only [h])

theorem count_low (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α)
    (hu : δ < 1) (hs : Successive v k) (ok : HiddenSolves r α δ v) :
    (r:ℝ)*n ≤ k := by
  have h : n*r ≤ k := by
    by_contra! short
    have zero : chance v (fun Ω => n*r ≤ Ω.card) = 0 := by
      refine sum_eq_zero fun Ω _ => ?_
      split
      · next high =>
        by_contra nz
        exact short.not_ge (high.trans_eq (hs.fixed Ω nz))
      · rfl
    exact (sub_pos.mpr hu).not_ge ((fr_cover_floor hr hrm hmn ha ok).trans_eq zero)
  rw [mul_comm]
  exact_mod_cast h


def Compared (v : Weight n m) (r : ℕ) (b : ℝ) : Prop :=
  ∃ u : Weight n m, IsLaw u ∧ Independent u ∧ cost u ≤ 128*b ∧
    ∀ E : Sample n m → Prop, Monotone E →
      chance v E ≤ chance u E + Real.exp (-48*((r:ℝ)*n))

theorem independent_compared (hv : IsLaw v) (hi : Independent v) (hb : cost v ≤ b) :
    Compared v r b := by
  have nn := (sum_nonneg fun Ω _ => mul_nonneg (hv.1 Ω) (Nat.cast_nonneg Ω.card)).trans hb
  exact ⟨v,hv,hi,by linarith only [hb,nn],fun _ _ => le_add_of_nonneg_right (Real.exp_pos _).le⟩

theorem successive_compared (hs : Successive v k) (low : (r:ℝ)*n ≤ k) (kb : (k:ℝ) ≤ b) :
    Compared v r b := by
  obtain ⟨u,hv,hi,c,cmp⟩ := higher_successive_comparison hs
  refine ⟨u,hv,hi,by linarith only [c,kb],fun E inc => (cmp E inc).trans ?_⟩
  exact add_le_add le_rfl (Real.exp_le_exp.mpr (by linarith only [low]))

private theorem compared_hits (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α)
    (cmp : Compared v r b) (cap : 512*b ≤ (n:ℝ)*m) (ok : HiddenSolves r α δ v) :
    1-δ ≤ Real.exp (-((r:ℝ)*n/4) *
      Real.exp (-(1024*b/((n:ℝ)*min (α*r) (m:ℝ))))) + Real.exp (-48*((r:ℝ)*n)) := by
  obtain ⟨u,hu,hi,hb,dom⟩ := cmp
  obtain ⟨F,hF⟩ := fr_cover_half hr hrm hmn ha ok
  let η := Real.exp (-48*((r:ℝ)*n))
  have hq (σ) : 1-δ-η ≤ chance u (F.hits σ) :=
    sub_le_iff_le_add.mpr ((hF σ).trans (dom _ (F.hits_mono _)))
  have hβ := beta_rank hr hrm ha
  have bp : 0 < min (α*r) (m:ℝ) := by linarith only [hβ]
  obtain ⟨width,room⟩ := width_bounds hβ (min_le_right _ _)
  have estimate := miss_bound (by omega : 0 < n) (by omega : 0 < m)
    (by omega : 0 < (r+1)/2) hu hi hb (by linarith only [cap]) bp width room F hq
  rw [show 8*(128*b) = 1024*b by ring,Nat.cast_mul] at estimate
  refine sub_le_iff_le_add.mp (estimate.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)))
  have half : (r:ℝ) ≤ 2*(((r+1)/2:ℕ):ℝ) := by exact_mod_cast
    (show r ≤ 2*((r+1)/2) by omega)
  linarith only [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α:=ℝ) n)]


theorem regular (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α)
    (hd : 0 < δ) (hu : δ < 1) (hv : IsLaw v) (dom : FrMoment v b)
    (cmp : Compared v r b) (ok : HiddenSolves r α δ v)
    (regime : -Real.log (1-δ) ≤ (r:ℝ)*n) :
    frSucc n m r α δ ≤ b * 2^30 := by
  have np : 0 < n := by omega
  have hn : (1:ℝ) ≤ n := by exact_mod_cast np
  have rp : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have R : 1 ≤ (r:ℝ)*n := one_le_mul_of_one_le_of_one_le rp hn
  have hβ := beta_rank hr hrm ha
  have B : (n:ℝ) ≤ n*min (α*r) (m:ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hβ])
  have Nm : (m:ℝ) ≤ r*(n:ℝ) :=
    (Nat.cast_le.mpr hmn).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) rp)
  have N := mul_le_mul B Nm (Nat.cast_nonneg m) (le_trans (Nat.cast_nonneg _) B)
  have seed := value_low hr hrm hmn ha hd hu hv dom ok
  have bp : 0 ≤ b := by
    have bp := mul_nonneg (le_trans (Nat.cast_nonneg _) B)
      (Real.exp_pos (Real.log (1-δ)/((r:ℝ)*n))).le
    linarith only [bp,seed]
  rw [frSucc,frIID,if_pos regime]
  exact log_low R (lt_of_lt_of_le (by positivity) B) N bp hd hu regime seed
    (fun cap => compared_hits hr hrm hmn ha cmp cap ok)

theorem rare (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α)
    (hd : 0 < δ) (hu : δ < 1) (hv : IsLaw v) (dom : FrMoment v b)
    (ok : HiddenSolves r α δ v) :
    n * min (α*r) (m:ℝ) * (1-δ)^((1:ℝ)/((r:ℝ)*n)) ≤ b * 2^30 := by
  have h := value_low hr hrm hmn ha hd hu hv dom ok
  obtain ⟨a,nn,cap,_⟩ := dom
  have bp := (sum_nonneg (s:=univ) fun i _ => nn i).trans cap
  rw [Real.rpow_def_of_pos (sub_pos.mpr hu),← mul_div_assoc,mul_one]
  linarith only [h,bp]

end
end MatrixCompletion.Nonadaptive.FrEntry

