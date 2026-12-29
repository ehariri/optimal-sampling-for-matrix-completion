import MatrixCompletion.FrDrawLowFixed
import MatrixCompletion.FrDrawLowProduct
import MatrixCompletion.FrCover
import MatrixCompletion.FrRates
import MatrixCompletion.NAEnvelopeIID

/-! # Lower bounds for draws and fixed-size experiments with strict slack -/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax

variable {n m h r k : ℕ} {α δ b q ρ : ℝ}

theorem fr_fixed_log {W : Weight n m} (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (hu : δ < 1) (hw : IsLaw W) (fk : Fixed W k)
    (ok : HiddenSolves r α δ W) (small : 4*(k:ℝ) ≤ (n:ℝ)*m) :
    (r:ℝ)/8*Real.exp (-(8*k/((n:ℝ)*min (α*r) (m:ℝ)))) ≤ -Real.log (1-δ) := by
  obtain ⟨F,hits⟩ := fr_cover_half hr hrm hmn ha ok
  have low : (r:ℝ) ≤ min (α*r) (m:ℝ) :=
    le_min (le_mul_of_one_le_left (by positivity) ha.le) (by exact_mod_cast hrm)
  exact FrDraw.fixed_log (by omega) (by omega) hr low (min_le_right _ _) F hw fk
    (sub_pos.mpr hu) hits small

namespace FrDraw

private theorem as_mask (p : Law n m) (A : RectDecoder (Fin k → Entry n m) n m)
    (ok : ∀ X : Mat n m, ∀ S : CompactSVD X r, Incoherent S α → iidRecordRisk p A X ≤ δ) :
    ∃ W : Weight n m, HiddenSolves r α δ W ∧
      ∀ E : Sample n m → Prop, chance W E = ∑ x : Fin k → Entry n m,
        if E (univ.image x) then ∏ t, p.prob (x t) else 0 := by
  let f (x : Fin k → Entry n m) := univ.image x
  let mass (x : Fin k → Entry n m) := ∏ t, p.prob (x t)
  let W (Ω : Sample n m) := ∑ x, if f x = Ω then mass x else 0
  have law (E : Sample n m → Prop) :
      chance W E = ∑ x, if E (f x) then mass x else 0 := by
    have avg (g : Sample n m → ℝ) : (∑ Ω, W Ω * g Ω) = ∑ x, mass x * g (f x) := by
      simp only [W,sum_mul,ite_mul,zero_mul]
      rw [sum_comm]
      simp
    simpa only [chance,mul_ite,mul_one,mul_zero] using avg (fun Ω => if E Ω then 1 else 0)
  exact ⟨W,⟨_,inferInstance,f,mass,fun _ => prod_nonneg fun _ _ => p.nonneg _,
    iid_total k p.prob p.mass,law,A,ok⟩,law⟩

private theorem mass_bound (hr : 2 ≤ r) (hrρ : (r:ℝ) ≤ ρ) (hρm : ρ ≤ m)
    (hn : 0 < n) (hm : 0 < m) (hh : 0 < h)
    (p : Law n m) (F : FrCover m h ⌈(m:ℝ)/ρ⌉₊) :
    ∃ T : Fin (n*h) → Sample n m, (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      (∑ i, ∑ e ∈ T i, p.prob e)/(↑(n*h):ℝ) ≤ 2/((n:ℝ)*ρ) ∧
      ∃ σ, ∀ Ω, F.hits σ Ω → ∀ i, ¬ Disjoint Ω (T i) := by
  obtain ⟨σ,hs⟩ := F.shift_mass hm p.prob p.nonneg
  let e : Fin (n*h) ≃ Fin n × Fin h := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i => F.cell σ (e i),fun i j ne => F.cell_disjoint σ _ _ (e.injective.ne ne),
    ?_,σ,fun Ω hit i => hit _⟩
  rw [e.sum_comp (fun u => ∑ x ∈ F.cell σ u, p.prob x),div_le_iff₀ (by positivity)]
  rw [p.mass,mul_one] at hs
  have hp : 0 < ρ := lt_of_lt_of_le (by positivity : 0 < (r:ℝ)) hrρ
  refine hs.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (width hr hrρ hρm) (Nat.cast_nonneg _))
    (Nat.cast_nonneg m)).trans_eq ?_)
  rw [Nat.cast_mul]
  field_simp

open private miss_exp from MatrixCompletion.HigherEntrySigns in
theorem simultaneous {W : Weight n m} (hr : 2 ≤ r) (hrρ : (r:ℝ) ≤ ρ) (hρm : ρ ≤ m)
    (hn : 2 ≤ n) (hm : 0 < m) (hh : 0 < h)
    (p : Law n m) (F : FrCover m h ⌈(m:ℝ)/ρ⌉₊) (hq : 0 < q)
    (law : ∀ E : Sample n m → Prop, chance W E = ∑ x : Fin k → Entry n m,
        if E (univ.image x) then ∏ t, p.prob (x t) else 0)
    (hit : ∀ σ, q ≤ chance W (F.hits σ)) :
    q^((↑(n*h):ℝ)⁻¹) ≤ 2*k/((n:ℝ)*ρ) ∧
    q^((↑(n*h):ℝ)⁻¹) ≤ 1-Real.exp (-(4*k/((n:ℝ)*ρ))) := by
  have np : 0 < n := by omega
  obtain ⟨T,ds,small,σ,inc⟩ := mass_bound hr hrρ hρm np hm hh p F
  let u i := ∑ e ∈ T i, p.prob e
  have ok : q ≤ ∏ i, (1-(1-u i)^k) := by
    refine (hit σ).trans ?_
    rw [law]
    refine le_trans ?_ (iid_product p T ds k)
    refine sum_le_sum fun x _ => ?_
    by_cases h : F.hits σ (univ.image x)
    · rw [if_pos h,if_pos (inc _ h)]
    · rw [if_neg h]
      exact ite_nonneg (prod_nonneg fun _ _ => p.nonneg _) le_rfl
  have upper (i) : u i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => p.nonneg e).trans p.mass.le
  have bound := mean_hit (by positivity) hq.le u
    (fun _ => sum_nonneg fun _ _ => p.nonneg _) upper ok
  have low : (2:ℝ) ≤ ρ := (show (2:ℝ) ≤ r by exact_mod_cast hr).trans hrρ
  have big : (4:ℝ) ≤ n*ρ := by
    linarith only [mul_le_mul (show (2:ℝ) ≤ n by exact_mod_cast hn) low (by norm_num) (by positivity)]
  let x := 2/((n:ℝ)*ρ)
  have xh : x ≤ 1/2 := (div_le_iff₀ (by linarith only [big])).mpr (by linarith only [big])
  have ub := bound.trans (sub_le_sub_left (pow_le_pow_left₀
    (show 0 ≤ 1-x by linarith only [xh]) (sub_le_sub_left small _) k) 1)
  constructor
  · have le := one_add_mul_le_pow (show -2 ≤ -x by linarith only [xh]) k
    rw [← sub_eq_add_neg] at le
    have eq : (k:ℝ)*x = 2*k/((n:ℝ)*ρ) := by unfold x; ring
    linarith only [le,eq,ub]
  · have hp : 0 < ρ := by linarith only [low]
    exact ub.trans (sub_le_sub_left
      (miss_exp (by unfold x; positivity : 0 ≤ x) xh (by unfold x; exact le_of_eq (by ring))) _)

private theorem base_rate {L R H B : ℝ} (hp : 0 < q) (hL : L = -Real.log q)
    (lp : 0 < L) (cap : L ≤ R) (many : R ≤ 2*H) (pos : 0 < H)
    (bp : 0 < B) (nn : 0 ≤ b)
    (cost : q^H⁻¹ ≤ 2*b/B) (tail : q^H⁻¹ ≤ 1-Real.exp (-(4*b/B))) :
    B * (1+Real.log (R/L)) ≤ 128*b := by
  let x := 4*b/B
  have eq : q^H⁻¹ = Real.exp (-(L/H)) := by
    rw [Real.rpow_def_of_pos hp,hL,div_eq_mul_inv,neg_mul,neg_neg]
  rw [eq] at cost tail
  have e2 : Real.exp 2 ≤ 9 := by
    have e1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    linarith only [mul_le_mul e1 e1 (Real.exp_pos _).le (by norm_num)]
  have low : (1:ℝ)/9 ≤ Real.exp (-(L/H)) := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (Real.exp_pos _)
      ((Real.exp_le_exp.mpr ((div_le_iff₀ pos).mpr (by linarith only [cap,many]))).trans e2)
  have bnd : B ≤ 18*b := by linarith only [(le_div_iff₀ bp).mp (low.trans cost)]
  have ratio : Real.exp (-x) ≤ L/H := by
    unfold x
    linarith only [tail,Real.add_one_le_exp (-(L/H))]
  rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) pos] at ratio
  have ub : R/L ≤ 2 * Real.exp x := (div_le_iff₀ lp).mpr (by linarith only [ratio,many])
  have logle := Real.log_le_log (div_pos (lp.trans_le cap) lp) ub
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at logle
  have neat : Real.log (R/L) ≤ 1+x := by
    linarith only [logle,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have bx : B*x = 4*b := mul_div_cancel₀ _ bp.ne'
  linarith only [bnd,bx,mul_le_mul_of_nonneg_left neat bp.le,nn]

end FrDraw

/-- A common sampling law and decoder over the incoherent class require
the large-success logarithm or the small-success power, as applicable. -/
theorem fr_iid_lower (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (hd : 0 < δ) (hu : δ < 1)
    (ok : HiddenIIDFeasible n m r α δ b) : frIID n m r α δ ≤ 128*b := by
  obtain ⟨k,rfl,p,A,hA⟩ := ok
  obtain ⟨W,sol,law⟩ := FrDraw.as_mask p A hA
  have hp := sub_pos.mpr hu
  have rp : 0 < r := by omega
  have np : 0 < n := by omega
  have hrρ : (r:ℝ) ≤ min (α*r) (m:ℝ) :=
    le_min (le_mul_of_one_le_left (by positivity) ha.le) (by exact_mod_cast hrm)
  have ρp : 0 < min (α*r) (m:ℝ) :=
    (show (0:ℝ) < r by positivity).trans_le hrρ
  unfold frIID
  split
  · next cap =>
      obtain ⟨F,hits⟩ := fr_cover_half hr hrm hmn ha sol
      obtain ⟨cost,tail⟩ := FrDraw.simultaneous hr hrρ (min_le_right _ _) (by omega)
        (by omega) (by omega) p F hp law hits
      have many : (r:ℝ)*n ≤ 2*↑(n*((r+1)/2)) := by
        have more := Nat.mul_le_mul_left n (show r ≤ 2*((r+1)/2) by omega)
        rw [mul_left_comm n 2, Nat.mul_comm n r] at more
        exact_mod_cast more
      exact FrDraw.base_rate hp rfl (neg_pos.mpr
        (Real.log_neg hp (sub_lt_self _ hd))) cap many
        (by have hhalf : 0 < (r+1)/2 := by omega
            positivity) (by positivity) (Nat.cast_nonneg k) cost tail
  have fl : (r:ℝ)*n ≤ k := by
    have ceil := fr_cover_floor hr hrm hmn ha sol
    rw [law] at ceil
    have size : n*r ≤ k := by
      by_contra! lt
      have out (x : Fin k → Entry n m) : ¬ n*r ≤ (univ.image x).card :=
        not_le.mpr (lt_of_le_of_lt (card_image_le.trans (by simp : (univ : Finset (Fin k)).card ≤ k)) lt)
      simp only [out,if_false,sum_const_zero] at ceil
      exact hp.not_ge ceil
    rw [mul_comm (r:ℝ)]
    exact_mod_cast size
  refine max_le (by linarith only [fl,Nat.cast_nonneg (α:=ℝ) k]) ?_
  by_cases wide : 2*(r:ℝ) < min (α*r) (m:ℝ)
  · obtain ⟨F,hits⟩ := fr_cover_full hr hrm hmn ha wide sol
    have cost := (FrDraw.simultaneous hr hrρ (min_le_right _ _) (by omega)
      (by omega) rp p F hp law hits).1
    rw [Nat.cast_mul,mul_comm (n:ℝ) (r:ℝ)] at cost
    rw [one_div]
    linarith only [(le_div_iff₀' (by positivity)).mp cost,Nat.cast_nonneg (α:=ℝ) k]
  · have ub : (1-δ)^((1:ℝ)/(r*n)) ≤ 1 :=
      Real.rpow_le_one hp.le (sub_le_self _ hd.le) (by positivity)
    refine (mul_le_of_le_one_right (by positivity) ub).trans ?_
    linarith only [fl,Nat.cast_nonneg (α:=ℝ) k,
      mul_le_mul_of_nonneg_left (le_of_not_gt wide) (Nat.cast_nonneg n)]

/-- The lower bound passes to the real minimax infima for both forms
of leverage information. -/
theorem fr_iid_budget_lower (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (hd : 0 < δ) (hu : δ < 1) :
    frIID n m r α δ / 128 ≤ hiddenIIDBudget n m r α δ ∧
    frIID n m r α δ / 128 ≤ envelopeIIDBudget n m r α δ := by
  have rp : 0 < r := by omega
  have hm := rp.trans_le hrm
  have hn := hm.trans_le hmn
  let e := min δ (1/10)
  let k := ⌈2^44*hiddenIIDRate n m r α e⌉₊
  have good : EnvelopeIIDFeasible n m r α δ k := by
    obtain ⟨j,hj,plan⟩ := envelope_iid_feasible_upper (k:=k) rp hrm hmn ha.le
      (lt_min hd (by norm_num)) (min_le_right _ _) (Nat.le_ceil _)
    refine ⟨j,hj,fun u v a b => ?_⟩
    obtain ⟨p,A,ok⟩ := plan u v a b
    exact ⟨p,A,fun X S iu iv => (ok X S iu iv).trans (min_le_left _ _)⟩
  have low (b : ℝ) (ok : HiddenIIDFeasible n m r α δ b) :
      frIID n m r α δ / 128 ≤ b :=
    (div_le_iff₀' (by norm_num : (0:ℝ) < 128)).mpr (fr_iid_lower hr hrm hmn ha hd hu ok)
  exact ⟨le_csInf ⟨_,good.hidden hn hm⟩ low,
    le_csInf ⟨_,good⟩ (fun b hb => low b (EnvelopeIIDFeasible.hidden hb hn hm))⟩

end
end MatrixCompletion.Nonadaptive
