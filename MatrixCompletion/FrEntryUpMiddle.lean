import MatrixCompletion.FrEntryUpTransfer
import MatrixCompletion.FrRates

/-! # Independent draws through the transition

For small logarithmic loss we use a Borel nuclear-norm rule directly.
Higher losses in this interval need only the two-batch list estimate.
-/

namespace MatrixCompletion.Nonadaptive.FrUpper
noncomputable section
open Finset Classical Real

def B (n m r : ℕ) (α : ℝ) : ℝ := (n:ℝ)*min (α*r) (m:ℝ)
def P (n m r : ℕ) (α a : ℝ) : ℝ := B n m r α * (1+log (((r:ℝ)*n)/a))

/-- The two-batch estimate is needed only above the entropy overhead. -/
def Middle (n m r : ℕ) (α : ℝ) : Prop :=
  ∀ a : ℝ, 16*r*(1+log n) ≤ a → a ≤ (r:ℝ)*n →
    let k := ⌈32*P n m r α a⌉₊
    FrIID n m r (k+k) α (exp (-a/2))

/-- A list and a uniform guess suffice at the rare-success scale. -/
def Rare (n m r : ℕ) (α : ℝ) : Prop :=
  ∀ L : ℕ, 0 < L →
    FrIID n m r (r*(n+m-r)-r*n+L*(r*n)) α
      (exp (-9*((r:ℝ)*n)) * min (↑L*((r:ℝ)*n)/(4*B n m r α)) 1 ^ (r*n))

variable {n m r k : ℕ} {α a : ℝ}

theorem B_ge (hrm : r ≤ m) (ha : 1 ≤ α) : (r:ℝ)*n ≤ B n m r α := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (le_min (le_mul_of_one_le_left (Nat.cast_nonneg _) ha) (by exact_mod_cast hrm))
    (Nat.cast_nonneg _)

theorem R_ge (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) : 4 ≤ (r:ℝ)*n := by
  exact_mod_cast (show 4 ≤ r*n from Nat.mul_le_mul hr (hr.trans (hrm.trans hmn)))

private theorem log_compare (hr : 0 < r) (hn : 0 < n) (hmn : m ≤ n)
    (hp : 0 < a) (hu : a ≤ (r:ℝ)*n) (low : a ≤ 16*r*(1+log n)) :
    log (((n:ℝ)+m) / min ((1-exp (-a))/2) (1/20)) ≤ 128*(1+log (((r:ℝ)*n)/a)) := by
  let R := (r:ℝ)*n
  have rp : 0 < R := by unfold R; positivity
  have rn : (1:ℝ) ≤ r := by exact_mod_cast hr
  have mn : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have dn : 0 < 1-exp (-a) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have dl : 0 ≤ log (R/a) := log_nonneg ((one_le_div hp).mpr hu)
  rcases le_total ((1-exp (-a))/2) (1/20) with small | big
  · rw [min_eq_left small]
    have al : a ≤ 2*(1-exp (-a)) := by
      have e : exp a * exp (-a) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      have cmp := mul_le_mul_of_nonneg_right (add_one_le_exp a) (exp_pos (-a)).le
      nlinarith only [e,cmp,small,hp]
    have base : ((n:ℝ)+m) / ((1-exp (-a))/2) ≤ 8*(R/a) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
      have h := mul_le_mul (show (n:ℝ)+m ≤ 2*R by
        unfold R
        linarith only [mn,mul_le_mul_of_nonneg_right rn (Nat.cast_nonneg (α:=ℝ) n)])
        al hp.le (by positivity)
      linarith only [h]
    have l := log_le_log (by positivity) base
    rw [log_mul (by norm_num) (by positivity)] at l
    change _ ≤ 128*(1+log (R/a))
    linarith only [l,dl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  · rw [min_eq_right big]
    have np : 0 < (n:ℝ) := by positivity
    have sp := sqrt_pos.mpr np
    have two : 1+log n ≤ 2*sqrt n := by
      have l := log_le_sub_one_of_pos sp
      rw [log_sqrt np.le] at l
      linarith only [l]
    have base : sqrt n ≤ 32*(R/a) := by
      rw [← mul_div_assoc,le_div_iff₀ hp]
      have m1 := mul_le_mul_of_nonneg_left two (by positivity : (0:ℝ) ≤ 16*r)
      have m2 := mul_le_mul_of_nonneg_left (low.trans m1) sp.le
      refine m2.trans_eq ?_
      unfold R
      nlinarith only [congrArg (fun x : ℝ => (r:ℝ)*x) (sq_sqrt np.le)]
    have l := log_le_log sp base
    rw [log_mul (by norm_num) (by positivity),log_sqrt np.le] at l
    have g := log_le_log (by positivity : (0:ℝ)<((n:ℝ)+m)/(1/20))
      (show ((n:ℝ)+m)/(1/20) ≤ 40*n by linarith only [mn])
    rw [log_mul (by norm_num) np.ne'] at g
    change _ ≤ 128*(1+log (R/a))
    linarith only [l,g,dl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<40)]

theorem half_success : exp (-a) = exp (-a/2)*exp (-a/2) := by
  rw [← exp_add]; congr 1; ring

/-- The count is at least R and allows a multiplicative Poisson transfer
without reducing the final success below exp (−a). -/
def MidPlan (n m r : ℕ) (α a : ℝ) : Prop :=
  ∃ k : ℕ, FrIID n m r k α (exp (-a/2)) ∧ (r:ℝ)*n ≤ k ∧
    16*(k:ℝ) ≤ 2^60 * P n m r α a ∧ exp (-a/2) ≤ 1 - exp (-9*(k:ℝ))

theorem small (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hp : 0 < a) (hu : a ≤ (r:ℝ)*n) (low : a ≤ 16*r*(1+log n)) :
    MidPlan n m r α a := by
  have rh : 0 < r := by omega
  have hn : 0 < n := by omega
  let δ := min ((1-exp (-a))/2) (1/20)
  have dn : 0 < 1-exp (-a) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have dp : 0 < δ := lt_min (by positivity) (by norm_num)
  have dh : δ ≤ 1/20 := min_le_right _ _
  have D : exp (-a/2) ≤ 1-δ := by
    have h : δ ≤ (1-exp (-a))/2 := min_le_left _ _
    rw [half_success] at h
    nlinarith only [h,sq_nonneg (1-exp (-a/2))]
  let H := hiddenIIDRate n m r α δ
  have eq : H = B n m r α * log (((n:ℝ)+m)/δ) := by
    unfold H hiddenIIDRate B
    rw [mul_comm (min _ _)]
  have hb := B_ge (n:=n) hrm ha
  have rp := R_ge hr hrm hmn
  have bp : 1 ≤ B n m r α := by linarith only [hb,rp]
  have dim : (1:ℝ) ≤ n+m := by exact_mod_cast (show 1 ≤ n+m by omega)
  have lg : 1 ≤ log (((n:ℝ)+m)/δ) := by
    rw [le_log_iff_exp_le (by positivity),le_div_iff₀ dp]
    have h := mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le dp.le
    linarith only [h,dh,dim]
  have hl : B n m r α ≤ H := by rw [eq]; exact le_mul_of_one_le_right (by linarith) lg
  have ht : H ≤ 128*P n m r α a := by
    rw [eq,P,mul_left_comm (128:ℝ)]
    exact mul_le_mul_of_nonneg_left (log_compare rh hn hmn hp hu low) (by linarith)
  let k := ⌈2^44 * H⌉₊
  have kl : 2^44 * H ≤ (k:ℝ) := Nat.le_ceil _
  have kh : (k:ℝ) < 2^44 * H + 1 := Nat.ceil_lt_add_one (by linarith only [bp,hl])
  have ok := fr_iid_high rh hrm hmn ha dp (by linarith only [dh]) kl
  refine ⟨k,ok.mono D,by linarith only [hb,hl,kl,bp],by linarith only [kh,ht,hl,bp],?_⟩
  refine D.trans (sub_le_sub_left ?_ 1)
  rw [← Real.le_log_iff_exp_le dp]
  have v := Real.log_le_log (by positivity : 0 < 1/δ)
    (div_le_div_of_nonneg_right dim dp.le)
  rw [one_div,Real.log_inv] at v
  have ll : log (((n:ℝ)+m)/δ) ≤ H := by
    rw [eq]
    exact le_mul_of_one_le_left (by linarith only [lg]) bp
  linarith only [ll,v,kl,hl,bp]

theorem middle (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (h : Middle n m r α) (hp : 0 < a) (hu : a ≤ (r:ℝ)*n) :
    MidPlan n m r α a := by
  rcases le_total a (16*r*(1+log n)) with low | high
  · exact small hr hrm hmn ha hp hu low
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have large : 2 ≤ a := by
    have hh := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 16*r)
      (le_add_of_nonneg_right (log_nonneg hn))
    linarith only [high,hh,show (2:ℝ) ≤ r by exact_mod_cast hr]
  have hb := B_ge (n:=n) hrm ha
  have rp := R_ge hr hrm hmn
  have pl : B n m r α ≤ P n m r α a :=
    le_mul_of_one_le_right (by linarith only [hb,rp])
      (le_add_of_nonneg_right (log_nonneg ((one_le_div hp).mpr hu)))
  let k := ⌈32 * P n m r α a⌉₊
  have kl : 32 * P n m r α a ≤ (k:ℝ) := Nat.le_ceil _
  have kh : (k:ℝ) < 32 * P n m r α a + 1 := Nat.ceil_lt_add_one (by linarith only [hb,rp,pl])
  have ko : (r:ℝ)*n ≤ ((k+k:ℕ):ℝ) := by rw [Nat.cast_add]; linarith only [kl,pl,hb,rp]
  refine ⟨k+k,h a high hu,ko,by rw [Nat.cast_add]; linarith only [kh,pl,hb,rp],?_⟩
  have e : exp (-a/2) ≤ 1/2 := by
    rw [neg_div,exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by norm_num)]
    linarith only [large,add_one_le_exp (a/2)]
  have t : exp (-9*((k+k:ℕ):ℝ)) ≤ exp (-a/2) := exp_le_exp.mpr (by linarith only [ko,hu,large])
  linarith only [e,t]

theorem MidPlan.plans (h : MidPlan n m r α a) :
    (∃ k : ℕ, FrIID n m r k α (exp (-a)) ∧ (k:ℝ) ≤ 2^60 * P n m r α a) ∧
      FrBor .bernoulli n m r α (exp (-a)) (2^60 * P n m r α a) := by
  obtain ⟨k,h,_,size,tail⟩ := h
  have lo : exp (-a) ≤ (1-exp (-9*(k:ℝ)))*exp (-a/2) := by
    rw [half_success]
    exact mul_le_mul_of_nonneg_right tail (exp_pos _).le
  exact ⟨⟨k,h.mono (lo.trans (mul_le_of_le_one_left (exp_pos _).le
    (sub_le_self _ (exp_pos _).le))),by linarith only [size,Nat.cast_nonneg (α:=ℝ) k]⟩,
    (h.bernoulli (exp_pos _) lo).increase size⟩

end
end MatrixCompletion.Nonadaptive.FrUpper
