import MatrixCompletion.FrEntry

/-! # Logarithmic accuracy of the inclusion rate at rare success

The same interval contains the four independent-inclusion budgets obtained
by either permitting arbitrary decisions or requiring Borel rules, and
by giving either a scalar bound or upper bounds on each score.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Real Finset Classical FrUpper Minimax
attribute [local instance] rectMatSpace rectMatSingleton

variable {n m r : ℕ} {α δ b q : ℝ}

def frBorBudget (n m r : ℕ) (α δ : ℝ) :=
  sInf {b | FrBor .bernoulli n m r α (1-δ) b}

def FrBlindBor (n m r : ℕ) (α δ b : ℝ) : Prop :=
  ∃ w : Weight n m, IsLaw w ∧ Independent w ∧ cost w ≤ b ∧
    FrBorSolves r (1-δ) (fun _ => α*r/n) (fun _ => α*r/m) w

def frBlindBorBudget (n m r : ℕ) (α δ : ℝ) :=
  sInf {b | FrBlindBor n m r α δ b}

def FrBernBudget (n m r : ℕ) (α δ b : ℝ) : Prop :=
  b = blindBudget .bernoulli n m r α δ ∨ b = envelopeBudget .bernoulli n m r α δ ∨
  b = frBlindBorBudget n m r α δ ∨ b = frBorBudget n m r α δ

private theorem blind_bor_forget (h : FrBlindBor n m r α δ b) :
    BlindFeasible .bernoulli n m r α δ b := by
  obtain ⟨w,law,adm,cost,β,fin,f,p,nn,mass,hw,A,ok⟩ := h
  refine ⟨0,w,law,adm,cost,β,fin,f,p,nn,mass,hw,fun x Y => ⟨(A x).kernel Y,inferInstance⟩,?_⟩
  intro X S inc
  unfold rectRecordRisk
  simp only [mul_sub,mul_one,sum_sub_distrib,mass]
  convert sub_le_sub_left (ok X S inc.1 inc.2) 1 using 1
  rw [sub_sub_cancel]

open private bounds_realized from MatrixCompletion.FrCoverBorel in
private theorem specialize (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α)
    (ok : FrBor .bernoulli n m r α (1-δ) b) : FrBlindBor n m r α δ b := by
  obtain ⟨su,sv,ad⟩ := bounds_realized hr hrm hmn ha
  obtain ⟨_,plan⟩ := ok
  exact plan _ _ su sv ad

theorem fr_bern_bounds (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (hd : 0 < δ) (hu : δ < 1) (cost : FrBernBudget n m r α δ b) :
    frBern n m r α δ / 2^30 ≤ b ∧ b ≤ 2^110 * frBernUp n m r α δ := by
  obtain ⟨_,_,⟨lo,cmp,up⟩,plans⟩ := fr_entry_all hr hrm hmn ha hd hu
  have plan := plans.2.2
  have low : ∀ b, FrBlindBor n m r α δ b → frBern n m r α δ / 2^30 ≤ b :=
    fun _ h => fr_bern_low hr hrm hmn ha hd hu (blind_bor_forget h)
  have low' : ∀ b, FrBor .bernoulli n m r α (1-δ) b → frBern n m r α δ / 2^30 ≤ b :=
    fun _ h => low _ (specialize hr hrm hmn ha h)
  rcases cost with rfl|rfl|rfl|rfl
  · exact ⟨lo,cmp.trans up⟩
  · exact ⟨lo.trans cmp,up⟩
  · have h := specialize hr hrm hmn ha plan
    exact ⟨le_csInf ⟨_,h⟩ low,csInf_le ⟨_,low⟩ h⟩
  · exact ⟨le_csInf ⟨_,plan⟩ low',csInf_le ⟨_,low'⟩ plan⟩

namespace FrUpper

private theorem rate_range (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α)
    (hu : δ < 1) (rare : (r:ℝ)*n ≤ -log (1-δ)) :
    V n m r α (1-δ) ≤ frBern n m r α δ ∧
      frBernUp n m r α δ ≤ 4*W n m r α (1-δ) := by
  let R := (r:ℝ)*n
  have rp : 4 ≤ R := R_ge hr hrm hmn
  have pr : 0 < R := by linarith
  have hb : R ≤ B n m r α := B_ge hrm ha
  have pb : 0 < B n m r α := pr.trans_le hb
  have vp : 0 < V n m r α (1-δ) := mul_pos pb (rpow_pos_of_pos (sub_pos.mpr hu) _)
  have vw : V n m r α (1-δ) ≤ W n m r α (1-δ) := le_max_left _ _
  by_cases le : -log (1-δ) ≤ (r:ℝ)*n
  · have eq : -log (1-δ) = R := le.antisymm rare
    have cmp : frSucc n m r α δ = B n m r α := by
      rw [frSucc,frIID,if_pos le,eq,show (r:ℝ)*n = R from rfl,div_self pr.ne',
        log_one,add_zero,mul_one,min_eq_right]
      · rfl
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
    have power : (1-δ)^((1:ℝ)/((r:ℝ)*n)) = (exp 1)⁻¹ := by
      rw [rpow_def_of_pos (sub_pos.mpr hu),← exp_neg,← mul_div_assoc,mul_one,
        ← neg_div_neg_eq,eq,show (r:ℝ)*n = R from rfl,div_neg,div_self pr.ne']
    rw [frBern,frBernUp,if_pos le,if_pos le,cmp]
    have ev : B n m r α = exp 1 * V n m r α (1-δ) := by
      rw [V,power,mul_left_comm,mul_inv_cancel₀ (exp_pos _).ne',mul_one]
    constructor
    · exact ev.ge.trans' (le_mul_of_one_le_left vp.le (one_le_exp_iff.mpr (by norm_num)))
    · linarith only [ev,vw,mul_le_mul_of_nonneg_right exp_one_lt_d9.le vp.le,vp]
  rw [frBern,frBernUp,if_neg le,if_neg le]
  exact ⟨le_rfl,le_mul_of_one_le_left (vp.le.trans vw) (by norm_num)⟩

private theorem scale (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hu : δ < 1) (rare : (r:ℝ)*n ≤ -log (1-δ)) :
    let x := -log (1-δ)/((r:ℝ)*n)
    V n m r α (1-δ) = B n m r α * exp (-x) ∧
      W n m r α (1-δ) ≤ B n m r α * exp (-(x/2)) := by
  intro x
  let R := (r:ℝ)*n
  let d := (↑(r*(n+m-r):ℕ):ℝ)
  let a := B n m r α
  have rp : 4 ≤ R := R_ge hr hrm hmn
  have pr : 0 < R := by linarith
  have hb : R ≤ a := B_ge hrm ha
  have pb : 0 < a := pr.trans_le hb
  have hx : 1 ≤ x := (one_le_div pr).mpr rare
  obtain ⟨lo,hi⟩ := dim_range r n m hrm hmn
  have dl : R ≤ d := by unfold R d; exact_mod_cast lo
  have dh : d ≤ 2*R := by unfold R d; exact_mod_cast hi
  have dp := pr.trans_le dl
  have eq : V n m r α (1-δ) = a * exp (-x) := by
    rw [V,rpow_def_of_pos (sub_pos.mpr hu),← mul_div_assoc,mul_one]
    unfold x a
    rw [neg_div,neg_neg]
  refine ⟨eq,max_le (eq.le.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [hx])) pb.le)) ?_⟩
  change R * ((V n m r α (1-δ)/R) ^ (R/d)) ≤ a * exp (-(x/2))
  rw [eq,mul_div_right_comm,mul_rpow (by positivity) (exp_pos _).le,← exp_mul]
  have first : (a/R) ^ (R/d) ≤ a/R :=
    rpow_le_self_of_one_le ((one_le_div pr).mpr hb) ((div_le_one dp).mpr dl)
  have second : exp (-x*(R/d)) ≤ exp (-(x/2)) := by
    have half : 1/2 ≤ R/d := (le_div_iff₀ dp).mpr (by linarith only [dh])
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left half (zero_le_one.trans hx)])
  refine (mul_le_mul_of_nonneg_left (mul_le_mul first second (exp_pos _).le
    (by positivity)) pr.le).trans_eq ?_
  rw [← mul_assoc,mul_div_cancel₀ _ pr.ne']

private theorem log_scale {x a : ℝ} (hx : 1 ≤ x) (hp : 0 < a)
    (lo : a * exp (-x) / 2^30 ≤ b) (hi : b ≤ 2^112 * a * exp (-(x/2))) :
    x / 2^113 ≤ log (1+a/b) ∧ log (1+a/b) ≤ 2^31*x := by
  have bp : 0 < b := lt_of_lt_of_le (by positivity) lo
  have pos : 0 < 1+a/b := by positivity
  let C := (2:ℝ)^112
  have hC : 1 ≤ C := by unfold C; norm_num
  have cp := zero_lt_one.trans_le hC
  constructor
  · have cmp : exp (x/2)/C ≤ a/b := by
      rw [div_le_div_iff₀ cp bp]
      rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at hi
      unfold C
      linarith only [hi]
    have inv : 0 ≤ C⁻¹ := by positivity
    have inv' : 0 ≤ 1-C⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hC)
    have conv := convexOn_exp.2 (Set.mem_univ (x/2)) (Set.mem_univ 0)
      inv inv' (by ring)
    simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at conv
    rw [le_log_iff_exp_le pos,show x/2^113=C⁻¹*(x/2) by unfold C; ring]
    rw [div_eq_mul_inv] at cmp
    linarith only [conv,cmp,inv]
  · have cmp : a/b ≤ 2^30 * exp x := by
      rw [div_le_iff₀ bp]
      rw [exp_neg,← div_eq_mul_inv] at lo
      field_simp at lo
      linarith only [lo]
    have inc : 1 ≤ exp x := one_le_exp_iff.mpr (by linarith only [hx])
    have lg := log_le_log pos (show 1+a/b ≤ (1+(2:ℝ)^30) * exp x by
      linarith only [cmp,inc])
    rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at lg
    have up : Real.log (1+(2:ℝ)^30) ≤ (2:ℝ)^30 :=
      (log_le_sub_one_of_pos (by positivity : 0 < 1+(2:ℝ)^30)).trans_eq (by ring)
    have up' : Real.log (1+(2:ℝ)^30) ≤ (2:ℝ)^30*x :=
      up.trans (le_mul_of_one_le_right (by positivity) hx)
    refine lg.trans ((add_le_add up' le_rfl).trans ?_)
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans hx)

end FrUpper

/-- The log comparison holds for both information models and both
regularity conventions. -/
theorem fr_bern_log (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (hd : 0 < δ) (hu : δ < 1) (rare : (r:ℝ)*n ≤ -log (1-δ))
    (cost : FrBernBudget n m r α δ b) :
    let x := -log (1-δ)/((r:ℝ)*n)
    x / 2^113 ≤ log (1+B n m r α/b) ∧ log (1+B n m r α/b) ≤ 2^31*x := by
  intro x
  obtain ⟨lo,hi⟩ := fr_bern_bounds hr hrm hmn ha hd hu cost
  obtain ⟨vlo,whi⟩ := FrUpper.rate_range hr hrm hmn ha.le hu rare
  obtain ⟨eq,cmp⟩ := FrUpper.scale hr hrm hmn ha.le hu rare
  have pr : 0 < (r:ℝ)*n := lt_of_lt_of_le (by norm_num) (R_ge hr hrm hmn)
  rw [eq] at vlo
  apply FrUpper.log_scale ((one_le_div pr).mpr rare) (pr.trans_le (B_ge hrm ha.le))
  · exact (div_le_div_of_nonneg_right vlo (by positivity)).trans lo
  · linarith only [hi,whi,cmp]

/-- When V is at least R the rare-success budget is sharp up to an
absolute multiplicative constant. -/
theorem fr_bern_sharp (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (hd : 0 < δ) (hu : δ < 1) (rare : (r:ℝ)*n ≤ -log (1-δ))
    (wide : (r:ℝ)*n ≤ V n m r α (1-δ)) (cost : FrBernBudget n m r α δ b) :
    V n m r α (1-δ) / 2^30 ≤ b ∧ b ≤ 2^112 * V n m r α (1-δ) := by
  obtain ⟨lo,hi⟩ := fr_bern_bounds hr hrm hmn ha hd hu cost
  obtain ⟨vlo,whi⟩ := FrUpper.rate_range hr hrm hmn ha.le hu rare
  have pr : 0 < (r:ℝ)*n := lt_of_lt_of_le (by norm_num) (R_ge hr hrm hmn)
  have dl : (r:ℝ)*n ≤ ↑(r*(n+m-r):ℕ) := by exact_mod_cast (dim_range r n m hrm hmn).1
  have eq : W n m r α (1-δ) ≤ V n m r α (1-δ) := by
    refine max_le le_rfl ?_
    exact (le_div_iff₀' pr).mp (rpow_le_self_of_one_le
      ((one_le_div pr).mpr wide) ((div_le_one (pr.trans_le dl)).mpr dl))
  exact ⟨(div_le_div_of_nonneg_right vlo (by positivity)).trans lo,
    by linarith only [hi,whi,eq]⟩

end
end MatrixCompletion.Nonadaptive
