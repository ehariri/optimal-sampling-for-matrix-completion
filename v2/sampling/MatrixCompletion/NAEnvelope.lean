import MatrixCompletion.NAApproxMask
import MatrixCompletion.NAApproxEntry
import MatrixCompletion.NAIncoherentIndependent
import MatrixCompletion.NAClassification

/-! # Overestimates and the corresponding class with no side information

A constant pair of upper bounds makes any score-based experiment solve
the whole incoherence class. Conversely, the upper bounds are valid with
any supplied vectors satisfying the same two total-mass bounds.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
variable {n m r k : ℕ} {α δ b : ℝ} {w : Weight n m}

def BlindFeasible (d : Model) (n m r : ℕ) (α δ b : ℝ) : Prop :=
  ∃ (k : ℕ) (w : Weight n m), IsLaw w ∧ Allowed d k w ∧ cost w ≤ b ∧ HiddenSolves r α δ w

def blindBudget (d : Model) (n m r : ℕ) (α δ : ℝ) : ℝ :=
  sInf {b | BlindFeasible d n m r α δ b}

private theorem blind_deterministic (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hu : δ ≤ 1/10) (T : Sample n m)
    (ok : HiddenSolves r α δ (point T)) : (↑(n*m):ℝ)/8 < cost (point T) := by
  obtain ⟨F⟩ := geometry (by omega : 0 < r) hrm hmn
  rw [point_cost]
  by_contra! small
  have sz : 8*T.card ≤ n*m := by
    exact_mod_cast (show (8:ℝ)*T.card ≤ ↑(n*m) by linarith only [small])
  obtain ⟨σ,miss⟩ := deterministic_miss hr hrm hmn F T sz
  obtain ⟨β,fin,f,p,hp,mass,law,A,hA⟩ := ok
  obtain ⟨x,low⟩ := rect_records (F.family σ).toPairedInputs univ f p
    (fun t _ => hp t) mass _ (law (hitsAll (F.family σ).cells)) A
  obtain ⟨S,inc,_⟩ := (F.family σ).admissible x
  have good : Incoherent S α := by
    have le := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg r)
    exact ⟨fun i => (inc.1 i).trans (div_le_div_of_nonneg_right le (Nat.cast_nonneg n)),
      fun j => (inc.2 j).trans (div_le_div_of_nonneg_right le (Nat.cast_nonneg m))⟩
  rw [chance_point,if_neg miss] at low
  linarith only [low,hu,hA _ S good]

theorem blind_lower (d : Model) (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ ≤ 1/10)
    (feas : BlindFeasible d n m r α δ b) :
    envelopeRate d n m r α δ / 2^20 ≤ b := by
  obtain ⟨k,w,hw,allow,hb,ok⟩ := feas
  refine le_trans ?_ hb
  cases d with
  | bernoulli => exact (hidden_independent_lower hr hrm hmn ha hd hu hw allow ok).le
  | successive => exact (hidden_successive_lower hr hrm hmn ha hd hu allow ok).le
  | deterministic =>
    obtain ⟨T,rfl⟩ := (show ∃ T, w = point T from allow)
    change (↑(n*m):ℝ) / 2^20 ≤ _
    linarith only [blind_deterministic hr hrm hmn ha hu T ok,Nat.cast_nonneg (α:=ℝ) (n*m)]
  | joint | fixed =>
    have h := hidden_feasible_lower .mean hr hrm hmn ha hd hu (b:=cost w)
      ⟨w,hw,by simp,le_rfl,ok⟩
    change hiddenRate n m r α δ / 2^20 ≤ _
    linarith only [h,hiddenRate_pos (by omega : 0 < r) hrm hmn ha hd hu]

private theorem cap_bound {z : ℝ} (hz : 0 ≤ z) {C : ℝ} (hc : C ≤ 2^50) :
    min (↑(n*m):ℝ) (C * z) ≤ 2^50 * min (↑(n*m):ℝ) z := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2^50)]
  exact min_le_min (le_mul_of_one_le_left (by positivity) (by norm_num))
    (mul_le_mul_of_nonneg_right hc hz)

theorem envelope_upper (d : Model) (hr : 0 < r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    ∃ b, EnvelopeFeasible d n m r α δ b ∧ b ≤ 2^50 * envelopeRate d n m r α δ := by
  have hh := (hiddenRate_pos hr hrm hmn ha hd hu).le
  have he := zero_le_one.trans (one_le_mul_of_one_le_of_one_le ha (dimRate_one hr hrm hmn hd hu))
  cases d with
  | joint =>
    exact ⟨_,envelope_joint_upper hr hrm hmn ha hd hu,
      mul_le_mul_of_nonneg_right (by norm_num : (32:ℝ) ≤ 2^50) hh⟩
  | fixed =>
    exact ⟨_,envelope_fixed_upper hr hrm hmn ha hd hu,
      mul_le_mul_of_nonneg_right (by norm_num : (32:ℝ) ≤ 2^50) hh⟩
  | bernoulli =>
    refine ⟨_,⟨0,?_⟩,cap_bound (n:=n) (m:=m) he (le_refl ((2:ℝ)^50))⟩
    intro u v su sv _
    obtain ⟨w,hw,hi,bd,h⟩ := approximate_bern_upper hr hrm hmn ha hd hu u v su sv
    exact ⟨w,hw,hi,bd,envelope_nuclear_solves hw h⟩
  | successive =>
    obtain ⟨k,bd,H⟩ := approximate_successive_upper hr hrm hmn ha hd hu
    refine ⟨↑k,⟨k,?_⟩,bd.trans (cap_bound he (by norm_num))⟩
    intro u v su sv _
    obtain ⟨w,hw,hi,eq,h⟩ := H u v su sv
    exact ⟨w,hw,hi,eq.le,envelope_nuclear_solves hw h⟩
  | deterministic =>
    refine ⟨↑(n*m),⟨n*m,?_⟩,le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)⟩
    intro u v _ _ _
    refine ⟨point univ,point_law _,⟨univ,rfl⟩,by simp [point_cost,Entry],
      envelope_nuclear_solves (point_law _) ?_⟩
    intro X _ _ _
    rw [chance_point,if_pos (uniqueRecovery_univ X)]
    exact sub_le_self _ hd.le

/-- For rank at least two the same rate governs both experiments. -/
theorem envelope_classification (d : Model) (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 ≤ α) (hd : 0 < δ) (hu : δ ≤ 1/10) :
    envelopeRate d n m r α δ / 2^20 ≤ blindBudget d n m r α δ ∧
    blindBudget d n m r α δ ≤ envelopeBudget d n m r α δ ∧
    envelopeBudget d n m r α δ ≤ 2^50 * envelopeRate d n m r α δ := by
  have rp : 0 < r := by omega
  have link {x : ℝ} (f : EnvelopeFeasible d n m r α δ x) :
      BlindFeasible d n m r α δ x := f.hidden rp hrm hmn ha
  have low : ∀ x ∈ {x | BlindFeasible d n m r α δ x}, envelopeRate d n m r α δ / 2^20 ≤ x :=
    fun _ h => blind_lower d hr hrm hmn ha hd hu h
  have lb : BddBelow {x | BlindFeasible d n m r α δ x} := ⟨_,fun x hx => low x hx⟩
  have lb' : BddBelow {x | EnvelopeFeasible d n m r α δ x} :=
    ⟨_,fun x hx => low x (link hx)⟩
  obtain ⟨b,hb,upper⟩ := envelope_upper d rp hrm hmn ha hd hu
  exact ⟨le_csInf ⟨b,link hb⟩ low,
    le_csInf ⟨b,hb⟩ (fun _ h => csInf_le lb (link h)), (csInf_le lb' hb).trans upper⟩

end
end MatrixCompletion.Nonadaptive
