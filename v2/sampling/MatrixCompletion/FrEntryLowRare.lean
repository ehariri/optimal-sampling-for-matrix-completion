import MatrixCompletion.FrEntryLowMoment
import MatrixCompletion.FrDrawLowMean

/-! # Uniform rare-event bounds for Bernoulli and successive masks

The event of hitting every cell requires many draws from their union.
An exponential tilt with parameter chosen from the success level turns
this into a linear inequality for the mass of that union.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage
variable {n m r w : ℕ} {v : Weight n m} {q b β : ℝ}

theorem FrMoment.test (hmom : FrMoment v b) (hv : IsLaw v)
    (hq : 0 < q) (hu : q ≤ 1) {R : ℝ} (hp : 0 < R) :
    ∃ a : Entry n m → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) ≤ 2*b ∧
      ∀ (T : Sample n m) (E : Sample n m → Prop), q ≤ chance v E →
        (∀ Ω, E Ω → R ≤ ((Ω ∩ T).card:ℝ)) →
        R * Real.exp (Real.log q/R) ≤ 3 * ∑ i ∈ T, a i := by
  obtain ⟨a,na,cap,mom⟩ := hmom
  refine ⟨a,na,cap,fun T E good threshold => ?_⟩
  let t := 1 - Real.log q/R
  let f (i) := if i ∈ T then t else 0
  have tp : 0 ≤ t := sub_nonneg.mpr
    ((div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hq.le hu) hp.le).trans zero_le_one)
  have nn (i) : 0 ≤ f i := ite_nonneg tp le_rfl
  have pos : 0 ≤ ∑ i ∈ T, a i := sum_nonneg fun _ _ => na _
  have mgf := mom f nn
  have val : Real.exp R = q * Real.exp (R*t) := by
    conv_rhs => lhs; rw [← Real.exp_log hq]
    rw [← Real.exp_add,show Real.log q + R*t = R by
      unfold t
      rw [mul_sub,mul_div_cancel₀ _ hp.ne']
      ring]

  have h : Real.exp R ≤ Real.exp ((∑ i ∈ T, a i) * Real.exp t) := by
    rw [val]
    refine (mul_le_mul_of_nonneg_right good (Real.exp_pos _).le).trans
      (le_trans ?_ (mgf.trans (Real.exp_le_exp.mpr ?_)))
    · rw [chance,sum_mul]
      refine sum_le_sum fun Ω _ => ?_
      by_cases h : E Ω
      · rw [if_pos h]
        apply mul_le_mul_of_nonneg_left _ (hv.1 Ω)
        unfold f
        rw [Real.exp_le_exp,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (threshold Ω h) tp
      rw [if_neg h,zero_mul]
      exact mul_nonneg (hv.1 _) (Real.exp_pos _).le
    · rw [← sum_add_sum_compl T, sum_eq_zero (s:=Tᶜ) (fun i hi =>
        by simp [f,mem_compl.mp hi]),add_zero,sum_mul]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (by simp [f,hi]) (na i)
  rw [Real.exp_le_exp] at h
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add,show t + Real.log q/R = 1 by unfold t; ring,mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9]) pos

theorem FrMoment.floor (hmom : FrMoment v b) (hv : IsLaw v)
    (hq : 0 < q) (hu : q ≤ 1) (hr : 0 < r)
    (ok : q ≤ chance v (fun Ω => r ≤ Ω.card)) :
    r * Real.exp (Real.log q/r) ≤ 6*b := by
  obtain ⟨a,_,cap,bound⟩ := hmom.test hv hq hu (Nat.cast_pos.mpr hr)
  have le := bound univ _ ok (fun Ω h => by simpa using h)
  exact le.trans (by linarith only [cap])

theorem FrCover.hits_card (F : FrCover m r w) (σ : Equiv.Perm (Fin m))
    (Ω : Sample n m) (ok : F.hits σ Ω) :
    r*n ≤ (Ω ∩ univ.biUnion (F.cell σ)).card := by
  let C (i : Fin n × Fin r) := Ω ∩ F.cell σ i
  have diff : (univ : Finset (Fin n × Fin r)).toSet.PairwiseDisjoint C :=
    fun i _ j _ ne => (F.cell_disjoint σ i j ne).mono inter_subset_right inter_subset_right
  calc
    _ = ∑ _ : Fin n × Fin r, (1:ℕ) := by simp [mul_comm]
    _ ≤ ∑ i, (C i).card := by
      refine sum_le_sum fun i _ => card_pos.mpr ?_
      obtain ⟨x,hx,he⟩ := not_disjoint_iff.mp (ok i)
      exact ⟨x,mem_inter.mpr ⟨hx,he⟩⟩
    _ = (univ.biUnion C).card := (card_biUnion diff).symm
    _ ≤ _ := card_le_card (biUnion_subset.mpr (fun i hi =>
      subset_inter inter_subset_left (inter_subset_right.trans (subset_biUnion_of_mem _ hi))))

theorem FrMoment.full (hmom : FrMoment v b) (hv : IsLaw v)
    (hq : 0 < q) (hu : q ≤ 1) (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (hp : 0 < β) (width : (w:ℝ) ≤ 2*m/β)
    (F : FrCover m r w) (ok : ∀ σ, q ≤ chance v (F.hits σ)) :
    n * β * Real.exp (Real.log q/((r:ℝ)*n)) ≤ 12*b := by
  obtain ⟨a,nn,cap,lower⟩ := hmom.test hv hq hu (R:=(r:ℝ)*n) (by positivity)
  obtain ⟨σ,hs⟩ := F.shift_mass hm a nn
  let T := (univ : Finset (Fin n × Fin r)).biUnion (F.cell σ)
  have h : (r:ℝ)*n * Real.exp (Real.log q/((r:ℝ)*n)) ≤ 3 * ∑ i ∈ T, a i :=
    lower T _ (ok σ) (fun Ω hx => by exact_mod_cast F.hits_card σ Ω hx)
  have ds : (univ : Finset (Fin n × Fin r)).toSet.PairwiseDisjoint (F.cell σ) :=
    fun i _ j _ => F.cell_disjoint σ i j
  unfold T at h
  rw [sum_biUnion ds] at h
  have comp : (r:ℝ)*w*(∑ e,a e)/m ≤ r * (2*m/β)*(2*b)/m := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left width (by positivity)) cap
      (sum_nonneg fun _ _ => nn _) (by positivity)
  have aux := h.trans (mul_le_mul_of_nonneg_left (hs.trans comp) (by norm_num))
  field_simp at aux
  linarith only [aux]

end
end MatrixCompletion.Nonadaptive

