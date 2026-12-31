import MatrixCompletion.FrDrawLowMean
import MatrixCompletion.HigherEntrySigns

/-! # A light row forces the rank logarithm for fixed masks

Each mask may choose its own least observed row. Every column block has
to be observed in that row. A common permutation then bounds the chance
of simultaneous coverage, without an independence hypothesis on masks.
-/
namespace MatrixCompletion.Nonadaptive.FrDraw
noncomputable section
open Finset Classical

variable {n m r k : ℕ} {ρ q : ℝ}

private theorem light_row (hn : 0 < n) (Ω : Sample n m) :
    ∃ i : Fin n, ((observed Ω {i}).card:ℝ) ≤ Ω.card/(n:ℝ) := by
  letI : NeZero n := ⟨hn.ne'⟩
  let C (i : Fin n) := Ω.filter (fun x => x.1 ∈ ({i} : Finset _))
  have ds : (univ : Finset (Fin n)).toSet.PairwiseDisjoint C := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ hi hj => ne ((mem_singleton.mp (mem_filter.mp hi).2).symm.trans
      (mem_singleton.mp (mem_filter.mp hj).2))
  have total : ∑ i : Fin n, (observed Ω {i}).card ≤ Ω.card := by
    refine (sum_le_sum (g := fun i => (C i).card) fun i _ => card_image_le).trans ?_
    rw [← card_biUnion ds]
    exact card_le_card (biUnion_subset.mpr fun i _ => filter_subset _ Ω)
  have avg : (∑ i : Fin n, ((observed Ω {i}).card:ℝ)) ≤ ∑ _i : Fin n, Ω.card/(n:ℝ) := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
    exact_mod_cast total
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty avg
  exact ⟨i,hi⟩

theorem width (hr : 2 ≤ r) (hrρ : (r:ℝ) ≤ ρ) (hρm : ρ ≤ m) :
    (⌈(m:ℝ)/ρ⌉₊:ℝ) ≤ 2*m/ρ := by
  have two : (2:ℝ) ≤ ρ := (show (2:ℝ) ≤ r by exact_mod_cast hr).trans hrρ
  have hp : 0 < ρ := by linarith only [two]
  have one : (1:ℝ) ≤ (m:ℝ)/ρ := (one_le_div hp).mpr hρm
  rw [mul_div_assoc]
  linarith only [one,Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/ρ)]

private theorem select_blocks (hr : 2 ≤ r) (hrρ : (r:ℝ) ≤ ρ) (hρm : ρ ≤ m) :
    ∃ J : Finset (Fin ((r+1)/2)), r ≤ 8*J.card ∧
      2*(J.card*⌈(m:ℝ)/ρ⌉₊) ≤ m+2 := by
  let H := max 1 (r/4)
  have enough : H ≤ (univ : Finset (Fin ((r+1)/2))).card := by
    rw [card_univ,Fintype.card_fin]
    unfold H
    omega
  obtain ⟨J,_,card⟩ := exists_subset_card_eq enough
  refine ⟨J,by rw [card]; unfold H; omega,?_⟩
  rw [card]
  have two : (2:ℝ) ≤ ρ := (show (2:ℝ) ≤ r by exact_mod_cast hr).trans hrρ
  have hp : 0 < ρ := by linarith only [two]
  by_cases large : 4 ≤ r
  · have wh := (div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 2*m)
      (by positivity : 0 < (r:ℝ)) hrρ)
    have aux : ⌈(m:ℝ)/ρ⌉₊ * r ≤ 2*m := by
      exact_mod_cast (le_div_iff₀ (by positivity)).mp ((width hr hrρ hρm).trans wh)
    have hs : 4*H ≤ r := by unfold H; omega
    nlinarith only [aux,Nat.mul_le_mul_left ⌈(m:ℝ)/ρ⌉₊ hs]
  · have wh := Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)/ρ)
    have half : (m:ℝ)/ρ ≤ (m:ℝ)/2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) two
    rw [show H = 1 by unfold H; omega,one_mul]
    exact_mod_cast (show 2*(⌈(m:ℝ)/ρ⌉₊:ℝ) ≤ m+2 by linarith only [wh,half])

open private miss_exp from MatrixCompletion.HigherEntrySigns in
theorem permutation_hits (hn : 0 < n) (hm : 0 < m) (hr : 2 ≤ r)
    (hrρ : (r:ℝ) ≤ ρ) (hρm : ρ ≤ m)
    (F : FrCover m ((r+1)/2) ⌈(m:ℝ)/ρ⌉₊) (Ω : Sample n m)
    (small : 4*(Ω.card:ℝ) ≤ (n:ℝ)*m) :
    (∑ σ, if F.hits σ Ω then (1:ℝ) else 0)/Fintype.card (Equiv.Perm (Fin m)) ≤
      Real.exp (-(r:ℝ)/8*Real.exp (-(8*Ω.card/((n:ℝ)*ρ)))) := by
  have two : (2:ℝ) ≤ ρ := (show (2:ℝ) ≤ r by exact_mod_cast hr).trans hrρ
  have hp : 0 < ρ := by linarith only [two]
  obtain ⟨i,hi⟩ := light_row hn Ω
  obtain ⟨J,many,room⟩ := select_blocks hr hrρ hρm
  have hit := perm_all_hit hm (by positivity : 0 ≤ Ω.card/(n:ℝ)) J F.blocks
    (fun _ => observed Ω {i}) (fun a _ b _ => F.disj a b)
    (fun a _ => F.width a) (fun _ _ => hi) room
  refine le_trans ?_ (hit.trans ?_)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun σ _ => ?_
    by_cases h : F.hits σ Ω
    · have cover (a) (_ : a ∈ J) : ¬ Disjoint ((F.blocks a).map σ.toEmbedding)
          (observed Ω {i}) := fun bad => h (i,a) ((disjoint_observed _ _ _).mpr bad)
      rw [if_pos h,if_pos (show ∀ a ∈ J, ¬ Disjoint ((F.blocks a).map σ.toEmbedding)
        (observed Ω {i}) from cover)]
    · rw [if_neg h]
      split <;> norm_num
  let x := 2*(Ω.card/(n:ℝ))/m
  let a := Real.exp (-(8*Ω.card/((n:ℝ)*ρ)))
  have lo : 0 ≤ x := by unfold x; positivity
  have hi : x ≤ 1/2 := by
    unfold x
    field_simp
    linarith only [small]
  have prob : a ≤ (max 0 (1-x))^⌈(m:ℝ)/ρ⌉₊ := by
    refine (miss_exp lo hi ?_).trans (pow_le_pow_left₀
      (by linarith only [hi] : 0 ≤ 1-x) (le_max_right _ _) _)
    refine (mul_le_mul_of_nonneg_right (width hr hrρ hρm) (by positivity)).trans_eq ?_
    unfold x
    field_simp
    ring
  have nn : 0 ≤ 1-(max 0 (1-x))^⌈(m:ℝ)/ρ⌉₊ :=
    sub_nonneg.mpr (pow_le_one₀ (le_max_left _ _) (max_le zero_le_one (sub_le_self 1 lo)))
  have cmp := (sub_le_sub_left prob 1).trans
    (show 1-a ≤ Real.exp (-a) by linarith only [Real.add_one_le_exp (-a)])
  refine (pow_le_pow_left₀ nn cmp J.card).trans ?_
  rw [← Real.exp_nat_mul]
  have count : (r:ℝ) ≤ 8*J.card := by exact_mod_cast many
  apply Real.exp_le_exp.mpr
  change (J.card:ℝ)*(-a) ≤ -(r:ℝ)/8*a
  linarith only [mul_le_mul_of_nonneg_right count (show 0 ≤ a from (Real.exp_pos _).le)]

theorem fixed_log {W : Weight n m} (hn : 0 < n) (hm : 0 < m) (hr : 2 ≤ r)
    (hrρ : (r:ℝ) ≤ ρ) (hρm : ρ ≤ m)
    (F : FrCover m ((r+1)/2) ⌈(m:ℝ)/ρ⌉₊) (hw : IsLaw W) (fk : Fixed W k)
    (hp : 0 < q) (hit : ∀ σ, q ≤ chance W (F.hits σ))
    (small : 4*(k:ℝ) ≤ (n:ℝ)*m) :
    (r:ℝ)/8*Real.exp (-(8*k/((n:ℝ)*ρ))) ≤ -Real.log q := by
  let a := (r:ℝ)/8*Real.exp (-(8*k/((n:ℝ)*ρ)))
  let M := Fintype.card (Equiv.Perm (Fin m))
  have mp : (0:ℝ) < M := by exact_mod_cast Fintype.card_pos
  have each (Ω : Sample n m) :
      (∑ σ, if F.hits σ Ω then W Ω else 0) ≤ W Ω * (Real.exp (-a) * M) := by
    by_cases hz : W Ω = 0
    · simp [hz]
    have size := fk Ω hz
    have h := permutation_hits hn hm hr hrρ hρm F Ω (by rwa [size])
    rw [size,neg_div,neg_mul,div_le_iff₀ mp] at h
    simpa only [mul_sum,mul_ite,mul_one,mul_zero] using mul_le_mul_of_nonneg_left h (hw.1 Ω)
  have H : q*M ≤ Real.exp (-a)*M := by
    calc
      _ = ∑ _ : Equiv.Perm (Fin m), q := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ σ, chance W (F.hits σ) := sum_le_sum fun σ _ => hit σ
      _ ≤ _ := by
        unfold chance
        rw [sum_comm]
        refine (sum_le_sum fun Ω _ => each Ω).trans_eq ?_
        rw [← sum_mul,hw.2,one_mul]
  have lg := Real.log_le_log hp ((mul_le_mul_iff_left₀ mp).mp H)
  rw [Real.log_exp] at lg
  change a ≤ -Real.log q
  linarith only [lg]

end
end MatrixCompletion.Nonadaptive.FrDraw
