import MatrixCompletion.FixFloor
import MatrixCompletion.NAEnvelope

/-! # Deterministic rank-one sampling when every singleton is admissible -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Minimax

variable {n m : ℕ} {α δ : ℝ}

private def unitCol (i : Fin n) : Mat n 1 := fun a _ => if a = i then 1 else 0

private theorem unitCol_gram (i : Fin n) : (unitCol i).transpose * unitCol i = 1 := by
  ext k l
  have eq : k = l := Subsingleton.elim _ _
  subst l
  simp [Matrix.mul_apply,unitCol]

private def spike (i : Fin n) (j : Fin m) (t : ℕ) : Mat n m :=
  fun a b => if (a,b) = (i,j) then (t:ℝ)+1 else 0

private theorem spike_good (hmn : m ≤ n) (ha : (n:ℝ) ≤ α)
    (i : Fin n) (j : Fin m) (t : ℕ) :
    ∃ S : CompactSVD (spike i j t) 1, Incoherent S α := by
  have eq : spike i j t =
      unitCol i * Matrix.diagonal (fun _ : Fin 1 => (t:ℝ)+1) * (unitCol j).transpose := by
    ext a b
    by_cases h : a = i <;> by_cases g : b = j <;>
      simp [spike,unitCol,Matrix.mul_apply,h,g]
  let S : CompactSVD (spike i j t) 1 := ⟨unitCol i,unitCol j,fun _ => (t:ℝ)+1,
    unitCol_gram i,unitCol_gram j,fun _ => by positivity,eq⟩
  have left : 1 ≤ α/n := (one_le_div (Nat.cast_pos.mpr i.pos)).mpr ha
  have right : 1 ≤ α/m :=
    (one_le_div (Nat.cast_pos.mpr j.pos)).mpr ((Nat.cast_le.mpr hmn).trans ha)
  refine ⟨S,?_⟩
  simp only [Incoherent,S,unitCol,Fin.sum_univ_one,Nat.cast_one,mul_one]
  constructor
  · intro a
    split <;> simp [left,zero_le_one.trans left]
  · intro b
    split <;> simp [right,zero_le_one.trans right]

/-- At a missed position all positive spikes have identical observations.
Varying their magnitude rules out every positive uniform success level. -/
private theorem spike_full (hmn : m ≤ n) (ha : (n:ℝ) ≤ α) (hu : δ < 1)
    (Ω : Sample n m) (ok : HiddenSolves 1 α δ (point Ω)) : Ω = univ := by
  apply eq_univ_of_forall
  rintro ⟨i,j⟩
  by_contra miss
  have pos : 0 < 1-δ := sub_pos.mpr hu
  obtain ⟨L,large⟩ := exists_nat_gt (1/(1-δ))
  let F (t : Fin L) := spike i j t.val
  have inj : Function.Injective F := by
    intro t u h
    have key := congrFun (congrFun h i) j
    exact Fin.ext (by simpa [F,spike] using key)
  have count := ok.image_bound F (fun t => spike_good hmn ha i j t.val) inj
  simp only [point,ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,if_true,Fintype.card_fin] at count
  have few : (univ.image (fun t => sampleProj Ω (F t))).card ≤ 1 := by
    refine le_trans (card_le_card (t := ({0} : Finset (Mat n m))) ?_) (card_singleton _).le
    intro X hX
    obtain ⟨t,_,rfl⟩ := mem_image.mp hX
    apply mem_singleton.mpr
    ext a b
    by_cases h : (a,b) = (i,j)
    · simp [sampleProj,h,miss]
    · simp [sampleProj,F,spike,h]
  exact ((div_lt_iff₀ pos).mp large).not_ge (count.trans (by exact_mod_cast few))

/-- With no restriction on the singleton support, a deterministic design
must observe every position for any positive uniform success probability. -/
theorem fix_full_det (hm : 0 < m) (hmn : m ≤ n) (ha : (n:ℝ) ≤ α)
    (hd : 0 ≤ δ) (hu : δ < 1) :
    blindBudget .deterministic n m 1 α δ = (n:ℝ)*m ∧
    envelopeBudget .deterministic n m 1 α δ = (n:ℝ)*m := by
  have one : 1 ≤ α := le_trans (by exact_mod_cast hm.trans_le hmn) ha
  have full : EnvelopeFeasible .deterministic n m 1 α δ ((n:ℝ)*m) := by
    refine ⟨0,fun u v _ _ _ => ⟨point univ,point_law _,⟨univ,rfl⟩,
      by simp [point_cost,Entry],envelope_nuclear_solves (point_law _) ?_⟩⟩
    intro X _ _ _
    rw [chance_point,if_pos (uniqueRecovery_univ X)]
    exact sub_le_self _ hd
  have link {b : ℝ} (h : EnvelopeFeasible .deterministic n m 1 α δ b) :
      BlindFeasible .deterministic n m 1 α δ b := h.hidden one_pos hm hmn one
  have low : ∀ b ∈ {b | BlindFeasible .deterministic n m 1 α δ b}, (n:ℝ)*m ≤ b := by
    rintro b ⟨_,w,_,allowed,bound,ok⟩
    obtain ⟨Ω,rfl⟩ := (show ∃ Ω, w = point Ω from allowed)
    rw [spike_full hmn ha hu Ω ok] at bound
    simpa [point_cost,Entry] using bound
  have low' : ∀ b ∈ {b | EnvelopeFeasible .deterministic n m 1 α δ b}, (n:ℝ)*m ≤ b :=
    fun b hb => low b (link hb)
  exact ⟨le_antisymm (csInf_le ⟨_,low⟩ (link full)) (le_csInf ⟨_,link full⟩ low),
    le_antisymm (csInf_le ⟨_,low'⟩ full) (le_csInf ⟨_,full⟩ low')⟩

end
end MatrixCompletion.Nonadaptive
