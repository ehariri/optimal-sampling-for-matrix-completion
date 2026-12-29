import MatrixCompletion.FrCoverPatch
import MatrixCompletion.FrEntryUpBase

/-! # The short-count obstruction for Borel rules with strict slack

With constant upper bounds the full rank chart is available. For every
short record the set where a Borel rule succeeds with positive probability
is meager in this chart. One common target therefore receives no success
from any short record, including when the law is refined by a finite tag.
-/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax Filter TopologicalSpace
variable {n m r k : ℕ} {α s b : ℝ} {d : Model}

open private slice_zero from MatrixCompletion.BorSlices in
theorem fr_bor_record {β : Type} [Fintype β] (hr : 2 ≤ r)
    (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α)
    (f : β → Sample n m) (p : β → ℝ) (hp : ∀ t, 0 ≤ p t) (A : β → BorRule n m)
    (ok : ∀ X : Mat n m, ∀ S : CompactSVD X r, Incoherent S α →
      s ≤ ∑ t, p t * (A t).success (f t) X) :
    s ≤ ∑ t, if r*(n+m-r) ≤ (f t).card then p t else 0 := by
  let D := r*(n+m-r)
  obtain ⟨O,X,ho,ne,inj,smooth,good⟩ := FrCover.patch (by omega : 0 < r) hrm hmn ha (d:=D) rfl
  have all : ∀ᶠ x in residual (PatchDomain D), ∀ t, (f t).card < D →
      x ∈ O → (A t).success (f t) (X x) = 0 := by
    apply eventually_all.mpr
    intro t
    by_cases ht : (f t).card < D
    · exact (slice_zero (bor_free D) ho X inj smooth _ ht (A t)).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (ht h).elim
  obtain ⟨x,hx,fail⟩ := (dense_of_mem_residual all).inter_open_nonempty O ho ne
  obtain ⟨S,hS⟩ := good x hx
  refine (ok _ S hS).trans (sum_le_sum fun t _ => ?_)
  split_ifs with ht
  · exact mul_le_of_le_one_right (hp t) ((A t).le_one _ _)
  · rw [fail t (lt_of_not_ge ht) hx,mul_zero]

private theorem bounds_realized (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α) :
    (∑ _ : Fin n, α*r/n) ≤ α*r ∧ (∑ _ : Fin m, α*r/m) ≤ α*r ∧
    EnvelopeRealized r (fun _ : Fin n => α*r/n) (fun _ : Fin m => α*r/m) := by
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  refine ⟨by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)],
    by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)],?_⟩
  obtain ⟨O,X,_,⟨x,hx⟩,_,_,good⟩ := FrCover.patch (by omega : 0 < r) hrm hmn ha rfl
  obtain ⟨S,hS⟩ := good x hx
  exact ⟨X x,S,hS⟩

theorem fr_bor_floor (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α)
    (ok : FrBor d n m r α s b) :
    ∃ (k : ℕ) (w : Weight n m), IsLaw w ∧ Allowed d k w ∧ cost w ≤ b ∧
      s ≤ chance w (fun Ω => r*(n+m-r) ≤ Ω.card) := by
  obtain ⟨su,sv,ad⟩ := bounds_realized hr hrm hmn ha
  obtain ⟨k,plan⟩ := ok
  obtain ⟨w,hw,adm,cst,β,fin,f,p,hp,_,law,A,good⟩ := plan _ _ su sv ad
  refine ⟨k,w,hw,adm,cst,?_⟩
  rw [law]
  refine (fr_bor_record hr hrm hmn ha f p hp A (fun X S h => good X S h.1 h.2)).trans_eq ?_
  exact sum_congr rfl fun t _ => by by_cases h : r*(n+m-r) ≤ (f t).card <;> simp [h]


private theorem count_floor {w : Weight n m} (hw : IsLaw w) (fk : Fixed w k)
    (bound : cost w ≤ b) (hs : 0 < s) (chance : s ≤ chance w (fun Ω => r*(n+m-r) ≤ Ω.card)) :
    (↑(r*(n+m-r)):ℝ) ≤ b := by
  rw [fixed_cost hw fk] at bound
  refine (Nat.cast_le.mpr ?_).trans bound
  by_contra! small
  apply hs.not_ge
  refine chance.trans (le_of_eq (sum_eq_zero fun Ω _ => ?_))
  split_ifs with h
  · by_contra nz
    exact small.not_ge (h.trans_eq (fk Ω nz))
  exact rfl

theorem fr_bor_fixed_floor (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α)
    (hs : 0 < s) (ok : FrBor .fixed n m r α s b) : (↑(r*(n+m-r)):ℝ) ≤ b := by
  obtain ⟨k,w,hw,fk,bound,h⟩ := fr_bor_floor hr hrm hmn ha ok
  exact count_floor (k := k) hw fk bound hs h

theorem fr_bor_succ_floor (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α)
    (hs : 0 < s) (ok : FrBor .successive n m r α s b) : (↑(r*(n+m-r)):ℝ) ≤ b := by
  obtain ⟨k,w,hw,succ,bound,h⟩ := fr_bor_floor hr hrm hmn ha ok
  exact count_floor hw (Successive.fixed (k := k) succ) bound hs h

theorem fr_bor_iid_floor (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 < α)
    (hs : 0 < s) (ok : FrIID n m r k α s) : r*(n+m-r) ≤ k := by
  obtain ⟨su,sv,ad⟩ := bounds_realized hr hrm hmn ha
  obtain ⟨p,A,good⟩ := ok _ _ su sv ad
  have h := fr_bor_record hr hrm hmn ha (fun x => univ.image x)
    (fun x => ∏ t, p.prob (x t)) (fun _ => prod_nonneg fun _ _ => p.nonneg _) A
    (fun X S h => good X S h.1 h.2)
  by_contra! small
  apply hs.not_ge
  refine h.trans (le_of_eq (sum_eq_zero fun x _ => ?_))
  exact if_neg (not_le.mpr ((card_image_le.trans (by simp : (univ : Finset (Fin k)).card ≤ k)).trans_lt small))


/-- The factorial lower bound uses the full dimension of the rank chart.
The supplied bounds are constant over the entire patch. -/
theorem fr_bor_bern_factorial (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (ok : FrBor .bernoulli n m r α s b) :
    0 ≤ b ∧ s * (r*(n+m-r)).factorial ≤ b^(r*(n+m-r)) := by
  obtain ⟨k,w,_,ind,cst,hit⟩ := fr_bor_floor hr hrm hmn ha ok
  obtain ⟨π,hπ,hu,rfl⟩ := independent_iff.mp ind
  rw [bern_cost] at cst
  have pos := sum_nonneg (s:=univ) fun i _ => hπ i
  exact ⟨pos.trans cst,(mul_le_mul_of_nonneg_right hit (Nat.cast_nonneg _)).trans
    ((bern_factorial π hπ hu _).trans (pow_le_pow_left₀ pos cst _))⟩

theorem fr_bor_bern_lower (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (ha : 1 < α) (hs : 0 < s) (ok : FrBor .bernoulli n m r α s b) :
    ((↑(r*(n+m-r)):ℝ)/Real.exp 1) * s ^ ((1:ℝ)/↑(r*(n+m-r))) ≤ b := by
  obtain ⟨nn,fac⟩ := fr_bor_bern_factorial hr hrm hmn ha ok
  let D := r*(n+m-r)
  have dp : 0 < D := Nat.mul_pos (by omega) (by omega)
  apply le_of_pow_le_pow_left₀ dp.ne' nn
  change ((D:ℝ)/Real.exp 1 * s ^ ((1:ℝ)/(D:ℝ))) ^ D ≤ b^D
  rw [mul_pow,one_div,Real.rpow_inv_natCast_pow hs.le dp.ne',mul_comm,div_pow]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hs.le) fac
  rw [div_le_iff₀ (by positivity),mul_comm,← Real.exp_nat_mul,mul_one]
  exact (div_le_iff₀ (by positivity : 0 < (D.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp D (by positivity) D)

end
end MatrixCompletion.Nonadaptive

