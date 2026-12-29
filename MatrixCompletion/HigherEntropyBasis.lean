import MatrixCompletion.HigherFixedFrame

/-! # Leverage-weighted spanning bases with exact information cost

Successively deleting a pivot from an orthogonal projection decreases its trace
by one. Averaging over the pivot with diagonal weights charges every coordinate
exactly its initial leverage. -/
namespace MatrixCompletion.Nonadaptive.Entropy
noncomputable section
open Finset Classical Leverage Module
variable {n r : ℕ}

private structure Kernel (n : ℕ) where
  P : Fin n → Fin n → ℝ
  sym : ∀ i j, P i j = P j i
  idem : ∀ a b, ∑ i, P a i * P i b = P a b

namespace Kernel
variable (K : Kernel n)
private theorem sq (a : Fin n) : ∑ i, (K.P a i)^2 = K.P a a := by
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (K.idem a a)
  rw [pow_two,K.sym i a]

private theorem nn (a : Fin n) : 0 ≤ K.P a a :=
  (K.sq a).symm ▸ sum_nonneg (fun _ _ => sq_nonneg _)

private def Q (i a b : Fin n) : ℝ := K.P a b - K.P a i * K.P i b / K.P i i

private def pivot (i : Fin n) (hi : 0 < K.P i i) : Kernel n where
  P := K.Q i
  sym := by
    intro a b
    unfold Q
    rw [K.sym a b,K.sym a i,K.sym i b,mul_comm (K.P i a)]
  idem := by
    intro a b
    have h (x : Fin n) :
        K.Q i a x * K.Q i x b = K.P a x*K.P x b -
          K.P a i/K.P i i*(K.P i x*K.P x b) -
          K.P i b/K.P i i*(K.P a x*K.P x i) +
          K.P a i*K.P i b/(K.P i i)^2*(K.P i x*K.P x i) := by unfold Q; ring
    simp_rw [h]
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
      K.idem,K.idem,K.idem,K.idem]
    unfold Q
    field_simp
    ring

private theorem step (i j : Fin n) : K.P i i * (K.P j j - K.Q i j j) = K.P i j ^ 2 := by
  rw [Q,sub_sub_cancel,K.sym j i]
  rcases (K.nn i).eq_or_lt with h|h
  · have zero := single_le_sum (s:=univ) (f:=fun j => K.P i j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
    rw [K.sq,← h] at zero
    rw [← h,zero_mul]
    exact le_antisymm (sq_nonneg _) zero
  rw [mul_div_cancel₀ _ h.ne',pow_two]

private def value (c : Fin n → ℝ) := ∑ i, K.P i i * c i
private def loss (c : Fin n → ℝ) (i : Fin n) := K.value c - ∑ j, K.Q i j j * c j

private theorem balance (c : Fin n → ℝ) : ∑ i, K.P i i * K.loss c i = K.value c := by
  have h (i : Fin n) : K.P i i * K.loss c i = ∑ j, K.P j i ^ 2 * c j := by
    unfold loss value
    rw [← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← sub_mul,← mul_assoc,K.step,K.sym i j]
  simp_rw [h]
  rw [sum_comm]
  simp_rw [← sum_mul,K.sq]
  rfl

private theorem trace_pivot (i : Fin n) (hi : 0 < K.P i i) :
    ∑ j, K.Q i j j = (∑ j, K.P j j) - 1 := by
  have h : K.P i i * ((∑ j, K.P j j) - ∑ j, K.Q i j j) = K.P i i := by
    rw [← sum_sub_distrib,mul_sum]
    simp_rw [K.step,K.sq]
  have eq := (mul_left_cancel₀ hi.ne' (h.trans (mul_one _).symm))
  linarith

private theorem reduc (c : Fin n → ℝ) (d : ℕ) (tr : ∑ i, K.P i i = d) :
    (d:ℝ) * Real.exp (-K.value c) ≤
      ∑ i, K.P i i * Real.exp (-c i) * Real.exp (-(∑ j, K.Q i j j * c j)) := by
  have h : ∑ i, K.P i i * (K.loss c i - c i + 1) = d := by
    simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,K.balance,tr]
    simp [value]
  rw [← h,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc,mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (K.nn i)
  refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  unfold loss
  congr 1
  ring

private def remove (i : Fin n) (f : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun t b := f t b - f t i * K.P i b / K.P i i
  map_add' := by
    intro a b
    ext j
    simp
    ring
  map_smul' := by
    intro a b
    ext j
    simp
    ring

private def good (U : Mat n r) (S : Submodule ℝ (Fin r → ℝ))
    {d : ℕ} (x : Fin d → Fin n) : Prop :=
  finrank ℝ S + d ≤ finrank ℝ ↥(S ⊔ rowSpan U x)

private theorem induct (U : Mat n r) (c : Fin n → ℝ) (d : ℕ)
    (tr : ∑ i, K.P i i = d) (dom : ∀ i, K.P i i ≤ lev U i)
    (f : (Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (eq : ∀ i, f (U i) = K.P i)
    (S : Submodule ℝ (Fin r → ℝ)) (kill : S ≤ LinearMap.ker f) :
    (d.factorial:ℝ) * Real.exp (-K.value c) ≤
      ∑ x : Fin d → Fin n, if good U S x then
        ∏ t, lev U (x t) * Real.exp (-c (x t)) else 0 := by
  induction d generalizing K S f with
  | zero =>
    have zero (i : Fin n) : K.P i i = 0 := by
      have h := single_le_sum (s:=univ) (f:=fun i => K.P i i) (fun i _ => K.nn i) (mem_univ i)
      rw [tr,Nat.cast_zero] at h
      exact le_antisymm h (K.nn i)
    have g (x : Fin 0 → Fin n) : good U S x := by
      unfold good
      exact Submodule.finrank_mono le_sup_left
    simp [value,zero,g]
  | succ d ih =>
    let e := Fin.consEquiv (n := d) (fun _ => Fin n)
    rw [← e.sum_comp,Fintype.sum_prod_type,Nat.factorial_succ,Nat.cast_mul,
      mul_comm _ (d.factorial:ℝ),mul_assoc]
    refine (mul_le_mul_of_nonneg_left (K.reduc c (d+1) tr) (by positivity)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rcases (K.nn i).eq_or_lt with hi | hi
    · rw [← hi,zero_mul,zero_mul,mul_zero]
      exact sum_nonneg fun _ _ => ite_nonneg
        (prod_nonneg fun _ _ => mul_nonneg (lev_nonneg _ _) (Real.exp_pos _).le) le_rfl
    let T := S ⊔ Submodule.span ℝ {U i}
    have mem : U i ∈ T := Submodule.mem_sup_right (Submodule.subset_span (by simp))
    have lt : S < T := by
      refine lt_of_le_not_ge le_sup_left (fun le => hi.ne' ?_)
      have zero : f (U i) = 0 := kill (le mem)
      rw [eq] at zero
      exact congrFun zero i
    have tr' : ∑ j, (K.pivot i hi).P j j = d := by
      change ∑ j, K.Q i j j = _
      rw [K.trace_pivot i hi,tr,Nat.cast_succ,add_sub_cancel_right]
    have dom' (j) : (K.pivot i hi).P j j ≤ lev U j := by
      change K.Q i j j ≤ _
      rw [Q,K.sym j i]
      exact (sub_le_self _ (div_nonneg (mul_self_nonneg _) hi.le)).trans (dom j)
    have kill' : T ≤ LinearMap.ker (K.remove i f) := by
      refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · intro t ht
        have z : f t = 0 := kill ht
        ext
        simp [remove,z]
      rintro _ (rfl : _ = U i)
      ext
      simp [remove,eq]
      field_simp
      ring
    have recov := ih (K.pivot i hi) tr' dom' (K.remove i f)
      (fun j => by ext; simp [remove,eq,pivot,Q]) T kill'
    have pos : 0 ≤ (d.factorial:ℝ) * Real.exp (-(K.pivot i hi).value c) := by positivity
    rw [mul_left_comm]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (dom i) (Real.exp_pos _).le)
      recov pos (mul_nonneg (lev_nonneg _ _) (Real.exp_pos _).le)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases ok : good U T x
    · have incl : T ⊔ rowSpan U x ≤ S ⊔ rowSpan U (Fin.cons i x) := by
        refine sup_le (sup_le le_sup_left (le_trans (Submodule.span_mono ?_) le_sup_right))
          (le_trans (Submodule.span_mono ?_) le_sup_right)
        · rintro _ (rfl : _ = U i)
          exact ⟨0,by simp⟩
        rintro _ ⟨j,rfl⟩
        exact ⟨j.succ,by simp⟩
      have up := Submodule.finrank_mono incl
      have down := Submodule.finrank_lt_finrank_of_lt lt
      have ok' : good U S (e (i,x)) := by
        change finrank ℝ S + (d+1) ≤ finrank ℝ ↥(S ⊔ rowSpan U (Fin.cons i x))
        unfold good at ok
        omega
      rw [if_pos ok,if_pos ok',Fin.prod_univ_succ]
      simp [e,Fin.consEquiv]
    rw [if_neg ok,mul_zero]
    exact ite_nonneg (prod_nonneg fun _ _ => mul_nonneg (lev_nonneg _ _)
      (Real.exp_pos _).le) le_rfl

end Kernel

theorem basis_cost_exact (U : Mat n r) (gram : U.transpose * U = 1) (c : Fin n → ℝ) :
    (r:ℝ)^r * Real.exp (-(r:ℝ) - ∑ i, lev U i * c i) ≤
    ∑ x : Fin r → Fin n, if rowSpan U x = ⊤ then
      (∏ j, lev U (x j)) * Real.exp (-(∑ j, c (x j))) else 0 := by
  let K : Kernel n := {
    P := U * U.transpose
    sym := by
      intro i j
      rw [Matrix.mul_apply,Matrix.mul_apply]
      simp [mul_comm]
    idem := by
      intro a b
      rw [← Matrix.mul_apply,Matrix.mul_assoc,← Matrix.mul_assoc U.transpose U U.transpose,
        gram,Matrix.one_mul] }
  have diag (i) : K.P i i = lev U i := by
    change (U * U.transpose) i i = _
    simp [Matrix.mul_apply,lev,pow_two]
  have tr : ∑ i, K.P i i = r := by simp_rw [diag,sum_lev U gram]
  have eq (i) : U.mulVecLin (U i) = K.P i := by
    ext j
    change U.mulVec (U i) j = (U * U.transpose) i j
    simp [Matrix.mulVec,dotProduct,Matrix.mul_apply,mul_comm]
  have h := K.induct U c r tr (fun i => (diag i).le) U.mulVecLin eq ⊥ bot_le
  simp only [Kernel.good,Kernel.value,diag,finrank_bot,Nat.zero_add] at h
  rw [sub_eq_add_neg,Real.exp_add,← mul_assoc,Real.exp_neg,← div_eq_mul_inv]
  have a := Real.pow_div_factorial_le_exp (r:ℝ) (by positivity) r
  rw [div_le_iff₀ (by positivity)] at a
  have b : (r:ℝ)^r / Real.exp r ≤ r.factorial :=
    (div_le_iff₀ (by positivity)).mpr (a.trans_eq (mul_comm _ _))
  refine (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le).trans (h.trans_eq ?_)
  refine sum_congr rfl fun x _ => ?_
  rw [sup_eq_right.mpr (bot_le : (⊥ : Submodule ℝ (Fin r → ℝ)) ≤ rowSpan U x)]
  by_cases hx : rowSpan U x = ⊤
  · have ok : r ≤ finrank ℝ (rowSpan U x) := by rw [hx,finrank_top,finrank_pi,Fintype.card_fin]
    rw [if_pos ok,if_pos hx,prod_mul_distrib,← Real.exp_sum,sum_neg_distrib]
  have gap := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hx)
  rw [finrank_top,finrank_pi,Fintype.card_fin] at gap
  rw [if_neg gap.not_ge,if_neg hx]

end
end MatrixCompletion.Nonadaptive.Entropy
