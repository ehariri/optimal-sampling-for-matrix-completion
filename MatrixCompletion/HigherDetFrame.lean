import MatrixCompletion.ImpRows
import MatrixCompletion.CutNecessary

/-! # A common score profile with equal-size active blocks -/
namespace MatrixCompletion.Nonadaptive.HigherDet
noncomputable section
open Finset Classical Leverage Minimax

variable {n m r g : ℕ} {S : Finset (Fin n)}

/-- A union of complete copies of the coordinate basis covers at least
half of the labels. The other labels will have score zero. -/
theorem active (hr : 0 < r) (hrn : r ≤ n) :
    ∃ g : ℕ, ∃ S : Finset (Fin n), 0 < g ∧ S.card = r*g ∧ n < 2*S.card ∧ n < S.card + r := by
  let g := n/r
  have hg : 0 < g := Nat.div_pos hrn hr
  have fit : r*g ≤ (univ : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin]
    exact Nat.mul_div_le n r
  obtain ⟨S,_,size⟩ := exists_subset_card_eq fit
  refine ⟨g,S,hg,size,?_⟩
  have tmp : n%r + r*g = n := Nat.mod_add_div n r
  have low : r ≤ r*g := Nat.le_mul_of_pos_right r hg
  have := Nat.mod_lt n hr
  omega

/-- Send a specified collection of positions into an allowed set of labels. -/
theorem place (size : S.card = r*g) (D : Finset (Fin r × Fin g))
    (T : Finset (Fin n)) (sub : T ⊆ S) (room : D.card ≤ T.card) :
    ∃ e : (Fin r × Fin g) ≃ S, ∀ p ∈ D, (e p).val ∈ T := by
  let e : (Fin r × Fin g) ≃ S := Fintype.equivOfCardEq (by simp [size])
  let B := T.subtype (· ∈ S)
  have card : B.card = T.card := by
    rw [card_subtype,filter_true_of_mem (fun _ h => sub h)]
  have fit : (D.map e.toEmbedding).card ≤ B.card := by rwa [card_map,card]
  obtain ⟨R,hR,hc⟩ := exists_subset_card_eq fit
  let t := Finset.equivOfCardEq hc.symm
  refine ⟨e.trans t.extendSubtype,fun p hp => ?_⟩
  exact mem_subtype.mp (hR (t.extendSubtype_mem (e p) (mem_map.mpr ⟨p,hp,rfl⟩)))

def rowScores (S : Finset (Fin n)) (g : ℕ) (i : Fin n) : ℝ :=
  if i ∈ S then 1/(g:ℝ) else 0

def base (e : (Fin r × Fin g) ≃ S) : Mat n r := fun i j =>
  if hi : i ∈ S then
    if (e.symm ⟨i,hi⟩).1 = j then √(1/(g:ℝ)) else 0
  else 0

theorem base_at (e : (Fin r × Fin g) ≃ S) (p : Fin r × Fin g) (j : Fin r) :
    base e (e p).val j = if p.1 = j then √(1/(g:ℝ)) else 0 := by
  simp [base, (e p).property]

theorem base_energy (e : (Fin r × Fin g) ≃ S) (i : Fin n) :
    energy (base e) i = rowScores S g i := by
  by_cases h : i ∈ S <;> simp [rowScores,energy,base,h,ite_pow]

theorem base_gram (e : (Fin r × Fin g) ≃ S) (hg : 0 < g) :
    (base e).transpose * base e = 1 := by
  have gp : (0:ℝ) < g := by exact_mod_cast hg
  ext j k
  let f (i : Fin n) := base e i j * base e i k
  calc
    _ = ∑ i ∈ S, f i := by
      change ∑ i, f i = _
      exact (sum_subset (subset_univ S) (fun i _ hi => by simp [f,base,hi])).symm
    _ = ∑ p : Fin r × Fin g, f (e p).val := by
      rw [← S.sum_attach f]
      exact (e.sum_comp (fun x => f x.val)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [f,base_at,ite_mul,mul_ite,Matrix.one_apply,← pow_two, gp.ne', eq_comm]

theorem base_zero (e : (Fin r × Fin g) ≃ S) (j : Fin r) (i : Fin n)
    (avoid : ∀ k : Fin g, (e (j,k)).val ≠ i) : base e i j = 0 := by
  by_cases hi : i ∈ S
  · have neq : (e.symm ⟨i,hi⟩).1 ≠ j := by
      intro he
      apply avoid (e.symm ⟨i,hi⟩).2
      rw [← he, Prod.mk.eta,e.apply_symm_apply]
    simp [base,hi,neq]
  simp [base,hi]

end
end MatrixCompletion.Nonadaptive.HigherDet
