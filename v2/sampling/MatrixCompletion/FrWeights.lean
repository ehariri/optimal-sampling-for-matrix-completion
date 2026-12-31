import MatrixCompletion.FrWeightsProduct

/-! # Finite weights on configurations of arithmetic rotations

Rescale by H and choose one common shift maximizing the sum of the
product cutoff. All configurations in its support lie in the original
2H box. An enlarged cutoff pays for every symmetric displacement, with
total mass inflated by at most exp(40 Δ² f |V| / H²).
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical FrWeight

theorem fr_weights {Δ : ℝ} (hd : 1 ≤ Δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : ℕ} {B H : ℝ} (R : FrRotations f Δ B) (V : Type) [Fintype V],
      C ≤ H → ∃ (w p : (V → R.Λ) → ℝ) (G A : Finset (V → R.Λ)),
      (∀ x, 0 ≤ w x) ∧ (∀ x, 0 ≤ p x) ∧ (∀ x, x ∉ A → p x = 0) ∧
      (0 < ∑ x ∈ G, w x) ∧
      ((∑ x ∈ A, p x) ≤ Real.exp (C*f*Fintype.card V/H^2) * ∑ x ∈ G, w x) ∧
      (∀ x ∈ G, ∀ j i, |(x j).val i| ≤ 2*H) ∧
      (∀ x ∈ G, ∀ y : V → R.Λ, (∀ j i, |(y j).val i| ≤ Δ) →
        2*w x ≤ p (x+y) + p (x-y)) := by
  have dC : Δ ≤ 40*Δ^2 := by
    nlinarith only [hd,mul_le_mul_of_nonneg_left hd (show 0 ≤ Δ by linarith only [hd])]
  refine ⟨40*Δ^2,hd.trans dC,?_⟩
  intro f B H R V fin high
  have hp : 0 < H := lt_of_lt_of_le zero_lt_one (hd.trans (dC.trans high))
  let a : (V → R.Λ) →+ (V × Fin f → ℝ) :=
    { toFun := fun x i => (x i.1).val i.2 / H
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp [add_div] }
  have eq (x : V → R.Λ) (i : V × Fin f) : |a x i| = |(x i.1).val i.2| / H := by
    change |(x i.1).val i.2 / H| = _
    rw [abs_div,abs_of_pos hp]
  let cube (t : ℝ) := Fintype.piFinset (fun _ : V => (R.finite (t*H)).toFinset)
  have mem (t : ℝ) (x : V → R.Λ) : x ∈ cube t ↔ ∀ j i, |(x j).val i| ≤ t*H := by
    simp only [cube,Fintype.mem_piFinset,Set.Finite.mem_toFinset,Set.mem_setOf_eq]
  have full (t : ℝ) (x : V → R.Λ) (h : ∀ i, |a x i| ≤ t) : x ∈ cube t := by
    refine (mem _ _).mpr fun j i => (div_le_iff₀ hp).mp ?_
    rw [← eq x (j,i)]
    exact h _
  obtain ⟨z,hz,pos,bound⟩ := best_shift a (cube 2) (full 2)
  let ε := Δ/H
  refine ⟨fun x => box (a x + z),fun x => enlarged ε (a x + z),cube 2,cube 4,
    fun _ => box_nn _,fun _ => enlarged_nn _ _,?_,pos,?_,?_,?_⟩
  · intro x hx
    by_contra bad
    apply hx
    apply full
    intro i
    have ub := enlarged_bound bad i
    rw [Pi.add_apply] at ub
    have eq' : a x i = a x i + z i - z i := (add_sub_cancel_right _ _).symm
    conv_lhs => rw [eq']
    exact (abs_sub _ _).trans (by linarith only [ub,hz i])
  · refine (enlarged_mass ε a (cube 4) pos.le (bound _) z).trans_eq ?_
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    have comp : 40*ε^2*(Fintype.card V*f:ℝ) = 40*Δ^2*f*Fintype.card V/H^2 := by
      unfold ε
      ring
    rw [comp]
  · exact fun x hx => (mem _ _).mp hx
  · intro x _ y hy
    have low (i) : |a y i| ≤ ε := by
      rw [eq]
      exact div_le_div_of_nonneg_right (hy _ _) hp.le
    change 2*box (a x + z) ≤ enlarged ε (a (x+y)+z) + enlarged ε (a (x-y)+z)
    rw [map_add,map_sub,add_right_comm (a x) (a y) z,sub_add_eq_add_sub]
    exact symmetric_product ((div_le_one hp).mpr (dC.trans high)) _ _ low

end
end MatrixCompletion.Nonadaptive
