import MatrixCompletion.Foundations
import MatrixCompletion.SamplingIID

/-! # Projecting independent uniform draws from the replicated matrix -/

namespace MatrixCompletion.Leverage
open Finset Classical Sampling

/-- An ordered tuple has independently selectable preimages at each draw. -/
private theorem tuple_fiber_card {α β : Type} [Fintype α] [DecidableEq β]
    {k : ℕ} (p : α → β) (x : Fin k → β) :
    (univ.filter (fun f : Fin k → α => p ∘ f = x)).card =
      ∏ t, (univ.filter (fun y => p y = x t)).card := by
  let e : {f : Fin k → α // p ∘ f = x} ≃ ((t : Fin k) → {y // p y = x t}) :=
    { toFun := fun f t => ⟨f.val t, congrFun f.property t⟩
      invFun := fun g => ⟨fun t => (g t).val, funext fun t => (g t).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  exact prod_congr rfl fun t _ => Fintype.card_subtype _

/-- Group uniform ordered draws by their projections. Each projected
tuple has mass given by the product of its row and column fiber fractions. -/
theorem iid_pushforward {N M n m k : ℕ} (hN : 0 < N) (hM : 0 < M)
    (a : Fin N → Fin n) (b : Fin M → Fin m) (c : Fin n → ℕ) (d : Fin m → ℕ)
    (ca : ∀ i, (univ.filter (fun u => a u = i)).card = c i)
    (db : ∀ j, (univ.filter (fun v => b v = j)).card = d j)
    (E : Sample N M → Prop) (H : Sample n m → Prop)
    (lift : ∀ f : Fin k → Entry N M, E (univ.image f) →
      H (univ.image (Prod.map a b ∘ f))) :
    iidSuccess k E ≤ ∑ x : Fin k → Entry n m, if H (univ.image x) then
      ∏ t, (((c (x t).1:ℝ)/N)*((d (x t).2:ℝ)/M)) else 0 := by
  let p := Prod.map a b
  have fiber (z : Entry n m) :
      (univ.filter (fun y => p y = z)).card = c z.1 * d z.2 := by
    have eq : (univ.filter (fun y => p y = z)) =
        (univ.filter (fun u => a u = z.1)) ×ˢ (univ.filter (fun v => b v = z.2)) := by
      ext ⟨u,v⟩
      simp [p, Prod.ext_iff]
    rw [eq, card_product, ca, db]
  let D := (Fintype.card (Entry N M) : ℝ)^k
  have hD : 0 < D := by simp only [D, Entry, Fintype.card_prod, Fintype.card_fin]; positivity
  unfold iidSuccess
  rw [← Finset.sum_fiberwise univ (fun f : Fin k → Entry N M => p ∘ f), sum_div]
  apply sum_le_sum
  intro x _
  by_cases hx : H (univ.image x)
  · rw [if_pos hx]
    refine le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun f _ =>
      show (if E (univ.image f) then (1:ℝ) else 0) ≤ 1 by split <;> norm_num)) hD.le) ?_
    rw [sum_const, nsmul_eq_mul, mul_one, tuple_fiber_card]
    simp only [fiber, Nat.cast_prod, Nat.cast_mul, Entry, Fintype.card_prod,
      Fintype.card_fin, div_mul_div_comm, prod_div_distrib, prod_const, card_univ]
    exact le_rfl
  · rw [if_neg hx, sum_eq_zero, zero_div]
    intro f hf
    apply if_neg
    intro he
    have hf' : p ∘ f = x := (mem_filter.mp hf).2
    exact hx (hf' ▸ (show H (univ.image (p ∘ f)) from lift f he))

end MatrixCompletion.Leverage
