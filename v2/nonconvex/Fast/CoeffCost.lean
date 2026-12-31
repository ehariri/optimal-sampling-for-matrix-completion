import Fast.CoeffExpansion

/-!
# Products of local weights for a fixed shape

The root contributes one additional factor at arity q. Costs of the
component trees multiply, including at q = 0. This normalization lets
every deterministic atom of one shape use the same positive weight.
-/

open Finset
noncomputable section
namespace Fast.Coefficients

def cost (C α : ℝ) (s : Shape) : ℝ :=
  ∏ i : Fin s.degree, (C^(s.q i + 1) * ((s.q i).factorial : ℝ)^α)

theorem cost_nonneg {C : ℝ} (hC : 0 ≤ C) (α : ℝ) (s : Shape) :
    0 ≤ cost C α s :=
  prod_nonneg fun _ _ => by positivity

theorem cost_pos {C : ℝ} (hC : 0 < C) (α : ℝ) (s : Shape) :
    0 < cost C α s := by
  apply prod_pos
  intro i _
  have : 0 < ((s.q i).factorial : ℝ) := by exact_mod_cast (s.q i).factorial_pos
  positivity

theorem cost_list (C α : ℝ) (s : Shape) :
    cost C α s = (s.arities.map fun j => C^(j+1) * (j.factorial:ℝ)^α).prod := by
  change ∏ i, ((fun j : ℕ => C^(j+1) * (j.factorial:ℝ)^α) ∘ s.arities.get) i = _
  rw [← List.prod_ofFn, ← List.map_ofFn, List.ofFn_get]

@[simp] theorem cost_nil (C α : ℝ) : cost C α .nil = 1 := by
  rw [cost_list]; rfl

@[simp] theorem cost_leaf (C α : ℝ) : cost C α Shape.leaf = C := by
  simp [cost_list, Shape.leaf, Shape.arities, Shape.roots]

theorem cost_cons (C α : ℝ) (s t : Shape) :
    cost C α (.cons s t) =
      (C^(s.roots+1) * (s.roots.factorial:ℝ)^α) * cost C α s * cost C α t := by
  simp [cost_list, Shape.arities, mul_assoc]

theorem cost_append (C α : ℝ) (s t : Shape) :
    cost C α (s.append t) = cost C α s * cost C α t := by
  simp [cost_list, Shape.arities_append]

theorem cost_packList (C α : ℝ) (xs : List Shape) :
    cost C α (Shape.packList xs) = (xs.map (cost C α)).prod := by
  induction xs <;> simp_all [Shape.packList,cost_append]

theorem cost_pack {q : ℕ} (C α : ℝ) (w : Fin q → Shape) :
    cost C α (Shape.pack w) = ∏ i, cost C α (w i) := by
  rw [Shape.pack,cost_packList,List.map_ofFn,List.prod_ofFn]; rfl

theorem cost_node {q : ℕ} (C α : ℝ) {w : Fin q → Shape} (hw : ∀ i, (w i).roots = 1) :
    cost C α (Shape.node w) =
      (C^(q+1) * (q.factorial:ℝ)^α) * ∏ i, cost C α (w i) := by
  rw [Shape.node,cost_cons,Shape.pack_roots hw,cost_pack,cost_nil,mul_one]

theorem cost_frame (C α : ℝ) (ts : List TraceGraph.Tree) :
    cost C α (Shape.frame ts) = (ts.map fun t => cost C α (Shape.tree t)).prod := by
  rw [Shape.frame_eq_packList,cost_packList,List.map_map]; rfl

end Fast.Coefficients
