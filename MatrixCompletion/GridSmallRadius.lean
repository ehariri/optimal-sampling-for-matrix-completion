import MatrixCompletion.GridSmallFrame

/-! # One free radius, with one further choice per row pair -/

namespace MatrixCompletion.Nonadaptive.PlanarGrid
noncomputable section
open Finset Classical Leverage

def Grid (n m r t : ℕ) : Prop :=
  ∀ B : ℕ, 0 < B → ∃ z : Scores n m, ∃ F : Finset (Mat n m),
    InProfile r z F ∧ B^t ≤ F.card ∧
      ∀ e : Entry n m, (F.image (fun X => X e.1 e.2)).card ≤ 2*B

private theorem right_unit (x : Coord) (i j : Fin 2) :
    (∑ k, block x i k * block (1,0) j k) = block x i j := by
  fin_cases i <;> fin_cases j <;> simp [block]

private abbrev Radii (g B : ℕ) := Fin B × (Fin g → Fin B)

variable {g B : ℕ}

private def extra (u : Radii g B) (a : Fin g) := B + u.1.val - (u.2 a).val

private def pair (u : Radii g B) (a : Fin g) : Coord :=
  (Real.sqrt (u.2 a).val, Real.sqrt (extra u a))

private theorem radius (u : Radii g B) : Circle (pair u) (B + (u.1.val:ℝ)) := by
  intro a
  have eq : (u.2 a).val + extra u a = B + u.1.val := by unfold extra; omega
  simp only [pair,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact_mod_cast eq

private theorem recover (pg : 0 < g) {u v : Radii g B} (eq : pair u = pair v) : u = v := by
  have es := radius u ⟨0,pg⟩
  rw [eq,radius v] at es
  refine Prod.ext (Fin.ext (Nat.cast_injective (R := ℝ) (add_left_cancel es.symm))) ?_
  funext a
  have key := congrArg (fun f : Fin g → Coord => (f a).1^2) eq
  simp only [pair,Real.sq_sqrt (Nat.cast_nonneg _),Nat.cast_inj] at key
  exact Fin.ext key

theorem radius_grid {n m : ℕ} (hm : 2 ≤ m) (pg : 0 < g) (fit : 2*g ≤ n) :
    Grid n m 2 (g+1) := by
  intro B bp
  let e := layout n g fit
  let f := layout m 1 hm
  let y : Fin 1 → Coord := fun _ => (1,0)
  let X (u : Radii g B) := target e f (pair u) y
  have inj : Function.Injective X := by
    intro u v eq
    apply recover pg
    funext a
    have same (j : Fin 2) : block (pair u a) 0 j = block (pair v a) 0 j := by
      have h := congrFun (congrFun eq (e (.inl (a,0)))) (f (.inl (0,j)))
      simpa only [X,y,entry,right_unit] using h
    exact Prod.ext (same 0) (same 1)
  refine ⟨(energies e,energies f),univ.image X,?_,?_,?_⟩
  · intro Y h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact valid e f pg one_pos (by positivity : 0 < B+(u.1.val:ℝ)) one_pos
      (radius u) (by intro a; norm_num [y])
  · simp [card_image_of_injective _ inj,Radii,pow_succ,mul_comm]
  refine readings bp e f pair (fun _ => y) ?_
  intro a b i j
  simp only [y,right_unit]
  by_cases h : i = j
  · refine ⟨fun p => Real.sqrt p.val,fun u => ⟨⟨(u.2 a).val,by omega⟩,?_⟩⟩
    simp [h,block,pair]
  refine ⟨fun p => if i = 0 then Real.sqrt p.val else -Real.sqrt p.val,
    fun u => ⟨⟨extra u a,by unfold extra; omega⟩,?_⟩⟩
  simp [h,block,pair]

end
end MatrixCompletion.Nonadaptive.PlanarGrid
