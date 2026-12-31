import MatrixCompletion.GridSmallRadius

/-! # Two independently varying stacks of rotations

Fix the first angle on the left to remove a common shift. The angles
on the right use the opposite orientation. Each observed entry thus
depends only on a sum of two integer levels.
-/

namespace MatrixCompletion.Nonadaptive.PlanarGrid
noncomputable section
open Finset Classical

variable {n m g h B : ℕ}

private def rot (a : ℝ) : Coord := (Real.cos a, Real.sin a)

private theorem unit (a : ℝ) : (rot a).1^2 + (rot a).2^2 = 1 := by
  rw [rot,add_comm]
  exact Real.sin_sq_add_cos_sq a

private theorem combine (a b : ℝ) (i j : Fin 2) :
    (∑ k, block (rot a) i k * block (rot (-b)) j k) =
      block (rot (a+b)) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [block,rot,Real.sin_add,Real.cos_add] <;> ring

private def angle (z : Fin B) := (z.val:ℝ) / (2*B:ℝ)

private theorem combine_inj {x y u v : Fin B}
    (eq : Real.sin (angle x + angle y) = Real.sin (angle u + angle v)) :
    x.val + y.val = u.val + v.val := by
  have bp : 0 < B := x.pos
  have denom : 0 < (2*B:ℝ) := by positivity
  have range (a b : Fin B) : angle a + angle b ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    have top : angle a + angle b ≤ 1 := by
      rw [angle,angle,← add_div,div_le_one denom]
      exact_mod_cast (show a.val + b.val ≤ 2*B by omega)
    exact ⟨le_trans (show -(Real.pi/2) ≤ 0 by linarith only [Real.two_le_pi]) (by unfold angle; positivity),
      top.trans (by linarith only [Real.two_le_pi])⟩
  have h := Real.strictMonoOn_sin.injOn (range x y) (range u v) eq
  simp only [angle,← add_div,div_left_inj' denom.ne'] at h
  exact_mod_cast h

private abbrev Angles (g h B : ℕ) := (Fin g → Fin B) × (Fin h → Fin B)

theorem angle_grid (fit : 2*(g+1) ≤ n) (fit' : 2*h ≤ m) (ph : 0 < h) :
    Grid n m 2 (g+h) := by
  intro B bp
  haveI : NeZero B := ⟨bp.ne'⟩
  let e := layout n (g+1) fit
  let f := layout m h fit'
  let x (u : Angles g h B) := Fin.cons (α := fun _ => Fin B) 0 u.1
  let U (u : Angles g h B) (i : Fin (g+1)) := rot (angle (x u i))
  let V (u : Angles g h B) (j : Fin h) := rot (-angle (u.2 j))
  let X (u : Angles g h B) := target e f (U u) (V u)
  have inj : Function.Injective X := by
    intro u v eq
    have key (a : Fin (g+1)) (b : Fin h) :
        (x u a).val + (u.2 b).val = (x v a).val + (v.2 b).val := by
      have H := congrFun (congrFun eq (e (.inl (a,0)))) (f (.inl (b,1)))
      simp only [X,entry,U,V,combine] at H
      exact combine_inj H
    have col : u.2 = v.2 := by
      funext b
      apply Fin.ext
      simpa only [x,Fin.cons_zero,Nat.add_left_cancel_iff] using key 0 b
    refine Prod.ext ?_ col
    funext a
    apply Fin.ext
    simpa only [x,Fin.cons_succ,col,Nat.add_right_cancel_iff] using key a.succ ⟨0,ph⟩
  refine ⟨(energies e,energies f),univ.image X,?_,?_,?_⟩
  · intro Y hY
    obtain ⟨u,_,rfl⟩ := mem_image.mp hY
    exact valid e f (by omega) ph one_pos one_pos (fun _ => unit _) (fun _ => unit _)
  · simp [card_image_of_injective _ inj,Angles,pow_add]
  refine readings bp e f U V ?_
  intro a b i j
  refine ⟨fun t => block (rot (t.val / (2*B:ℝ))) i j,fun u =>
    ⟨⟨(x u a).val + (u.2 b).val, by omega⟩,?_⟩⟩
  simp only [U,V,combine,angle,Nat.cast_add,add_div]

end
end MatrixCompletion.Nonadaptive.PlanarGrid
