import MatrixCompletion.FourUnbalanced

/-! # Twelve flat planes with signed duplicate rows -/

namespace MatrixCompletion.Nonadaptive.Four.Duplicate
noncomputable section
open Classical Finset Leverage Projective

abbrev Label := Fin 3 × Bool × Bool
abbrev Grid := Entry 2 2 → ℝ

def signOf (b : Bool) : ℝ := if b then -1 else 1

theorem sign_sq (b : Bool) : signOf b * signOf b = 1 := by
  cases b <;> norm_num [signOf]

theorem sign_ne (b : Bool) : signOf b ≠ 0 :=
  left_ne_zero_of_mul ((sign_sq _).trans_ne one_ne_zero)

theorem sign_inj : Function.Injective signOf := by
  intro a b h
  cases a <;> cases b <;> first | rfl | norm_num [signOf] at h

def order (t : Fin 3) := Equiv.swap (2:Fin 4) t.succ
def row (t : Fin 3) (i : Fin 4) := (![0,1,0,1] : Fin 4 → Fin 2) ((order t).symm i)
def flip (p : Label) (i : Fin 4) := ![false,false,p.2.1,p.2.2] ((order p.1).symm i)

def make (p : Label) (d : Grid) : Mat 4 2 :=
  Matrix.of fun i j => signOf (flip p i) * d (row p.1 i,j)

theorem first (p : Label) (d : Grid) (j) : make p d 0 j = d (0,j) := by
  have h : (order p.1).symm 0 = 0 := by
    simp [order,Equiv.swap_apply_def,Ne.symm p.1.succ_ne_zero]
  simp [make,flip,row,h,signOf]

theorem second (p : Label) (d : Grid) (j) : make p d (order p.1 1) j = d (1,j) := by
  simp [make,flip,row,signOf]

theorem third (p : Label) (d : Grid) (j) : make p d p.1.succ j = signOf p.2.1 * d (0,j) := by
  have h : (order p.1).symm p.1.succ = 2 := by simp [order]
  simp [make,flip,row,h]

theorem fourth (p : Label) (d : Grid) (j) :
    make p d (order p.1 3) j = signOf p.2.2 * d (1,j) := by
  simp [make,flip,row, show (3:Fin 4) = Fin.succ (2:Fin 3) by rfl]

def valid (d : Grid) : Prop := d (0,0) * d (1,1) ≠ d (0,1) * d (1,0)

private theorem same_partner {p q : Label} {d e : Grid} (he : valid e)
    (h : make p d = make q e) : p.1 = q.1 := by
  by_contra ne
  have key : row q.1 p.1.succ = 1 := by
    have all : ∀ a b : Fin 3, a ≠ b → row b a.succ = 1 := by decide
    exact all p.1 q.1 ne
  have f (j) : d (0,j) = e (0,j) := (first _ _ _).symm.trans
    ((congrFun (congrFun h 0) j).trans (first ..))
  have g (j) : signOf p.2.1 * e (0,j) = signOf (flip q p.1.succ) * e (1,j) := by
    rw [← f,← third p d,h,make,Matrix.of_apply,key]
  apply he
  apply mul_left_cancel₀ (sign_ne p.2.1)
  rw [←mul_assoc,←mul_assoc,g,g]
  ring

theorem make_inj {p q : Label} {d e : Grid} (he : valid e)
    (nz : ∀ a, e a ≠ 0) (h : make p d = make q e) : p = q ∧ d = e := by
  have t := same_partner he h
  have de : d = e := by
    funext a
    obtain ⟨i,j⟩ := a
    fin_cases i
    · exact (first p d j).symm.trans (by rw [h,first]; rfl)
    · exact (second p d j).symm.trans (by rw [h,t,second]; rfl)
  subst d
  refine ⟨Prod.ext t (Prod.ext ?_ ?_),rfl⟩
  · apply sign_inj
    apply mul_right_cancel₀ (nz (0,0))
    rw [← third p e,h,t,third]
  · apply sign_inj
    apply mul_right_cancel₀ (nz (1,0))
    rw [← fourth p e,h,t,fourth]

private def base (p : Label) : Mat 4 2 := Matrix.of fun i j =>
  if row p.1 i = j then signOf (flip p i) / Real.sqrt 2 else 0

private theorem ort (p : Label) : (base p).transpose * base p = 1 := by
  have sq (b : Bool) : signOf b / Real.sqrt 2 * (signOf b / Real.sqrt 2) = 1/2 := by
    rw [div_mul_div_comm,sign_sq,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (order p.1)]
  fin_cases i <;> fin_cases j <;>
    norm_num [base,row,flip,Fin.sum_univ_succ,show (2:Fin 3).succ = 3 by rfl,sq,Matrix.one_apply]

private theorem energy (p : Label) (i) : lev (base p) i = (2:ℝ)/4 := by
  have sq (b : Bool) : (signOf b / Real.sqrt 2)^2 = 1/2 := by
    rw [pow_two,div_mul_div_comm,sign_sq,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [lev,base,Matrix.of_apply,Fin.sum_univ_two]
  generalize row p.1 i = j
  fin_cases j <;> norm_num [sq]

theorem good (p : Label) (d : Grid) (hd : valid d) :
    ∃ S : CompactSVD (make p d) 2, scores S = flat 4 2 2 := by
  let D : Mat 2 2 := Matrix.of fun i j => Real.sqrt 2 * d (i,j)
  have sn : Real.sqrt 2 ≠ 0 := by positivity
  have unit : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_two,isUnit_iff_ne_zero]
    simp only [D,Matrix.of_apply]
    rw [mul_mul_mul_comm,mul_mul_mul_comm (Real.sqrt 2) (d (0,1)),←mul_sub]
    exact mul_ne_zero (mul_ne_zero sn sn) (sub_ne_zero.mpr hd)
  have eq : make p d = base p * D := by
    ext i j
    simp only [make,Matrix.of_apply,Matrix.mul_apply,base,D,ite_mul,zero_mul,sum_ite_eq,
      mem_univ,if_true,←mul_assoc,div_mul_cancel₀ _ sn]
  rw [eq]
  simpa [funext (energy p),flat] using full_scores (ort p) unit

end
end MatrixCompletion.Nonadaptive.Four.Duplicate
