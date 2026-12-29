import MatrixCompletion.HigherDetUpperGraph

/-! # A second coordinate from rank-two scores and one observed column -/
namespace MatrixCompletion.Nonadaptive.HigherDet
noncomputable section
open Finset Classical Leverage
variable {n m : ℕ}

def minor (X : Mat n m) (i : Fin n) (j : Fin m) (k : Fin n) (l : Fin m) :=
  X i j * X k l - X i l * X k j

def wedge (U : Mat n 2) (i k : Fin n) := U i 0 * U k 1 - U i 1 * U k 0

theorem entries {X : Mat n m} (P : CompactSVD X 2) (i : Fin n) (j : Fin m) :
    X i j = P.U i 0 * P.σ 0 * P.V j 0 + P.U i 1 * P.σ 1 * P.V j 1 := by
  conv_lhs => rw [P.reconstruct]
  simp [Matrix.mul_apply,Fin.sum_univ_two]

theorem minor_eq {X : Mat n m} (P : CompactSVD X 2) (i : Fin n) (j : Fin m)
    (k : Fin n) (l : Fin m) :
    minor X i j k l = P.σ 0 * P.σ 1 * wedge P.U i k * wedge P.V j l := by
  simp only [minor,wedge,entries P]
  ring

theorem cross_eq {X : Mat n m} (P : CompactSVD X 2) (i a k : Fin n) (j b l : Fin m) :
    minor X i j a b * X k l =
      X k j * X a b * X i l - X k j * X i b * X a l
       - X k b * X a j * X i l + X k b * X i j * X a l := by
  simp only [minor,entries P]
  ring

private theorem energy_norm (U : Mat n 2) (gram : U.transpose * U = 1) (c d : ℝ) :
    ∑ i, (U i 0 * c + U i 1 * d)^2 = c^2+d^2 := by
  have g (a b : Fin 2) : ∑ i, U i a * U i b = if a = b then (1:ℝ) else 0 := by
    simpa [Matrix.mul_apply,Matrix.one_apply] using congrFun (congrFun gram a) b
  calc
    _ = ∑ i, (U i 0 * U i 0 * c^2 + U i 1 * U i 1 * d^2 +
        U i 0 * U i 1 * (2*c*d)) := sum_congr rfl (fun i _ => by ring)
    _ = _ := by simp [sum_add_distrib,← sum_mul,g]

def coord (X : Mat n m) (j : Fin m) (x : Fin n → ℝ) (k a : Fin n) :=
  X k j * x a - x k * X a j

structure Axis (X : Mat n m) (u : Fin n → ℝ) (i a : Fin n) (j b : Fin m)
    (x : Fin n → ℝ) : Prop where
  sq : ∀ k, X k j ^ 2 + x k ^ 2 = u k * ∑ w, X w j ^ 2
  nz : coord X j x i a ≠ 0
  interp : ∀ k, coord X j x i a * X k b =
    coord X j x k a * X i b + coord X j x i k * X a b

theorem axis_exists (X : Mat n m) (U : Mat n 2) (gram : U.transpose * U = 1)
    (f g : Fin m → ℝ) (rep : ∀ i j, X i j = U i 0 * f j + U i 1 * g j)
    (i a : Fin n) (j b : Fin m) (nz : minor X i j a b ≠ 0) :
    ∃ x, Axis X (lev U) i a j b x := by
  let x (k) := U k 1 * f j - U k 0 * g j
  have det (k l) : coord X j x k l = wedge U k l * ((f j)^2+(g j)^2) := by
    simp only [coord,x,wedge,rep]; ring
  refine ⟨x,?_,?_,?_⟩
  · intro k
    simp only [lev,Fin.sum_univ_two,x,rep,energy_norm U gram]
    ring
  · rw [det]
    have eq : minor X i j a b = wedge U i a * (f j * g b - g j * f b) := by
      simp only [minor,wedge,rep]; ring
    rw [eq] at nz
    apply mul_ne_zero (left_ne_zero_of_mul nz)
    intro zero
    have zf : f j = 0 := by nlinarith [sq_nonneg (g j)]
    have zg : g j = 0 := by nlinarith [sq_nonneg (f j)]
    simp [zf,zg] at nz
  · intro k
    simp only [det,wedge,rep]
    ring


theorem wedge_mass (U : Mat n 2) (gram : U.transpose * U = 1)
    (i : Fin n) (pos : 0 < lev U i) :
    1 ≤ ∑ k ∈ univ.filter (fun k => wedge U i k ≠ 0), lev U k := by
  have eq : ∑ k, (wedge U i k)^2 = lev U i := by
    calc
      _ = ∑ k, (U k 0 * (-U i 1) + U k 1 * U i 0)^2 :=
        sum_congr rfl (fun k _ => by unfold wedge; ring)
      _ = _ := by rw [energy_norm U gram,lev,Fin.sum_univ_two]; ring
  apply le_of_mul_le_mul_left _ pos
  simp only [mul_one,mul_sum,sum_filter]
  conv_lhs => rw [← eq]
  refine sum_le_sum fun k _ => ?_
  by_cases h : wedge U i k = 0
  · simp [h]
  rw [if_pos h]
  simp only [lev,Fin.sum_univ_two,wedge]
  nlinarith only [sq_nonneg (U i 0 * U k 0 + U i 1 * U k 1)]

theorem axis_agree {X Y : Mat n m} {u : Fin n → ℝ} {i a k : Fin n} {j b : Fin m}
    {x y : Fin n → ℝ} (hx : Axis X u i a j b x) (hy : Axis Y u i a j b y)
    (col : ∀ l, X l j = Y l j) (hit : X i b = Y i b) (anchor : X a b = Y a b)
    (si : (0 ≤ x i) ↔ (0 ≤ y i)) (sa : (0 ≤ x a) ↔ (0 ≤ y a))
    (sk : (0 ≤ x k) ↔ (0 ≤ y k)) : X k b = Y k b := by
  have signs (l) (e : (0 ≤ x l) ↔ (0 ≤ y l)) : x l = y l := by
    have p := hx.sq l
    simp only [col] at p
    have q : x l ^ 2 = y l ^ 2 := by linarith only [p,hy.sq l]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with t|t
    · exact t
    by_cases h : 0 ≤ x l
    · linarith only [t,h,e.mp h]
    · have h' := mt e.mpr h
      linarith only [t,h,h']
  have h := hx.interp k
  simp only [coord,col,signs i si,signs a sa,signs k sk,hit,anchor] at h
  apply mul_left_cancel₀ hy.nz
  exact h.trans (hy.interp k).symm

theorem make_axes {X : Mat n m} (P : CompactSVD X 2)
    (i a : Fin n) (j b : Fin m) (nz : minor X i j a b ≠ 0) :
    (∃ x, Axis X (lev P.U) i a j b x) ∧ (∃ y, Axis X.transpose (lev P.V) j b i a y) := by
  constructor
  · apply axis_exists X P.U P.orthU (fun l => P.σ 0 * P.V l 0)
      (fun l => P.σ 1 * P.V l 1) _ i a j b nz
    intro k l
    rw [entries P]; ring
  · refine axis_exists X.transpose P.V P.orthV (fun k => P.σ 0 * P.U k 0)
      (fun k => P.σ 1 * P.U k 1) ?_ j b i a ?_
    · intro l k
      rw [Matrix.transpose_apply,entries P]; ring
    simpa [minor,mul_comm] using nz

end
end MatrixCompletion.Nonadaptive.HigherDet
