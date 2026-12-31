import MatrixCompletion.CutFixed

/-! # Two fixed anchors for a class of planar frames

The sum of squared complex labels determines the two-column Gram matrix.
Two triangular anchor rows normalize it and give an invertible readout.
-/
namespace MatrixCompletion.Nonadaptive.Frontier
noncomputable section
open Finset Classical Leverage Minimax
variable {n m l : ℕ}

def vec (z : ℂ) : Fin 2 → ℝ := ![z.re,z.im]

def scalar (x y : Fin 2 → ℝ) := ∑ i, x i * y i

theorem scalar_comm (x y : Fin 2 → ℝ) : scalar x y = scalar y x := by
  simp [scalar,mul_comm]

theorem scalar_rotate (x y a : ℂ) (ha : ‖a‖ = 1) :
    scalar (vec (x*a)) (vec (y*a)) = scalar (vec x) (vec y) := by
  have h := Complex.normSq_eq_norm_sq a
  rw [ha,one_pow,Complex.normSq_apply] at h
  simp [scalar,Fin.sum_univ_two,vec,Complex.mul_re,Complex.mul_im]
  linear_combination (x.re*y.re+x.im*y.im)*h

def gram (x : Fin l → ℂ) : ℂ := ∑ i, x i ^ 2

private def scale (l : ℕ) : ℝ := 3*l+1
private def aa (l : ℕ) (z : ℂ) := scale l - (l+z.re)/2
private def cc (l : ℕ) (z : ℂ) := scale l - (l-z.re)/2
private def bb (z : ℂ) := -z.im/2
private def top (l : ℕ) (z : ℂ) := Real.sqrt (aa l z)
private def mid (l : ℕ) (z : ℂ) := bb z / top l z
private def bot (l : ℕ) (z : ℂ) := Real.sqrt (cc l z - mid l z ^ 2)

def anchors (l : ℕ) (z : ℂ) (i : Fin 2) : Fin 2 → ℝ :=
  if i = 0 then ![top l z,mid l z] else ![0,bot l z]

theorem gram_bound {x : Fin l → ℂ} (hx : ∀ i, ‖x i‖ = 1) : ‖gram x‖ ≤ l :=
  (norm_sum_le univ (fun i => x i ^ 2)).trans (by simp [norm_pow,hx])

private theorem positive {z : ℂ} (hz : ‖z‖ ≤ l) :
    0 < aa l z ∧ 0 < cc l z - mid l z ^ 2 := by
  have re := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have im := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
  have a : (l:ℝ) < aa l z := by unfold aa scale; linarith
  have c : (l:ℝ) < cc l z := by unfold cc scale; linarith
  have b : bb z ^ 2 ≤ (l:ℝ)^2 := by
    rw [sq_le_sq,abs_of_nonneg (Nat.cast_nonneg l (α:=ℝ))]
    exact abs_le.mpr (by unfold bb; constructor <;> linarith)
  have ap := (Nat.cast_nonneg l (α:=ℝ)).trans_lt a
  refine ⟨ap,sub_pos.mpr ?_⟩
  rw [mid,div_pow,top,Real.sq_sqrt ap.le,div_lt_iff₀ ap]
  exact b.trans_lt (by nlinarith [(Nat.cast_nonneg l (α:=ℝ))])

theorem anchor_recover {z x y : ℂ} (hz : ‖z‖ ≤ l)
    (h : ∀ i, scalar (vec x) (anchors l z i) = scalar (vec y) (anchors l z i)) : x = y := by
  have p := positive hz
  have a : top l z ≠ 0 := (Real.sqrt_pos.mpr p.1).ne'
  have b : bot l z ≠ 0 := (Real.sqrt_pos.mpr p.2).ne'
  have i := h 1
  simp [scalar,anchors,vec,Fin.sum_univ_two,b] at i
  have j := h 0
  simp [scalar,anchors,vec,Fin.sum_univ_two,a,i] at j
  exact Complex.ext j i

def layout (hn : 2 ≤ n) : Fin (n-2) ⊕ Fin 2 ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simp; omega)

def row (z : ℂ) (x : Fin l → ℂ) : Fin l ⊕ Fin 2 → Fin 2 → ℝ
  | .inl i => vec (x i)
  | .inr i => anchors l z i

private theorem full_gram {x : Fin l → ℂ} (hx : ∀ i, ‖x i‖ = 1) (i j : Fin 2) :
    (∑ a, row (gram x) x a i * row (gram x) x a j) =
      if i = j then scale l else 0 := by
  have re : (gram x).re = ∑ a, ((x a).re*(x a).re - (x a).im*(x a).im) := by
    simp [gram,pow_two,Complex.re_sum]
  have im : (gram x).im = ∑ a, ((x a).re*(x a).im + (x a).re*(x a).im) := by
    simp [gram,pow_two,Complex.im_sum,mul_comm]
  have unit : ∀ a, (x a).re*(x a).re + (x a).im*(x a).im = 1 := by
    intro a
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hx,one_pow]
  have mass := sum_congr (s₁:=univ) rfl (fun a _ => unit a)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at mass
  rw [sum_sub_distrib] at re
  rw [sum_add_distrib] at im
  have p := positive (gram_bound hx)
  have a : top l (gram x)^2 = aa l (gram x) := Real.sq_sqrt p.1.le
  have b : mid l (gram x)*top l (gram x) = bb (gram x) :=
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr p.1).ne'
  have c : bot l (gram x)^2 = cc l (gram x) - mid l (gram x)^2 := Real.sq_sqrt p.2.le
  unfold aa at a
  unfold bb at b
  unfold cc at c
  rw [Fintype.sum_sum_type,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [row,anchors,vec]
  · linarith only [a,re,mass]
  · linarith only [b,im]
  · simp_rw [mul_comm (x _).im (x _).re]
    linarith only [b,im]
  · linarith only [c,re,mass]

def raw (hn : 2 ≤ n) (z : ℂ) (x : Fin (n-2) → ℂ) : Mat n 2 :=
  fun i j => row z x ((layout hn).symm i) j

def energies (hn : 2 ≤ n) (z : ℂ) : Fin n → ℝ :=
  fun i => Sum.elim (fun _ => 1) (fun j => scalar (anchors (n-2) z j)
    (anchors (n-2) z j)) ((layout hn).symm i) / scale (n-2)

private theorem normalize (hn : 2 ≤ n) {x : Fin (n-2) → ℂ} (hx : ∀ i, ‖x i‖ = 1) :
    ∃ U : Mat n 2, ∃ c : ℝ, 0 < c ∧ U.transpose * U = 1 ∧
      (∀ i, ∑ k, (U i k)^2 = energies hn (gram x) i) ∧
      ∀ i j, U i j * c = raw hn (gram x) x i j := by
  let c := Real.sqrt (scale (n-2))
  have sp : 0 < scale (n-2) := by unfold scale; positivity
  have cp : 0 < c := Real.sqrt_pos.mpr sp
  have sq : c^2 = scale (n-2) := Real.sq_sqrt sp.le
  let U : Mat n 2 := fun i j => raw hn (gram x) x i j / c
  refine ⟨U,c,cp,?_,?_,fun i j => div_mul_cancel₀ _ cp.ne'⟩
  · ext i j
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, div_mul_div_comm,← sum_div,← pow_two,sq,raw]
    rw [(layout hn).symm.sum_comp (fun a => row (gram x) x a i * row (gram x) x a j),
      full_gram hx, Matrix.one_apply]
    split
    · exact div_self sp.ne'
    · exact zero_div _
  intro i
  simp only [U,div_pow,← sum_div,sq,raw,energies]
  congr 1
  cases (layout hn).symm i with
  | inr a => simp [row,scalar,pow_two]
  | inl a =>
    simp [row,vec,Fin.sum_univ_two,pow_two,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hx]

abbrev V (n m : ℕ) := Fin (n-2) ⊕ Fin (m-2)

def code (x : V n m → ℂ) : ℂ × ℂ := (gram (x ∘ Sum.inl), gram (x ∘ Sum.inr))

def profile (hn : 2 ≤ n) (hm : 2 ≤ m) (p : ℂ × ℂ) : Scores n m :=
  (energies hn p.1,energies hm p.2)

def model (hn : 2 ≤ n) (hm : 2 ≤ m) (p : ℂ × ℂ) (x : V n m → ℂ) : Mat n m :=
  raw hn p.1 (x ∘ Sum.inl) * (raw hm p.2 (x ∘ Sum.inr)).transpose

theorem valid (hn : 2 ≤ n) (hm : 2 ≤ m) {x : V n m → ℂ} (hx : ∀ i, ‖x i‖ = 1) :
    ∃ S : CompactSVD (model hn hm (code x) x) 2, scores S = profile hn hm (code x) := by
  obtain ⟨U,c,hc,gu,lu,eu⟩ := normalize hn (x:=x ∘ Sum.inl) (fun _ => hx _)
  obtain ⟨W,d,hd,gw,lw,ew⟩ := normalize hm (x:=x ∘ Sum.inr) (fun _ => hx _)
  have recn : model hn hm (code x) x =
      U * Matrix.diagonal (fun _ : Fin 2 => c*d) * W.transpose := by
    ext i j
    rw [model,Matrix.mul_apply,Matrix.mul_apply]
    simp only [code,Matrix.transpose_apply,Matrix.mul_diagonal]
    refine sum_congr rfl fun k _ => ?_
    rw [← eu,← ew]
    ring
  exact ⟨⟨U,W,_,gu,gw,fun _ => mul_pos hc hd,recn⟩, Prod.ext (funext lu) (funext lw)⟩

theorem recover (hn : 2 ≤ n) (hm : 2 ≤ m) {x y : V n m → ℂ} (hx : ∀ i, ‖x i‖ = 1)
    (h : model hn hm (code x) x = model hn hm (code x) y) : x = y := by
  funext a
  rcases a with i|j
  · apply anchor_recover (gram_bound (x:=x ∘ Sum.inr) (fun _ => hx _))
    intro b
    have e := congrFun (congrFun h (layout hn (.inl i))) (layout hm (.inr b))
    simpa [model,code,Matrix.mul_apply,raw,row,scalar] using e
  apply anchor_recover (gram_bound (x:=x ∘ Sum.inl) (fun _ => hx _))
  intro b
  rw [scalar_comm,scalar_comm (vec (y _))]
  have e := congrFun (congrFun h (layout hn (.inr b))) (layout hm (.inl j))
  simpa [model,code,Matrix.mul_apply,raw,row,scalar] using e

def node {α : Type} (e : Fin l → α) : Fin l ⊕ Fin 2 → Option α
  | .inl i => some (e i)
  | .inr _ => none

def left (hn : 2 ≤ n) (m : ℕ) (i : Fin n) : Option (V n m) :=
  node Sum.inl ((layout hn).symm i)

def right (n : ℕ) (hm : 2 ≤ m) (j : Fin m) : Option (V n m) :=
  node Sum.inr ((layout hm).symm j)

def factor {α : Type} (y : α → ℂ) (a : Option α) := Option.elim a 1 y

/-- Vertices joined by an observation must receive the same rotation.
The anchor vertices are all pinned to the identity. -/
theorem preserve (hn : 2 ≤ n) (hm : 2 ≤ m) (p : ℂ × ℂ) (x y : V n m → ℂ)
    (hy : ∀ a, ‖y a‖ = 1) (Ω : Sample n m)
    (same : ∀ e ∈ Ω, factor y (left hn m e.1) = factor y (right n hm e.2)) :
    sampleProj Ω (model hn hm p (x*y)) = sampleProj Ω (model hn hm p x) := by
  ext i j
  by_cases he : (i,j) ∈ Ω
  · simp only [sampleProj,if_pos he]
    obtain ⟨a,rfl⟩ := (layout hn).surjective i
    obtain ⟨b,rfl⟩ := (layout hm).surjective j
    have eq := same _ he
    simp only [left,right,Equiv.symm_apply_apply] at eq
    change scalar (row p.1 ((x*y) ∘ Sum.inl) ((layout hn).symm (layout hn a)))
      (row p.2 ((x*y) ∘ Sum.inr) ((layout hm).symm (layout hm b))) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    simp only [model,Matrix.mul_apply,Matrix.transpose_apply,raw,Equiv.symm_apply_apply]
    rcases a with a|a <;> rcases b with b|b <;>
      simp only [node,factor,Option.elim,Function.comp_apply,row,Pi.mul_apply] at *
    · rw [eq]
      exact scalar_rotate _ _ _ (hy _)
    · rw [eq,mul_one]
      rfl
    · rw [← eq,mul_one]
      rfl
    · rfl
  simp [sampleProj,he]

end
end MatrixCompletion.Nonadaptive.Frontier
