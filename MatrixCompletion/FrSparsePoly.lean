import MatrixCompletion.BorEnumKer
import MatrixCompletion.BorEnumPoly

/-! # Sparse column charts with quadratic observation equations

A support pattern fixes all absent entries and the first nonzero coordinate
of each column. The free arrays are the column basis and the coordinates
of the target in this basis. Keeping all regular solutions suffices.
-/

namespace MatrixCompletion.Nonadaptive.FrSparse
noncomputable section
open Finset Classical Leverage Module SampleReuse Minimax
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r : ℕ}

abbrev Ix (n m r : ℕ) := Entry n r ⊕ Entry r m
abbrev EqIx (n m r : ℕ) := Entry n r ⊕ Entry n m
abbrev Pattern (n r : ℕ) := Fin r → Finset (Fin n)

def left (z : Ix n m r → ℝ) : Mat n r := fun i j => z (.inl (i,j))
def right (z : Ix n m r → ℝ) : Mat r m := fun i j => z (.inr (i,j))
def pair (C : Mat n r) (Y : Mat r m) : Ix n m r → ℝ :=
  Sum.elim (fun e => C e.1 e.2) (fun e => Y e.1 e.2)

def eqns (a : Pattern n r) (Ω : Sample n m) (z : Ix n m r → ℝ) :
    EqIx n m r → ℝ :=
  Sum.elim (fun e => if e.1 ∉ a e.2 ∨ IsLeast (↑(a e.2) : Set (Fin n)) e.1 then
      left z e.1 e.2 else 0)
    (fun e => sampleProj Ω (left z * right z) e.1 e.2)

def rhs (a : Pattern n r) (X : Mat n m) : EqIx n m r → ℝ :=
  Sum.elim (fun e => if IsLeast (↑(a e.2) : Set (Fin n)) e.1 then 1 else 0)
    (fun e => X e.1 e.2)

open private BorCoord.Degree BorCoord.Degree.product BorCoord.coord
  BorCoord.Degree.raise BorCoord.Degree.zero from MatrixCompletion.BorEnumSystem in
private theorem quadratic (a : Pattern n r) (Ω : Sample n m) (j : EqIx n m r) :
    ∃ p : MvPolynomial (Ix n m r) ℝ, p.totalDegree < 3 ∧
      ∀ z, eqns a Ω z j = MvPolynomial.eval z p := by
  suffices BorCoord.Degree 2 (fun z => eqns a Ω z j) by
    obtain ⟨p,hp,e⟩ := this
    exact ⟨p,Nat.lt_succ_of_le hp,e⟩
  rcases j with e|e
  · simp only [eqns,Sum.elim_inl]
    split
    · exact BorCoord.Degree.raise (BorCoord.coord (ι:=Ix n m r) (.inl e)) (by decide)
    exact BorCoord.Degree.zero _
  simp only [eqns,Sum.elim_inr,sampleProj]
  split
  · exact BorCoord.Degree.product (k:=1) (d:=1) (X:=left) (Y:=right)
      (fun i j => BorCoord.coord (ι:=Ix n m r) (.inl (i,j))) (fun i j => BorCoord.coord (ι:=Ix n m r) (.inr (i,j))) _ _
  exact BorCoord.Degree.zero _

def poly (a : Pattern n r) (Ω : Sample n m) :
    BorPolynomialChart n m (Ix n m r) (EqIx n m r) where
  value z := left z * right z
  value_cont := by
    have l : Continuous (left (n:=n) (m:=m) (r:=r)) :=
      continuous_matrix fun i j => continuous_apply (Sum.inl (i,j) : Ix n m r)
    have u : Continuous (right (n:=n) (m:=m) (r:=r)) :=
      continuous_matrix fun i j => continuous_apply (Sum.inr (i,j) : Ix n m r)
    exact l.matrix_mul u
  system := eqns a Ω
  cubic e := by
    obtain ⟨p,hp,ep⟩ := quadratic a Ω e
    exact ⟨p,hp.trans (by decide),ep⟩
  data := rhs a
  data_cont := by
    apply continuous_pi
    rintro (e|e)
    · exact continuous_const
    exact continuous_id.matrix_elem e.1 e.2

private theorem shifted (a : Pattern n r) (Ω : Sample n m) (Y : Mat n m) (j : EqIx n m r) :
    ∃ p : MvPolynomial (Ix n m r) ℝ, p.totalDegree < 3 ∧
      ∀ z, ((poly a Ω).system z - (poly a Ω).data Y) j = MvPolynomial.eval z p := by
  obtain ⟨p,hp,eq⟩ := quadratic a Ω j
  refine ⟨p - MvPolynomial.C ((poly a Ω).data Y j), ?_, fun z => ?_⟩
  · exact (MvPolynomial.totalDegree_sub _ _).trans_lt
      (max_lt hp (by rw [MvPolynomial.totalDegree_C]; decide))
  · simp [poly,eq]

private theorem poly_card (a : Pattern n r) (Ω : Sample n m)
    (Y : Mat n m) (F : Finset (Mat n m)) (mem : ∀ X ∈ F, (Y,X) ∈ (poly a Ω).pairs) :
    F.card ≤ 3^Fintype.card (Ix n m r) := by
  have lifts (X) (hx : X ∈ F) :
      ∃ z, (poly a Ω).value z = X ∧ (poly a Ω).system z = (poly a Ω).data Y ∧ Function.Injective (fderiv ℝ (poly a Ω).system z) :=
    mem X hx
  choose! u val zero reg using lifts
  have inj : Set.InjOn u (F : Set (Mat n m)) := by
    intro X hX Z hZ eq
    exact (val X hX).symm.trans ((congrArg (poly a Ω).value eq).trans (val Z hZ))
  rw [← card_image_of_injOn inj]
  refine bor_poly_card (by norm_num : 0 < 3) (fun z => (poly a Ω).system z - (poly a Ω).data Y)
    (shifted a Ω Y) _ ?_ ?_
  · intro z hz
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hz
    exact sub_eq_zero.mpr (zero X hX)
  · intro z hz
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hz
    exact ⟨_,((poly a Ω).smooth.hasStrictFDerivAt le_rfl).sub_const _,reg X hX⟩

private theorem union_card (r : ℕ) (Ω : Sample n m)
    (Y : Mat n m) (F : Finset (Mat n m))
    (mem : ∀ X ∈ F, (Y,X) ∈ ⋃ a : Pattern n r, (poly a Ω).pairs) :
    F.card ≤ Fintype.card (Pattern n r) * 3^Fintype.card (Ix n m r) := by
  let piece (a : Pattern n r) := F.filter fun X => (Y,X) ∈ (poly a Ω).pairs
  have cover : F ⊆ univ.biUnion piece := by
    intro X hX
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (mem X hX)
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hX,ha⟩⟩
  refine ((card_le_card cover).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _a : Pattern n r, 3^Fintype.card (Ix n m r) :=
      sum_le_sum fun a _ => poly_card a Ω Y _ (fun _ h => (mem_filter.mp h).2)
    _ = _ := by simp


def slots (n m r : ℕ) := Fintype.card (Pattern n r) * 3^Fintype.card (Ix n m r)

theorem slots_size (r : ℕ) (hmn : m ≤ n) :
    0 < slots n m r ∧ (slots n m r:ℝ) ≤ Real.exp (3*(r*(n:ℝ))) := by
  have count : Fintype.card (Pattern n r) = 2^(r*n) := by
    simp [Pattern,← pow_mul,mul_comm]
  have vars : Fintype.card (Ix n m r) ≤ 2*(r*n) := by
    simp only [Ix,Entry,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rw [mul_comm n r,two_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hmn) _
  unfold slots
  rw [count]
  refine ⟨by positivity,?_⟩
  push_cast
  have big : (18:ℝ) ≤ Real.exp 3 := by
    rw [show (3:ℝ) = 1+1+1 by norm_num,Real.exp_add, Real.exp_add]
    have t : (2.7:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    exact (show (18:ℝ) ≤ 2.7*2.7*2.7 by norm_num).trans
      (mul_le_mul (mul_self_le_mul_self (by norm_num) t) t (by norm_num) (by positivity))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) vars)
    (by positivity)).trans ?_
  rw [pow_mul (3:ℝ) 2,← mul_pow,show (2:ℝ)*3^2 = 18 by norm_num]
  refine (pow_le_pow_left₀ (by norm_num) big (r*n)).trans_eq ?_
  rw [← Real.exp_nat_mul,Nat.cast_mul,mul_comm]

theorem enumerate (r : ℕ) (Ω : Sample n m) :
    ∃ L : Fin (slots n m r) → Mat n m → Mat n m, (∀ i, Measurable (L i)) ∧
      ∀ Y X : Mat n m, (∃ a : Pattern n r, (Y,X) ∈ (poly a Ω).pairs) →
        ∃ i, L i Y = X := by
  obtain ⟨L,meas,cover⟩ := bor_enumerate (⋃ a : Pattern n r, (poly a Ω).pairs)
    (isSigmaCompact_iUnion _ fun a => (poly a Ω).sigma) (union_card r Ω)
  exact ⟨L,meas,fun Y X mem => cover Y X (Set.mem_iUnion.mpr mem)⟩

end
end MatrixCompletion.Nonadaptive.FrSparse
