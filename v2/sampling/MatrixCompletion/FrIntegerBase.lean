import MatrixCompletion.FrProjectBase

/-! # Encoding flat four-row integer matrices by Gaussian integers

A fixed pairing of the rows encodes each column by a Gaussian integer
and its rotated image. Both columns see the same rotation.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage

/-- Every entry is an integer in the closed interval [-M,M]. -/
def FrIntegerBox (M : ℕ) (X : Mat 4 2) : Prop :=
  ∀ i j, ∃ z : ℤ, X i j = (z:ℝ) ∧ |z| ≤ (M:ℤ)

namespace IntegerBox

local notation "ℤ[i]" => GaussianInt
abbrev Code := ℤ[i] × ℤ[i] × ℤ[i] × ℤ[i]
abbrev Perm := Equiv.Perm (Fin 4)

def chart (R : Perm) (X : Mat 4 2) : Prop :=
  ∃ u v : ℝ, u^2 + v^2 = 1 ∧ ∀ j : Fin 2,
    X (R 2) j = u * X (R 0) j - v * X (R 1) j ∧
    X (R 3) j = v * X (R 0) j + u * X (R 1) j

def pair (X : Mat 4 2) (i j : Fin 4) (l : Fin 2) : ℤ[i] :=
  ⟨⌊X i l⌋,⌊X j l⌋⟩

def code (R : Perm) (X : Mat 4 2) : Code :=
  (pair X (R 0) (R 1) 0, pair X (R 0) (R 1) 1,
    pair X (R 2) (R 3) 0, pair X (R 2) (R 3) 1)

variable {M : ℕ} {X Y : Mat 4 2}

private theorem pair_val (box : FrIntegerBox M X) (i j : Fin 4) (l : Fin 2) :
    (pair X i j l : ℂ) = ⟨X i l,X j l⟩ := by
  obtain ⟨a,ea,_⟩ := box i l
  obtain ⟨b,eb,_⟩ := box j l
  simp [GaussianInt.toComplex_def₂,pair,ea,eb]

private theorem pair_norm (box : FrIntegerBox M X) (i j : Fin 4) (l : Fin 2) :
    Zsqrtd.norm (pair X i j l) ≤ 2*(M:ℤ)^2 := by
  have bound (a : Fin 4) : ⌊X a l⌋^2 ≤ (M:ℤ)^2 := by
    obtain ⟨z,eq,le⟩ := box a l
    rw [eq,Int.floor_intCast]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) le 2
  simp only [pair,Zsqrtd.norm]
  linarith only [bound i,bound j]

private theorem pair_eq (box : FrIntegerBox M X) (box' : FrIntegerBox M Y)
    {i j : Fin 4} {l : Fin 2} (h : pair X i j l = pair Y i j l) :
    X i l = Y i l ∧ X j l = Y j l := by
  have e : (pair X i j l : ℂ) = pair Y i j l := congrArg GaussianInt.toComplex h
  rw [pair_val box,pair_val box'] at e
  exact ⟨congrArg Complex.re e,congrArg Complex.im e⟩

theorem code_injective (R : Perm) (box : FrIntegerBox M X) (box' : FrIntegerBox M Y)
    (h : code R X = code R Y) : X = Y := by
  simp only [code,Prod.mk.injEq] at h
  obtain ⟨a,b⟩ := pair_eq box box' h.1
  obtain ⟨c,d⟩ := pair_eq box box' h.2.1
  obtain ⟨e,f⟩ := pair_eq box box' h.2.2.1
  obtain ⟨g,k⟩ := pair_eq box box' h.2.2.2
  ext i j
  obtain ⟨l,rfl⟩ := R.surjective i
  fin_cases l <;> fin_cases j <;> assumption

def valid (M : ℕ) (x : Code) : Prop :=
  x.1 ≠ 0 ∧ x.2.2.1 * x.2.1 = x.2.2.2 * x.1 ∧
    Zsqrtd.norm x.2.2.1 = Zsqrtd.norm x.1 ∧
    Zsqrtd.norm x.1 ≤ 2*(M:ℤ)^2 ∧ Zsqrtd.norm x.2.1 ≤ 2*(M:ℤ)^2

theorem code_valid (R : Perm) (box : FrIntegerBox M X)
    (S : CompactSVD X 2) (ch : chart R X) : valid M (code R X) := by
  obtain ⟨u,v,uv,rot⟩ := ch
  let a := (⟨u,v⟩ : ℂ)
  let z := pair X (R 0) (R 1)
  let w := pair X (R 2) (R 3)
  have unit : Complex.normSq a = 1 := by
    change u*u + v*v = 1
    linarith only [uv]
  have eq (j : Fin 2) : (w j : ℂ) = a * (z j : ℂ) := by
    unfold w z
    rw [pair_val box,pair_val box]
    apply Complex.ext
    · exact (rot j).1
    · change X (R 3) j = u * X (R 1) j + v * X (R 0) j
      rw [add_comm]
      exact (rot j).2
  refine ⟨?_,?_,?_,pair_norm box _ _ _,pair_norm box _ _ _⟩
  · intro bad
    have hz : (z 0 : ℂ) = 0 := GaussianInt.toComplex_eq_zero.mpr bad
    have hw : (w 0 : ℂ) = 0 := by rw [eq,hz,mul_zero]
    unfold z at hz
    unfold w at hw
    rw [pair_val box] at hz hw
    obtain ⟨i,nonzero⟩ := Projective.col_nonzero S 0
    obtain ⟨l,rfl⟩ := R.surjective i
    apply nonzero
    fin_cases l
    · exact congrArg Complex.re hz
    · exact congrArg Complex.im hz
    · exact congrArg Complex.re hw
    · exact congrArg Complex.im hw
  · change w 0 * z 1 = w 1 * z 0
    apply GaussianInt.toComplex_inj.mp
    rw [GaussianInt.toComplex_mul,GaussianInt.toComplex_mul,eq,eq]
    ring
  · change Zsqrtd.norm (w 0) = Zsqrtd.norm (z 0)
    apply (Int.cast_injective (α:=ℝ))
    rw [GaussianInt.intCast_real_norm,GaussianInt.intCast_real_norm,eq,map_mul,unit,one_mul]

theorem count {C : ℕ} (F : Finset (Mat 4 2))
    (box : ∀ X ∈ F, FrIntegerBox M X)
    (rot : ∀ X ∈ F, ∃ R : Perm, chart R X ∧ Nonempty (CompactSVD X 2))
    (bound : ∀ S : Finset Code, (∀ x ∈ S, valid M x) → S.card ≤ C) :
    F.card ≤ 24*C := by
  let T (R : Perm) := F.filter fun X => chart R X
  have part (R : Perm) : (T R).card ≤ C := by
    have inj : Set.InjOn (code R) (T R : Set (Mat 4 2)) := fun X hX Y hY eq =>
      code_injective R (box X (mem_filter.mp hX).1) (box Y (mem_filter.mp hY).1) eq
    rw [← card_image_of_injOn inj]
    apply bound
    intro x hx
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hx
    obtain ⟨mem,ch⟩ := mem_filter.mp hX
    obtain ⟨_,_,⟨S⟩⟩ := rot X mem
    exact code_valid R (box X mem) S ch
  have cover : F ⊆ univ.biUnion T := by
    intro X hX
    obtain ⟨R,ch,_⟩ := rot X hX
    exact mem_biUnion.mpr ⟨R,mem_univ _,mem_filter.mpr ⟨hX,ch⟩⟩
  calc
    _ ≤ (univ.biUnion T).card := card_le_card cover
    _ ≤ ∑ R, (T R).card := card_biUnion_le
    _ ≤ ∑ _ : Perm, C := sum_le_sum fun R _ => part R
    _ = _ := by
      rw [sum_const,card_univ,smul_eq_mul,Fintype.card_perm,Fintype.card_fin]
      rfl

/-- A uniform restriction on every finite subfamily bounds the cardinality
of the entire set. -/
theorem finite_of_uniform {X : Set (Mat 4 2)} {C : ℕ}
    (h : ∀ F : Finset (Mat 4 2), (∀ Y ∈ F, Y ∈ X) → F.card ≤ C) :
    X.Finite ∧ X.ncard ≤ C := by
  have finite (Y : Set (Mat 4 2)) (sub : Y ⊆ X) (fin : Y.Finite) : Y.ncard ≤ C := by
    have le := h fin.toFinset (fun _ hy => sub (fin.mem_toFinset.mp hy))
    rwa [Y.ncard_eq_toFinset_card fin]
  have fin : X.Finite := by
    by_contra bad
    obtain ⟨Y,sub,fy,eq⟩ := Set.Infinite.exists_subset_ncard_eq bad (C+1)
    have := finite Y sub fy
    omega
  exact ⟨fin,finite X (fun _ hy => hy) fin⟩

theorem zero (F : Finset (Mat 4 2)) (h : InProfile 2 (flat 4 2 2) F)
    (box : ∀ X ∈ F, FrIntegerBox 0 X) : F = ∅ := by
  refine eq_empty_of_forall_notMem fun X hx => ?_
  obtain ⟨S,_⟩ := h X hx
  obtain ⟨i,ne⟩ := Projective.col_nonzero S 0
  obtain ⟨z,eq,le⟩ := box X hx i 0
  have val : z = 0 := abs_eq_zero.mp (le_antisymm (by simpa only [Nat.cast_zero] using le)
    (abs_nonneg _))
  exact ne (by rw [eq,val,Int.cast_zero])

end IntegerBox
end
end MatrixCompletion.Nonadaptive
