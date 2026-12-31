import MatrixCompletion.BorChartSVD
import MatrixCompletion.LevSplit

/-! # Full-rank graph coordinates

The two graphs each have a fixed identity minor. The intersection of the
pivot rows and columns reveals the core, and inversion recovers both graphs.
The leverage map is smooth in these coordinates even when singular vectors
cannot be selected smoothly.
-/

namespace MatrixCompletion.Nonadaptive.BorPatch
noncomputable section
open Finset Classical Matrix Leverage

variable {n m r s : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Raw (a b : ℕ) := Fin a → Fin b → ℝ

abbrev Param (n m r : ℕ) := Raw (n-r) r × Raw (m-r) r × Raw r r

def Smooth (U : Set E) (A : E → Mat n m) : Prop :=
  ∀ i j, ContDiffOn ℝ 1 (fun x => A x i j) U

theorem Smooth.mul {U : Set E} {A : E → Mat n r} {B : E → Mat r m}
    (hA : Smooth U A) (hB : Smooth U B) : Smooth U (fun x => A x * B x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum (fun k _ => (hA i k).mul (hB k j))

theorem Smooth.transpose {U : Set E} {A : E → Mat n m} (hA : Smooth U A) :
    Smooth U (fun x => (A x).transpose) := fun i j => hA j i

theorem Smooth.gram {U : Set E} {A : E → Mat n r} (hA : Smooth U A) :
    Smooth U (fun x => (A x).transpose * A x) := hA.transpose.mul hA

theorem Smooth.open_units {A : E → Mat r r} (hA : Smooth Set.univ A) :
    IsOpen {x | IsUnit (A x)} := by
  have h : Continuous A := continuous_matrix fun i j =>
    (contDiffOn_univ.mp (hA i j)).continuous
  simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact isOpen_ne_fun h.matrix_det continuous_const

open scoped Matrix.Norms.Operator in
theorem Smooth.inv {U : Set E} {A : E → Mat r r} (hA : Smooth U A)
    (hu : ∀ x ∈ U, IsUnit (A x)) : Smooth U (fun x => (A x)⁻¹) := by
  let ofPi : Raw r r →ₗ[ℝ] Mat r r := {
    toFun := Matrix.of
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have lift : ContDiffOn ℝ 1 (fun x => (fun i j => A x i j)) U :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => hA i j
  have smooth : ContDiffOn ℝ 1 A U :=
    ofPi.toContinuousLinearMap.contDiff.comp_contDiffOn lift
  have smInv : ContDiffOn ℝ 1 Ring.inverse {Y : Mat r r | IsUnit Y} := by
    rintro Y ⟨u,rfl⟩
    exact (contDiffAt_ringInverse ℝ u).contDiffWithinAt
  have hh := smInv.comp smooth hu
  intro i j
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.comp_contDiffOn hh

def idx (h : r ≤ n) : (Fin r ⊕ Fin (n-r)) ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simp; omega)

def piv (h : r ≤ n) (i : Fin r) : Fin n := idx h (.inl i)

def graph (h : r ≤ n) (a : Raw (n-r) r) : Mat n r :=
  fun i => Sum.elim (fun j => (1 : Mat r r) j) a ((idx h).symm i)

@[simp] theorem graph_sub (h : r ≤ n) (a : Raw (n-r) r) :
    (graph h a).submatrix (piv h) id = 1 := by
  ext i j
  simp [graph,piv]

theorem graph_inj (h : r ≤ n) : Function.Injective (graph h) := by
  intro a b e
  funext i j
  simpa [graph] using congrFun (congrFun e (idx h (.inr i))) j

theorem graph_smooth (h : r ≤ n) {U : Set E} {a : E → Raw (n-r) r}
    (ha : ContDiffOn ℝ 1 a U) : Smooth U (fun x => graph h (a x)) := by
  intro i j
  simp only [graph]
  cases (idx h).symm i with
  | inl k => exact contDiffOn_const
  | inr k => exact contDiffOn_pi.mp (contDiffOn_pi.mp ha k) j

theorem graph_zero (h : r ≤ n) :
    (graph h 0).transpose * graph h 0 = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply,graph]
  rw [← (idx h).sum_comp, Fintype.sum_sum_type]
  simp [Matrix.one_apply,eq_comm]


variable (hn : r ≤ n) (hm : r ≤ m)

def leftGraph (hn : r ≤ n) (a : Param n m r) : Mat n r := graph hn a.1
def rightGraph (hm : r ≤ m) (a : Param n m r) : Mat m r := graph hm a.2.1
def core (a : Param n m r) : Mat r r := Matrix.of a.2.2

def point (a : Param n m r) : Mat n m :=
  leftGraph hn a * core a * (rightGraph hm a).transpose

def domain : Set (Param n m r) :=
  {a | IsUnit ((leftGraph hn a).transpose * leftGraph hn a)} ∩
  {a | IsUnit ((rightGraph hm a).transpose * rightGraph hm a)} ∩
  {a | IsUnit (core a)}

theorem left_smooth {U : Set (Param n m r)} :
    Smooth U (leftGraph hn) := graph_smooth hn contDiffOn_fst

theorem right_smooth {U : Set (Param n m r)} :
    Smooth U (rightGraph hm) := graph_smooth hm contDiffOn_snd.fst

theorem core_smooth {U : Set (Param n m r)} : Smooth U core :=
  fun i j => contDiffOn_pi.mp (contDiffOn_pi.mp contDiffOn_snd.snd i) j

theorem point_smooth {U : Set (Param n m r)} : Smooth U (point hn hm) :=
  ((left_smooth hn).mul core_smooth).mul (right_smooth hm).transpose

theorem open_domain : IsOpen (domain hn hm) :=
  (((left_smooth hn).gram.open_units).inter
    (right_smooth hm).gram.open_units).inter core_smooth.open_units

theorem nonempty_domain : (domain hn hm).Nonempty := by
  refine ⟨(0,0,fun i j => (1 : Mat r r) i j),?_,?_⟩
  · simp only [Set.mem_inter_iff, Set.mem_setOf_eq, leftGraph, rightGraph, graph_zero]
    exact ⟨isUnit_one,isUnit_one⟩
  · exact isUnit_one


theorem reveal_core (a : Param n m r) :
    (point hn hm a).submatrix (piv hn) (piv hm) = core a := by
  unfold point leftGraph rightGraph
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, ← Matrix.transpose_submatrix,
    graph_sub, graph_sub, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.submatrix_id_id]

theorem reveal_left (a : Param n m r) :
    (point hn hm a).submatrix id (piv hm) = leftGraph hn a * core a := by
  unfold point rightGraph
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, ← Matrix.transpose_submatrix,
    graph_sub, Matrix.transpose_one, Matrix.mul_one, Matrix.submatrix_id_id]

theorem reveal_right (a : Param n m r) :
    (point hn hm a).submatrix (piv hn) id = core a * (rightGraph hm a).transpose := by
  unfold point leftGraph
  rw [Matrix.mul_assoc, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    graph_sub, Matrix.one_mul, Matrix.submatrix_id_id]

theorem point_inj : Set.InjOn (point hn hm) (domain hn hm) := by
  intro a ha b _ eq
  have c : core a = core b := by rw [← reveal_core hn hm a,eq,reveal_core]
  have u := (Matrix.isUnit_iff_isUnit_det _).mp ha.2
  have l : leftGraph hn a * core a = leftGraph hn b * core a := by
    rw [← reveal_left hn hm a,eq,reveal_left,c]
  have w : core a * (rightGraph hm a).transpose = core a * (rightGraph hm b).transpose := by
    rw [← reveal_right hn hm a,eq,reveal_right,c]
  have ll := congrArg (fun Z : Mat n r => Z * (core a)⁻¹) l
  have ww := congrArg (fun Z : Mat r m => (core a)⁻¹ * Z) w
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u, Matrix.mul_one] at ll
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ u, Matrix.one_mul] at ww
  exact Prod.ext (graph_inj hn ll) (Prod.ext
    (graph_inj hm (Matrix.transpose_injective ww)) (congrArg Matrix.of.symm c))

