import Fast.RuntimeSchedule
import Fast.ComputeProcedure
import Fast.RuntimeScan

/-!
# Linear-cost Jacobi pivots

A scan suffices to realize the specified least-index maximizers.
The row energies of unaffected rows stay constant. The updated
active matrix is obtained by rotating a pair of entries per row and
per column. Active eigenvector coordinates admit the same update.
No ambient orthonormal completion needs to be stored.
-/

open Fast.Recovery Fast.Numerics Fast.Numerics.Pivot ContinuousLinearMap
open scoped RealInnerProductSpace InnerProduct
noncomputable section
namespace Fast.Runtime

variable {n b : ℕ} {B : Sq n} {V U : ONB n} {A : Finset (Fin n)} {i j : Fin n}

/-- Keep a current best label and the number of comparisons. The
least-index tie rule uses a decreasing traversal of the active labels. -/
def scanCost (f : Fin n → ℝ) : Fin n → List (Fin n) → Fin n × ℕ
  | i, [] => (i,0)
  | i, j::is =>
    let y := scanCost f j is
    (if f i < f y.1 then y.1 else i, y.2+1)

theorem scan_exact (f : Fin n → ℝ) (i : Fin n) (l : List (Fin n)) :
    scanCost f i l = (Pivot.scan f i l,l.length) := by
  induction l generalizing i with
  | nil => rfl
  | cons j l ih => rw [scanCost, ih, Pivot.scan, List.length_cons]

theorem scan_best (f : Fin n → ℝ) (ha : A.Nonempty) {l : List (Fin n)}
    (he : A.sort (· ≤ ·) = i :: l) :
    scanCost f i l = (best A f ha,A.card-1) := by
  rw [scan_exact,best_eq_scan A f ha i l he,← Finset.length_sort (· ≤ ·),he,List.length_cons,
    Nat.add_sub_cancel]

theorem refresh_rows (hB : B† = B) (hp : Padded B A U) (rot : Rotation B A U V) :
    ∃ T ⊆ A, T.card ≤ 2 ∧ ∀ i ∉ T, rowCost B U A i = rowCost B V A i := by
  have hv := rot.padding hp
  rcases rot with ⟨rfl,_⟩ | ⟨i,hi,j,hj,_,_,_,hu,_⟩
  · exact ⟨∅,Finset.empty_subset _,by simp,fun _ _ => rfl⟩
  refine ⟨{i,j},?_,?_,?_⟩
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, hi, hj, and_self]
  · exact (Finset.card_insert_le ..).trans (by simp)
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact row_unchanged hB hp hv (hu k hk.1 hk.2)

/-- Scalar rotation used both for the coefficient matrix and the
active coordinates of the eigenvector array. -/
def turn (i j : Fin n) (c s : ℝ) (x : Fin n → ℝ) (k : Fin n) :=
  if k = i then c*x i + s*x j else if k = j then (-s)*x i + c*x j else x k

theorem column_turn (U : ONB n) (hij : i ≠ j) (c s : ℝ) (hn : c^2+s^2 = 1)
    (x : Row n) (k : Fin n) :
    ⟪x, rotate U hij c s hn k⟫ = turn i j c s (fun u => ⟪x,U u⟫) k := by
  rw [rotate_apply, column, turn]
  split_ifs <;> simp only [inner_add_right,real_inner_smul_right]

theorem matrix_turn (U : ONB n) (hij : i ≠ j) (c s : ℝ) (hn : c^2+s^2 = 1)
    (B : Sq n) (k l : Fin n) :
    ⟪rotate U hij c s hn k,B (rotate U hij c s hn l)⟫ =
      turn i j c s (fun u => turn i j c s (fun v => ⟪U u,B (U v)⟫) l) k := by
  have he (u : Fin n) : ⟪U u,B (rotate U hij c s hn l)⟫ =
      turn i j c s (fun v => ⟪U u,B (U v)⟫) l := by
    simp_rw [← adjoint_inner_left B, column_turn]
  simp_rw [← he]
  rw [real_inner_comm, column_turn]
  exact congrArg (fun z => turn i j c s z k) (funext fun u => real_inner_comm _ _)

/-- All operands of a turn on active coordinates are themselves active. -/
theorem turn_active (hi : i ∈ A) (hj : j ∈ A) (c s : ℝ) {x y : Fin n → ℝ}
    (he : ∀ k ∈ A, x k = y k) (k : Fin n) (hk : k ∈ A) :
    turn i j c s x k = turn i j c s y k := by
  unfold turn
  split_ifs <;> simp only [he _ hi,he _ hj,he _ hk]

/-- With a carried best score, the first pass needs one comparison
per row. The second uses one square and one comparison per candidate.
The cap below includes repeated coordinate work for three pairs,
recomputation of at most two rows and fixed scalar work. -/
theorem pivot_bound (hb : A.card ≤ b)
    (f g : Fin n → ℝ) (ha : A.Nonempty) {l : List (Fin n)}
    (he : A.sort (· ≤ ·) = i :: l) :
    (scanCost f i l).2 + A.card + (scanCost g i l).2 +
      64 + 3*(6*A.card) + 2*(2*A.card) ≤ pivot b := by
  rw [scan_best f ha he,scan_best g ha he]
  simp only [pivot]
  omega

end Fast.Runtime
