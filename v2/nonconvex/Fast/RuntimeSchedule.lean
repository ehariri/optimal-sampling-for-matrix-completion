import Fast.RuntimePrimitives
import Fast.QuantizedSearch

/-!
# Arithmetic and storage schedule

The unit-cost model charges exact real additions, subtractions,
multiplications, divisions, comparisons, square roots and independent
standard normal samples. It includes scalar assignments in several
loop budgets as slack. Address arithmetic and array indexing are free.
A storage word is one real or one index. Values are streamed, with
scratch arrays overwritten at every iteration.

These are upper counts for explicit primitive loops. They are not a
cost semantics for evaluation of Lean terms. In particular the choice
of thin bases in the mathematical procedure is implemented by thin QR,
and a pivot trace by two-column rotations in compressed coordinates.
-/

open Fast.Recovery Fast.Numerics ContinuousLinearMap
open scoped InnerProduct
noncomputable section
namespace Fast.Runtime

variable {n r b c m t : ℕ}

/-- Dense product with inner dimension k. Dot products accumulate
into zero using one multiplication and one addition per term. -/
def dense (a k b : ℕ) := a*b*(2*k)

/-- Thin modified Gram-Schmidt, skipping dependent columns. Per column
use up to b dot products and axpy updates, a squared norm, a test,
a square root and at most n divisions. -/
def qr (n b : ℕ) := b*(b*(2*n+2*n) + 2*n + 2 + n)

/-- Form the observations of the residual after absorbing the middle
matrix. One division sets the reciprocal of p. -/
def correct (n m r : ℕ) := dense n r r + 1 + m*(2*r+2)

/-- Application of the normalized sparse-plus-low-rank operator or its
transpose to b columns. Start with the low-rank product, accumulate
sparse entries directly into it and scale the resulting block. -/
def applyBlock (n m r b : ℕ) :=
  dense r n b + dense n r b + m*b*2 + n*b

/-- Form one Gram, add the identity and invert by Gauss-Jordan on
a b-by-2b augmented array. Each pivot row is divided, then subtracted
with a multiplier from at most b rows. The Gram plus identity is
positive definite. The spare b entries per pivot allow a pivot scan. -/
def gramInverse (b : ℕ) :=
  dense b b b + b + 2*b*b + b*(b + 2*b + b*(2*(2*b)))

/-- Search the row energies and one squared row. Allow 64 fixed
operations to diagonalize the two-by-two pivot. Rotating one pair
takes four multiplies and two additions. Update two columns, two
rows, and two eigenvector columns, then allow four squares and four
updates per non-pivot row and recompute two complete row energies. -/
def pivot (b : ℕ) :=
  b + 2*b + 64 + 3*(6*b) + 8*b + 2*(2*b)

/-- Initialize the eigenvector array and row sums, execute the
actual iteration cap from the Jacobi precision proof, then test all
diagonal entries against the retention cutoff. -/
def jacobi (b c : ℕ) :=
  b*b + 2*b*b + Pivot.count b c * pivot b + b

/-- One evaluation of the damped scalar multiplier. Two shared bump
values each use a positivity test, reciprocal, at most 1000
multiplications, a cutoff and the Taylor loop from exp_loop. Four
operations per order allow multiplication, division, accumulation
and updating the scalar index. -/
def scalar (c : ℕ) := 24 + 2*(1008 + 4*(4000*c))

/-- Both Gram solves and both Jacobi traces. Form the supporting
columns and QR twice. Scale one eigenvector array and multiply back
to assemble the multiplier. Multiply C B K, subtract, then compress
between the two support bases. -/
def core (b c : ℕ) :=
  2*(gramInverse b + jacobi b c) +
  2*(dense b b b + qr b b) +
  b*scalar c + b*b + dense b b b +
  2*dense b b b + b*b + 2*dense b b b

/-- Simultaneously count search iterations and halve the interval
width in one scalar register. No table of powers or prefix of the
Gaussian stream is stored. -/
def halveLoop (z : ℝ) : ℕ → ℝ → ℝ → ℝ × ℕ
  | 0, l, _ => (l,0)
  | k+1, l, w =>
    let h := w/2
    let m := l+h
    let y := halveLoop z k (if m ≤ z then m else l) h
    (y.1, y.2+1)

theorem halve_spec (z : ℝ) (k : ℕ) (l : ℤ) :
    halveLoop z k l (2^k) = ((Quantized.search z k l : ℝ), k) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [halveLoop, Quantized.search, pow_succ, mul_div_cancel_right₀ _ (by norm_num)]
    have he : (l:ℝ) + 2^k = ((l+2^k : ℤ):ℝ) := by push_cast; rfl
    rw [he]
    split <;> rw [ih]

theorem rounded_entry (hc : n ≤ 2^c) (x : ℝ) :
    Quantized.decode n (Quantized.encode n x) =
    (if max x (-x) ≤ (n:ℝ)^19 then
      (halveLoop (x*(n:ℝ)^61) (80*c+2) (-(n:ℝ)^80) (2^(80*c+2))).1 / (n:ℝ)^61
     else 0) := by
  rw [Quantized.decode, Quantized.encode_by_search hc, abs_eq_max_neg]
  split
  · have he := halve_spec (x*(n:ℝ)^61) (80*c+2) (-(n:ℤ)^80)
    push_cast at he
    rw [he]
  · simp

/-- Draw and round one entry. Store three powers along a chain of 80
multiplications. Precompute the initial width by successive doublings.
Allow six per halving step for midpoint, comparison, selection, width
and loop counter updates. The extra 12 include the draw, absolute
value and guard, rescaling, sign and final decoding. -/
def quantize (c : ℕ) := 80 + 12 + (80*c+2) + 6*(80*c+2)

theorem quantize_bound (hc : 1 ≤ c) : quantize c ≤ 1000*c+64 := by
  unfold quantize
  omega

/-- Allocate b = 2r columns to the combined start and retain the last
transpose product to form the normalized core. -/
def stage (n m r c : ℕ) :=
  let b := 2*r
  correct n m r + n*r*quantize c +
  (2*(100*c)+1)*applyBlock n m r b + qr n b +
  applyBlock n m r b + qr n b + dense b n b +
  core b c + 2*dense n b b + b*b + 4

/-- One scan for the maximum absolute entry and sum of squares,
constant scalar setup, then at most 3c initial doublings, c power
count doublings and t accuracy doublings, including tests. -/
def setup (m c t : ℕ) := 6*m + 32 + 4*(3*c+c+t)

/-- All t updates reuse the same observations. -/
def work (n m r c t : ℕ) :=
  setup m c t + ∑ _i ∈ Finset.range t, stage n m r c

/-- Two indices and two values per observation. The thin buffers
allow old factors, the two starts, alternating power blocks, Q and J,
the transpose product, two new factors and QR workspace. The square
buffers allow both Grams, two augmented inversions, rotations,
multipliers, support bases, products and scratch. The final terms
cover per-row energies and fixed scalar registers. -/
def words (n m r : ℕ) :=
  let b := 2*r
  4*m + 12*n*b + 32*b*b + 20*b + 128

theorem core_bound (hb : 1 ≤ b) (hc : 1 ≤ c) :
    core b c ≤ 100000*b^3*c := by
  have h₂ : b ≤ b^2 := Nat.le_self_pow (by decide) _
  have h₃ : b^2 ≤ b^3 := pow_le_pow_right₀ hb (by decide)
  have h₄ : b^3 ≤ b^3*c := Nat.le_mul_of_pos_right _ hc
  have h₅ := Nat.mul_le_mul_right c h₂
  have h₆ := Nat.mul_le_mul_right c h₃
  unfold core gramInverse jacobi Pivot.count pivot qr scalar dense
  linarith only [h₂,h₃,h₄,h₅,h₆]

theorem stage_bound (hr : 1 ≤ r) (hrn : r ≤ n) (hc : 1 ≤ c) :
    stage n m r c ≤ 1000000*(m*r + n*r^2)*c := by
  have hcore := core_bound (show 1 ≤ 2*r by omega) hc
  have hr₂ : r ≤ r^2 := Nat.le_self_pow (by decide) _
  have hn : 1 ≤ n := hr.trans hrn
  have hnr : r ≤ n*r := Nat.le_mul_of_pos_left _ hn
  have hrr : r^2 ≤ n*r^2 := Nat.le_mul_of_pos_left _ hn
  have hm : m ≤ m*r := Nat.le_mul_of_pos_right _ hr
  have hmr : m*r ≤ m*r*c := Nat.le_mul_of_pos_right _ hc
  have hnc : n*r^2 ≤ n*r^2*c := Nat.le_mul_of_pos_right _ hc
  have hnr' := Nat.mul_le_mul_left n hr₂
  have hnrc := Nat.mul_le_mul_right c hnr'
  have hrc := Nat.mul_le_mul_right c (Nat.mul_le_mul_right (r^2) hrn)
  simp only [stage, correct, applyBlock, dense, qr, quantize]
  linarith only [hcore,hr,hnr,hrr,hm,hmr,hnc,hnr',hnrc,hrc]


theorem work_bound (hr : 1 ≤ r) (hrn : r ≤ n) (hc : 1 ≤ c) (ht : 1 ≤ t) :
    work n m r c t ≤ 1000100*(m*r+n*r^2)*c*t := by
  let s := m*r+n*r^2
  have hs : 1 ≤ s := by
    have h₁ := Nat.le_mul_of_pos_right n (show 0 < r^2 by positivity)
    unfold s
    omega
  have hm : m ≤ s := (Nat.le_mul_of_pos_right m hr).trans (Nat.le_add_right _ _)
  have hsc := Nat.le_mul_of_pos_right s hc
  have hsct := Nat.le_mul_of_pos_right (s*c) ht
  have hc' := Nat.le_mul_of_pos_left c hs
  have ht' := Nat.le_mul_of_pos_left t (hs.trans hsc)
  have h₁ : setup m c t ≤ 100*s*c*t := by
    unfold setup
    linarith only [hs,hm,hsc,hsct,hc',ht']
  rw [work, Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact (Nat.add_le_add h₁ (Nat.mul_le_mul_left t (stage_bound hr hrn hc))).trans_eq
    (by unfold s; ring)

theorem words_bound (hr : 1 ≤ r) (hrn : r ≤ n) :
    words n m r ≤ 512*(m+n*r) := by
  have hnr := Nat.le_mul_of_pos_left r (hr.trans hrn)
  have hr₂ := Nat.mul_le_mul_right r hrn
  unfold words
  linarith only [hr,hnr,hr₂]

/-- Full observation may simply copy the entries out. No rank
factorization is needed to return the exact matrix. -/
def copyWork (n : ℕ) := 4*n*n
def copyWords (n : ℕ) := 4*n*n

/-- The two traces in the concrete procedure have at most 2r active
coordinates each. The two-block sketch and both resulting supports
fit the same width, including at an inadmissible input. -/
theorem procedure_sizes {s : State n r} {Y : Sq n} {g : Gaussian.Draw n r}
    (u : Computation s Y c g) (h : Setup n r c) :
    u.basis.width ≤ 2*r ∧ u.right.A.card ≤ 2*r ∧ u.left.A.card ≤ 2*r ∧
    (u.leftBasis h).width ≤ 2*r ∧ (u.rightBasis h).width ≤ 2*r := by
  have hb := sketch_width u.basis
  refine ⟨hb,u.right.size,u.left.size,?_,?_⟩
  · rw [Thin.width_eq]
    apply le_trans (b := u.basis.width) _ hb
    have ht {j : ℕ} (T : Block n j) :
        Module.finrank ℝ (LinearMap.range (u.C.comp T).toLinearMap) ≤ u.basis.width := by
      unfold Computation.C onto
      rw [comp_assoc, comp_assoc]
      refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans ?_
      simpa [Row,Fast.Transport.Vec] using u.basis.Q.toLinearMap.finrank_range_le
    exact ht _
  · rw [Thin.width_eq]
    apply le_trans (b := u.basis.width) _ hb
    have ht {j : ℕ} (T : Block n j) :
        Module.finrank ℝ (LinearMap.range ((u.C†).comp T).toLinearMap) ≤ u.basis.width := by
      unfold Computation.C
      rw [adjoint_comp, onto_adjoint, onto, ← comp_assoc, comp_assoc]
      refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans ?_
      simpa [Row,Fast.Transport.Vec] using ((Y†).comp u.basis.Q).toLinearMap.finrank_range_le
    exact ht _

end Fast.Runtime
