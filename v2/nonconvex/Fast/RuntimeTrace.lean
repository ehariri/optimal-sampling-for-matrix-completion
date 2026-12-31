import Fast.Runtime
import Fast.RuntimePivot
import Fast.NumericsCompression
import Fast.Trajectory

/-!
# Operation bounds with the widths of the factored trajectory

Evaluate the primitive schedule at the widths of the actual powered
blocks, compressed spaces, active sets, retained Jacobi columns and
output bases. The schedule reserves square scratch for Gram inversion
and other small products, skips inactive columns when rotating and
evaluating the scalar function, and charges the output products even
on a reset. The total is bounded pathwise, without a good-start
assumption or a bound on the norm of the input.
-/

open Fast.Recovery Fast.Numerics Fast.Gaussian
noncomputable section
namespace Fast.Runtime

variable {n r c b m : ℕ}

def activeJacobi (b c k : ℕ) := k*k + 2*k*k + Pivot.count b c * pivot k + k

theorem activeJacobi_le {k : ℕ} (hk : k ≤ b) :
    activeJacobi b c k ≤ jacobi b c := by
  unfold activeJacobi jacobi pivot
  gcongr

def sizedCore (b c ar al kr kl : ℕ) :=
  (gramInverse b + activeJacobi b c ar) + (gramInverse b + activeJacobi b c al) +
  (dense b b kr + qr b kr + (dense b b kl + qr b kl)) +
  ar*scalar c + b*b + dense b b b +
  2*dense b b b + b*b + 2*dense b b b

theorem sizedCore_le {ar al kr kl : ℕ}
    (ha : ar ≤ b) (hb : al ≤ b) (hk : kr ≤ b) (hl : kl ≤ b) :
    sizedCore b c ar al kr kl ≤ core b c := by
  have h₁ := activeJacobi_le (c := c) ha
  have h₂ := activeJacobi_le (c := c) hb
  unfold sizedCore core
  rw [two_mul (gramInverse b + jacobi b c), two_mul (dense b b b + qr b b)]
  unfold dense qr
  gcongr

def sizedStage (n m r c old q ar al kr kl L R : ℕ) :=
  let b := 2*r
  correct n m r + n*r*quantize c +
  (2*(100*c)+1)*applyBlock n m old (r+old) + qr n (r+old) +
  applyBlock n m old q + qr n q + dense q n q +
  sizedCore b c ar al kr kl + (dense n b L + dense n b R) + b*b + 4

theorem sizedStage_le {old q ar al kr kl L R : ℕ} (ho : old ≤ r)
    (hq : q ≤ 2*r) (ha : ar ≤ 2*r) (hb : al ≤ 2*r) (hk : kr ≤ 2*r) (hl : kl ≤ 2*r)
    (hL : L ≤ 2*r) (hR : R ≤ 2*r) :
    sizedStage n m r c old q ar al kr kl L R ≤ stage n m r c := by
  have hjoint : r + old ≤ 2*r := by omega
  have hcore := sizedCore_le (c := c) ha hb hk hl
  simp only [sizedStage,stage]
  rw [two_mul (dense n (2*r) (2*r))]
  unfold applyBlock dense qr
  gcongr

variable {s : State n r} {Y : Sq n} {g : Draw n r}

def charge (m : ℕ) (h : Setup n r c) (u : Computation s Y c g) :=
  sizedStage n m r c s.l u.basis.width u.right.A.card u.left.A.card
    (u.jr h).kept.card (u.jl h).kept.card (u.leftBasis h).width (u.rightBasis h).width

theorem charge_le (m : ℕ) (h : Setup n r c) (u : Computation s Y c g) :
    charge m h u ≤ stage n m r c := by
  obtain ⟨hq,ha,hb,hL,hR⟩ := procedure_sizes u h
  obtain ⟨hk,hl⟩ := u.retained_widths h
  exact sizedStage_le s.width hq ha hb hk hl hL hR


variable [NeZero n]

/-- Charge the operation schedule at the data-dependent widths of
the very computation used to produce the next factored state. -/
def trace (h : Setup n r c) (p : ℝ) (Ω : Finset (Entry n)) (B : Mat n)
    (y : Seed n r) (k : ℕ) : Trajectory.Pair n r × ℕ :=
  let z := Quantized.stream y
  let s := (Trajectory.factoredProgram p h).state Ω B z k
  let a := Windows.step (initial p (observe Ω B)) k
  let Y := a⁻¹ • Trajectory.Pair.input Ω p B s
  let u := Computation.algorithm s.state Y c (z k)
  (Trajectory.Pair.next u h a, charge Ω.card h u)

theorem trace_spec (h : Setup n r c) (p : ℝ) (Ω : Finset (Entry n)) (B : Mat n)
    (y : Seed n r) (k : ℕ) :
    (trace h p Ω B y k).1 =
      (Trajectory.factoredProgram p h).state Ω B (Quantized.stream y) (k+1) ∧
    (trace h p Ω B y k).2 ≤ stage n Ω.card r c :=
  ⟨rfl,charge_le _ _ _⟩

def trajectoryWork (h : Setup n r (rounds n)) (p : ℝ) (Ω : Finset (Entry n))
    (B : Mat n) (y : Seed n r) (ε : ℝ) :=
  setup Ω.card (rounds n) (iterations r ε) +
    ∑ k ∈ Finset.range (iterations r ε), (trace h p Ω B y k).2

theorem trajectoryWork_le (h : Setup n r (rounds n)) (p : ℝ) (Ω : Finset (Entry n))
    (B : Mat n) (y : Seed n r) (ε : ℝ) :
    trajectoryWork h p Ω B y ε ≤ operations n Ω.card r ε :=
  Nat.add_le_add_left (Finset.sum_le_sum fun k _ => (trace_spec h p Ω B y k).2) _

theorem trajectoryWork_bound (h : Setup n r (rounds n)) (p : ℝ) (Ω : Finset (Entry n))
    (B : Mat n) (y : Seed n r) {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    (trajectoryWork h p Ω B y ε : ℝ) ≤
      24002400 * ((Ω.card:ℝ)*r+n*(r:ℝ)^2) * Real.log (2*n) * Real.log (2*r/ε) :=
  (Nat.cast_le.mpr (trajectoryWork_le h p Ω B y ε)).trans
    (operations_bound (by have := h.dimension; omega) h.positive h.rank he he')

end Fast.Runtime

