import Fast.RectRuntimeEstimate

/-!
# A single pass over the iteration indices

The current scale is halved once per step. No earlier factor,
rounded Gaussian draw or spectral calculation is needed after
the next factor has been obtained. The counter is auxiliary.
-/

open Fast.Rect Fast.Recovery
open Fast.Gaussian (Draw Seed)
open Fast.RectTrajectory (physical rounded readout)
noncomputable section
namespace Fast.RectRuntime

structure Buffer (a b r : ℕ) where
  scale : ℝ
  value : RectCost.Factors a b r
  cost : ℕ

variable {a b r : ℕ} (p : ℝ) (Ω : Finset (Phys a b)) (B : ArrayM a b)

def advance (w : Buffer a b r) (g : Draw b r) : Buffer a b r :=
  let z := w.scale * (1/2 : ℝ)
  let T := z⁻¹ • RectCost.input Ω p B w.value
  let result := next Ω.card (Runtime.rounds (max a b)) z T (Gaussian.block g) w.value.W
  ⟨z,result.1,w.cost+result.2⟩

variable (y : Seed b r)

/-- The recurrence calls the initializer once, then consumes exactly
one fresh physical draw and one previous buffer per step. -/
def run : ℕ → Buffer a b r
  | 0 => ⟨RectCost.initialPhysical p Ω B,RectTrajectory.start a b r,0⟩
  | k+1 => advance p Ω B (run k) (rounded (max a b) y k)

theorem run_spec (k : ℕ) :
    run p Ω B y k =
      ⟨RectCost.initialPhysical p Ω B * (1/2:ℝ)^k,
        physical r (Runtime.rounds (max a b)) p Ω B (rounded (max a b) y) k,
        ∑ j ∈ Finset.range k, (trace p Ω B y j).2⟩ := by
  induction k with
  | zero => simp only [run,pow_zero,mul_one,physical,Finset.range_zero,Finset.sum_empty]
  | succ k ih =>
    rw [run,ih,Finset.sum_range_succ,pow_succ,← mul_assoc,
      ← (trace_spec p Ω B y k).1]
    simp only [advance,trace,Windows.step,pow_succ,← mul_assoc]

abbrev Output (a b r : ℕ) := ArrayM a b ⊕ RectCost.Factors a b r

def value : Output a b r → ArrayM a b := Sum.elim id readout

def execute (ε : ℝ) : Output a b r × ℕ :=
  if p = 1 then (.inl (observed Ω B),4*Ω.card)
  else
    let t := iterations r ε
    let w := run p Ω B y t
    (.inr w.value,Runtime.setup Ω.card (Runtime.rounds (max a b)) t + w.cost)

theorem execute_cost (ε : ℝ) :
    (execute p Ω B y ε).2 = billed p Ω B y ε := by
  unfold execute billed
  split
  · rfl
  · simp only [run_spec,trajectoryWork]

variable [NeZero (max a b)]

theorem execute_value (h : p = 1 ∨ Optimal.Ready (max a b) r) (ε : ℝ) :
    value (execute p Ω B y ε).1 = Rect.estimate r p Ω B y (iterations r ε) := by
  unfold execute
  split
  · next hp =>
    rw [Rect.estimate,if_pos hp]
    rfl
  · next hp =>
    dsimp only
    rw [run_spec,Rect.estimate,if_neg hp,dif_pos (h.resolve_left hp),
      RectTrajectory.output_eq_readout]
    rfl

theorem execute_spec {M : MatrixCompletion.Mat a b} {S : MatrixCompletion.CompactSVD M r}
    {μ ε : ℝ} (hrun : p = 1 ∨ Optimal.Ready (max a b) r)
    (hc : Rect.Costs a b Ω.card r p) (h : Recovers S μ (Rect.estimate r p Ω B y))
    (he : 0 < ε) (he' : ε < 1) :
    ‖value (execute p Ω B y ε).1 - vec M‖ ≤ ε * ‖vec M‖ ∧
    ((execute p Ω B y ε).2 : ℝ) ≤ 24002400 * ((Ω.card:ℝ)*r+max a b*(r:ℝ)^2) *
      Real.log (2*(max a b:ℕ)) * Real.log (2*r/ε) ∧
    Rect.storage a b Ω.card r p ≤ 512*(Ω.card+max a b*r) := by
  rw [execute_value p Ω B y hrun,execute_cost]
  exact ⟨h.2.2 ε he he',billed_bound p Ω B y hc he he',hc.1⟩

end Fast.RectRuntime
