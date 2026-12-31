import Fast.Runtime

/-!
# Arithmetic schedule on physical rectangular buffers

A denotes the number of physical rows and B the number of columns.
An application reads exactly the realized m observations. The adjoint
exchanges the input and output dimensions. Only the precision settings,
the power and rotation counts and the scalar loop use the larger
dimension. No dense operation, observation scan, or random draw is
assigned to an auxiliary coordinate.
-/

open Fast.Recovery
noncomputable section
namespace Fast.RectRuntime

variable {a b N m r c t : ℕ} {ε μ D : ℝ}

/-- Apply an a-by-b sparse plus rank-r operator to w columns. -/
def block (a b m r w : ℕ) :=
  Runtime.dense r b w + Runtime.dense a r w + m*w*2 + a*w

/-- One pass of the rectangular iteration. The last adjoint
multiplication is retained for the small core. -/
def stage (a b m r c : ℕ) :=
  let w := 2*r
  Runtime.correct a m r + b*r*Runtime.quantize c +
  (100*c+1)*block a b m r w + (100*c)*block b a m r w + Runtime.qr a w +
  block b a m r w + Runtime.qr b w + Runtime.dense w b w +
  Runtime.core w c + Runtime.dense a w w + Runtime.dense b w w + w*w + 4

def work (a b m r c t : ℕ) :=
  Runtime.setup m c t + ∑ _i ∈ Finset.range t, stage a b m r c

/-- Six thin workspaces on each side, split into width-r buffers
as needed. Sparse locations are stored once and reused. -/
def words (a b m r : ℕ) :=
  let w := 2*r
  4*m + 6*a*w + 6*b*w + 32*w*w + 20*w + 128

def operations (a b m r : ℕ) (ε : ℝ) :=
  work a b m r (Runtime.rounds (max a b)) (iterations r ε)

def scheduled (a b m r : ℕ) (ε : ℝ) :=
  if m = a*b then 4*m else operations a b m r ε

def storage (a b m r : ℕ) :=
  if m = a*b then 4*m else words a b m r

theorem block_le (ha : a ≤ N) (hb : b ≤ N) (w : ℕ) :
    block a b m r w ≤ Runtime.applyBlock N m r w := by
  unfold block Runtime.applyBlock Runtime.dense
  gcongr

theorem stage_le (ha : a ≤ N) (hb : b ≤ N) :
    stage a b m r c ≤ Runtime.stage N m r c := by
  calc
    _ ≤ stage N N m r c := by
      simp only [stage]
      have h₁ : block a b m r (2*r) ≤ block N N m r (2*r) := block_le ha hb _
      have h₂ : block b a m r (2*r) ≤ block N N m r (2*r) := block_le hb ha _
      unfold Runtime.correct Runtime.qr Runtime.dense
      gcongr
    _ = _ := by simp only [stage,Runtime.stage,block,Runtime.applyBlock]; ring

theorem work_le (ha : a ≤ N) (hb : b ≤ N) :
    work a b m r c t ≤ Runtime.work N m r c t := by
  exact Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => stage_le ha hb) _

theorem words_le (ha : a ≤ N) (hb : b ≤ N) :
    words a b m r ≤ Runtime.words N m r := by
  calc
    _ ≤ words N N m r := by simp only [words]; gcongr
    _ = _ := by simp only [words,Runtime.words]; ring

theorem rank_max (ha : r ≤ a) (hb : r ≤ b) : r ≤ max a b := by
  simpa only [max_self] using max_le_max ha hb

theorem words_bound (hr : 1 ≤ r) (hra : r ≤ a) (hrb : r ≤ b) :
    words a b m r ≤ 512*(m + max a b*r) :=
  (words_le (le_max_left ..) (le_max_right ..)).trans
    (Runtime.words_bound hr (rank_max hra hrb))

theorem storage_bound (hr : 1 ≤ r) (hra : r ≤ a) (hrb : r ≤ b) :
    storage a b m r ≤ 512*(m + max a b*r) := by
  unfold storage
  split
  · omega
  · exact words_bound hr hra hrb

theorem operations_bound (hn : 2 ≤ max a b) (hr : 1 ≤ r) (hra : r ≤ a) (hrb : r ≤ b)
    (he : 0 < ε) (he' : ε < 1) :
    (operations a b m r ε : ℝ) ≤
      24002400 * ((m:ℝ)*r+max a b*(r:ℝ)^2) * Real.log (2*(max a b:ℕ)) *
        Real.log (2*r/ε) :=
  (Nat.cast_le.mpr (work_le (le_max_left a b) (le_max_right a b))).trans
    (Runtime.operations_bound hn hr (rank_max hra hrb) he he')

theorem copy_bound (hn : 2 ≤ N) (hr : 1 ≤ r)
    (he : 0 < ε) (he' : ε < 1) :
    ((4*m : ℕ):ℝ) ≤
      24002400 * ((m:ℝ)*r+N*(r:ℝ)^2) * Real.log (2*N) * Real.log (2*r/ε) := by
  have ha := Runtime.log_size (n := N) (by omega)
  have hb := Runtime.log_two.trans (Runtime.log_target hr he he')
  have hs : (m:ℝ) ≤ (m:ℝ)*r+N*(r:ℝ)^2 :=
    (le_mul_of_one_le_right (Nat.cast_nonneg m) (show (1:ℝ) ≤ r by exact_mod_cast hr)).trans
      (le_add_of_nonneg_right (by positivity))
  have h := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 24002400))
      ha (by norm_num) (by positivity)) hb (by norm_num)
      (mul_nonneg (by positivity) (by linarith only [ha]))
  push_cast
  exact le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) m]) h

theorem scheduled_bound (hn : 2 ≤ max a b) (hr : 1 ≤ r) (hra : r ≤ a) (hrb : r ≤ b)
    (he : 0 < ε) (he' : ε < 1) :
    (scheduled a b m r ε : ℝ) ≤
      24002400 * ((m:ℝ)*r+max a b*(r:ℝ)^2) * Real.log (2*(max a b:ℕ)) *
        Real.log (2*r/ε) := by
  unfold scheduled
  split
  · exact copy_bound hn hr he he'
  · exact operations_bound hn hr hra hrb he he'

theorem threshold_bound (hn : 2 ≤ max a b) (hr : 1 ≤ r) (hra : r ≤ a) (hrb : r ≤ b)
    (he : 0 < ε) (he' : ε < 1) (hD : 2 ≤ D) (hμ : 1 ≤ μ)
    (hm : (m:ℝ) ≤ 2*D*μ*(max a b:ℕ)*r*Real.log (2*(max a b:ℕ))) :
    (scheduled a b m r ε : ℝ) ≤
      72007200 * D * μ * (max a b:ℕ) * (r:ℝ)^2 * Real.log (2*(max a b:ℕ))^2 *
        Real.log (2*r/ε) :=
  Runtime.at_budget hn hr he he' hD hμ hm (scheduled_bound hn hr hra hrb he he')

end Fast.RectRuntime

