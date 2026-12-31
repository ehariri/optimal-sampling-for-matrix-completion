import Fast.RectRuntimeStage
import Fast.RectCostFinish
import Fast.RectCostLoop

/-!
# One charged rectangular step

The rank test and the operation count use the same compressed matrix,
pivot count and selected columns as the two output factors. On a
failed width test, the next state has zero columns. The count continues
to reserve the cost of forming the small multiplier.
-/

open scoped InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Numerics Fast.RectCost
noncomputable section
namespace Fast.RectRuntime

variable {a b l q old r : ℕ}

def charge (a b m r c old : ℕ) (D : Block l q) :=
  let t := Pivot.count (2*r) c
  let kr := (RectPivot.keep D t).card
  let kl := (RectPivot.keep (D†) t).card
  let i := (panel D t).width
  let j := (panel (D†) t).width
  if i ≤ r ∧ j ≤ r then sizedStage a b m r c old l q kr kl i j
  else sizedStage a b m r c old l q kr kl 0 0

theorem charge_le (m c : ℕ) (D : Block l q) (ho : old ≤ r) (hl : l ≤ 2*r)
    (ha : l ≤ a) (hq : q ≤ 2*r) :
    charge a b m r c old D ≤ stage a b m r c := by
  obtain ⟨hk,hk',_⟩ := thin_sizes D (Pivot.count (2*r) c) hl hq
  simp only [charge]
  split
  · next h => exact sizedStage_le ho hl ha hq hk hk' h.1 h.2
  · exact sizedStage_le ho hl ha hq hk hk' (Nat.zero_le r) (Nat.zero_le r)

def afterSketch (m r c old : ℕ) (z : ℝ) (T : Block a b) (U : Block a l) :
    Factors a b r × ℕ :=
  let Z := (T†).comp U
  let V := Thin.qr Z
  let D := (Z†).comp V.Q
  (thinFinish r c z U V.Q V.iso D,charge a b m r c old D)

theorem afterSketch_le (m c : ℕ) (z : ℝ) (T : Block a b) (U : Block a l)
    (ho : old ≤ r) (hl : l ≤ 2*r) (ha : l ≤ a) :
    (afterSketch m r c old z T U).2 ≤ stage a b m r c := by
  let Z := (T†).comp U
  exact charge_le m c ((Z†).comp (Thin.qr Z).Q) ho hl ha ((Thin.qr_width Z).trans hl)

def next (m c : ℕ) (z : ℝ) (T : Block a b) (G : Block b r) (W : Block b old) :
    Factors a b r × ℕ :=
  afterSketch m r c old z T (RectCore.first T G W c).Q

theorem next_spec (m c : ℕ) (z : ℝ) (T : Block a b) (G : Block b r) (W : Block b old)
    (ho : old ≤ r) :
    (next m c z T G W).1 = RectCore.step c z T G W ∧
    (next m c z T G W).2 ≤ stage a b m r c :=
  ⟨(step_eq c z T G W).symm,afterSketch_le m c z T (RectCore.first T G W c).Q
    ho (RectCore.width_controls T G W c ho).1 (RectCore.first T G W c).width_le⟩

end Fast.RectRuntime
