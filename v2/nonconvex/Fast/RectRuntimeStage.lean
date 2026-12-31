import Fast.RectRuntime
import Fast.RuntimeTrace

/-!
# Arithmetic at the actual rectangular widths

The dimensions l and q are those of the compressed matrix. The two
Jacobi computations use a common iteration cap and distinct active
dimensions. The final two widths i and j are zero on a reset.
The product absorbing the middle factor is charged at the end of
the step to the dense allowance in the residual schedule.
-/

noncomputable section
namespace Fast.RectRuntime
open Runtime (dense quantize activeJacobi qr scalar)

variable {a b m r c old l q kr kl i j d : ℕ}

/-- Form DᵀD + I for an l-by-q matrix and invert it. -/
def gram (l q : ℕ) :=
  dense q l q + q + 2*q*q + q*(q + 2*q + q*(2*(2*q)))

theorem gram_le (hl : l ≤ d) (hq : q ≤ d) :
    gram l q ≤ Runtime.gramInverse d := by
  unfold gram Runtime.gramInverse dense
  gcongr

def small (d c l q kr kl i j : ℕ) :=
  (gram l q + activeJacobi d c q) + (gram q l + activeJacobi d c l) +
  (dense l q kr + qr l kr + (dense q l kl + qr q kl)) +
  q*scalar c + q*q + dense q q q +
  2*dense l q q + l*q + (dense l q j + dense i l j)

theorem small_le (hl : l ≤ d) (hq : q ≤ d) (hkr : kr ≤ d) (hkl : kl ≤ d)
    (hi : i ≤ d) (hj : j ≤ d) :
    small d c l q kr kl i j ≤ Runtime.core d c := by
  have h₁ := gram_le hl hq
  have h₂ := gram_le hq hl
  apply le_trans _ (Runtime.sizedCore_le (c := c) hq hl hkr hkl)
  unfold small Runtime.sizedCore
  rw [show 2*dense d d d = dense d d d + dense d d d from two_mul _]
  rw [show 2*dense l q q = dense l q q + dense l q q from two_mul _]
  unfold dense qr
  gcongr

/-- The two start blocks run through the same sequence of powers.
The final transpose product is also the input for the second QR. -/
def sizedStage (a b m r c old l q kr kl i j : ℕ) :=
  (dense l i j + 1 + m*(2*old+2)) + b*r*quantize c +
  (100*c+1)*block a b m old (r+old) + (100*c)*block b a m old (r+old) +
  qr a (r+old) + block b a m old l + qr b l + dense l b q +
  small (2*r) c l q kr kl i j + dense a l j + dense b q j + i*j + 4

theorem sizedStage_le (ho : old ≤ r) (hl : l ≤ 2*r) (ha : l ≤ a) (hq : q ≤ 2*r)
    (hkr : kr ≤ 2*r) (hkl : kl ≤ 2*r) (hi : i ≤ r) (hj : j ≤ r) :
    sizedStage a b m r c old l q kr kl i j ≤ stage a b m r c := by
  have he : r+old ≤ 2*r := by omega
  have hi' : i ≤ 2*r := by omega
  have hj' : j ≤ 2*r := by omega
  have hs := small_le (c := c) hl hq hkr hkl hi' hj'
  simp only [sizedStage,stage]
  unfold Runtime.correct block dense qr
  gcongr

end Fast.RectRuntime
