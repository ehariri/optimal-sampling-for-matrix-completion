import MatrixCompletion.HigherFixedUpper

/-! # Rates with strict slack in leverage information -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Real

def frIID (n m r : ℕ) (α δ : ℝ) : ℝ :=
  if -log (1-δ) ≤ (r:ℝ)*n then
    (n:ℝ)*min (α*r) (m:ℝ)*(1+log (((r:ℝ)*n)/(-log (1-δ))))
  else max ((r:ℝ)*n) ((n:ℝ)*min (α*r) (m:ℝ)*(1-δ)^((1:ℝ)/((r:ℝ)*n)))

def frSucc (n m r : ℕ) (α δ : ℝ) : ℝ :=
  min ((n:ℝ)*m) (frIID n m r α δ)

def frBern (n m r : ℕ) (α δ : ℝ) : ℝ :=
  if -log (1-δ) ≤ (r:ℝ)*n then frSucc n m r α δ
  else (n:ℝ)*min (α*r) (m:ℝ)*(1-δ)^((1:ℝ)/((r:ℝ)*n))

def frSmall (n m r : ℕ) (α δ : ℝ) : ℝ :=
  max ((r:ℝ)*n) (max ((1-δ)^((1:ℝ)/r)*((n:ℝ)*min (α*r) (m:ℝ)))
    (sqrt ((1-δ)^((1:ℝ)/r)*((m:ℝ)*min (α*r) (n:ℝ))*((n:ℝ)*min (α*r) (m:ℝ)))))

def frFixed (n m r : ℕ) (α δ : ℝ) : ℝ :=
  if -log (1-δ) ≤ (r:ℝ) then
    min ((n:ℝ)*m) ((n:ℝ)*min (α*r) (m:ℝ)*(1+log ((r:ℝ)/(-log (1-δ)))))
  else frSmall n m r α δ
end
end MatrixCompletion.Nonadaptive
