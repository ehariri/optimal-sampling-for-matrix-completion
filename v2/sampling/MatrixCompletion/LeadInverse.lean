import MatrixCompletion.CutClassification

/-! # Inverting a leading success term near zero -/

namespace MatrixCompletion.Nonadaptive
open Filter Topology

/-- At any fixed positive multiple of the predicted budget, the ratio of
achievable to requested success tends to that multiple raised to degree d. -/
private theorem lead_rescale {d : ℕ} {H c : ℝ} (hd : 0 < d) (hp : 0 < H)
    (hc : 0 < c) (V : ℝ → ℝ)
    (lim : Tendsto (fun b => V b / b^d) (𝓝[>] 0) (𝓝 H)) :
    Tendsto (fun q => V (c * (q/H)^((1:ℝ)/d)) / q) (𝓝[>] 0) (𝓝 (c^d)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have pos : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q := self_mem_nhdsWithin
  have idlim : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have small : Tendsto (fun q : ℝ => c * (q/H)^((1:ℝ)/d)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have e : 0 < (1:ℝ)/d := by positivity
      simpa only [zero_div, Real.zero_rpow e.ne', mul_zero] using
        (((idlim.div_const H).rpow_const (Or.inr e.le)).const_mul c)
    · filter_upwards [pos] with q hq
      exact mul_pos hc (Real.rpow_pos_of_pos (div_pos hq hp) _)
  have adj := (lim.comp small).mul_const (c^d/H)
  rw [mul_div_cancel₀ _ hp.ne'] at adj
  refine adj.congr' ?_
  filter_upwards [pos] with q hq
  simp only [Function.comp_apply, mul_pow, ← Real.rpow_mul_natCast (div_pos hq hp).le,
    div_mul_cancel₀ _ hd'.ne', Real.rpow_one]
  field_simp

/-- Strict success and failure tests determine the leading inverse term.
Neither continuity of the threshold nor attainment at equality is required. -/
theorem lead_inverse {n m r d : ℕ} {H : ℝ} (_hr : 0 < r) (_hrm : r ≤ m) (_hmn : m ≤ n)
    (hd : 0 < d) (hp : 0 < H) (V : ℝ → ℝ)
    (pass : ∀ b q : ℝ, 0 < b → 0 ≤ q → q ≤ 1 → q < V b → budget .bernoulli n m r (1-q) ≤ b)
    (fail : ∀ b q : ℝ, 0 < b → 0 ≤ q → q ≤ 1 → V b < q → b < budget .bernoulli n m r (1-q))
    (lim : Tendsto (fun b => V b / b^d) (𝓝[>] 0) (𝓝 H)) :
    Tendsto (fun q => budget .bernoulli n m r (1-q) / (q/H)^((1:ℝ)/d)) (𝓝[>] 0) (𝓝 1) := by
  have pos : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q := self_mem_nhdsWithin
  have small : ∀ᶠ q : ℝ in 𝓝[>] 0, q < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨c, h, hc⟩ := exists_between (max_lt ha zero_lt_one)
    obtain ⟨ac, cp⟩ := max_lt_iff.mp h
    have bound := (lead_rescale hd hp cp V lim).eventually_lt_const
      (pow_lt_one₀ cp.le hc hd.ne')
    filter_upwards [pos, small, bound] with q hq hu lower
    have rp := Real.rpow_pos_of_pos (div_pos hq hp) ((1:ℝ)/d)
    exact ac.trans ((lt_div_iff₀ rp).mpr
      (fail _ q (mul_pos cp rp) hq.le hu.le ((div_lt_one hq).mp lower)))
  · intro a ha
    obtain ⟨c, hc, ca⟩ := exists_between ha
    have cp := zero_lt_one.trans hc
    have bound := (lead_rescale hd hp cp V lim).eventually_const_lt (one_lt_pow₀ hc hd.ne')
    filter_upwards [pos, small, bound] with q hq hu upper
    have rp := Real.rpow_pos_of_pos (div_pos hq hp) ((1:ℝ)/d)
    exact lt_of_le_of_lt ((div_le_iff₀ rp).mpr
      (pass _ q (mul_pos cp rp) hq.le hu.le ((one_lt_div hq).mp upper))) ca

end MatrixCompletion.Nonadaptive
