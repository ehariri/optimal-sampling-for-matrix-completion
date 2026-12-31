import Fast.CoeffMoment
import Fast.Comparison

/-!
# Fixed and simultaneous tails for comparison coefficients

The moment order depends on the degree, with K ≤ kd ≤ 2K. The bound
on the number of mask occurrences is therefore uniform in the degree.
Every test in the finite union uses the original Bernoulli law.
-/

open Finset
noncomputable section
namespace Fast.Coefficients
open MaskAverage Comparison

variable {I J : Type*} [Fintype I] {n K d k t : ℕ} {p α C B θ η : ℝ}

theorem order_pos (hK : 0 < K) (hd : 0 < d) : 0 < order K d :=
  Nat.ceil_pos.mpr (by positivity)

theorem order_lower (K : ℕ) (hd : 0 < d) : K ≤ order K d * d := by
  have h : (K:ℝ)/d ≤ (order K d:ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ (by positivity)] at h
  exact_mod_cast h

theorem order_upper (hd : 0 < d) (hd' : d ≤ K) : order K d * d ≤ 2*K := by
  have h : (order K d:ℝ) < (K:ℝ)/d + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)] at h
  have hd'' : (d:ℝ) ≤ (K:ℝ) := by exact_mod_cast hd'
  have : (order K d:ℝ) * (d:ℝ) ≤ 2 * K := by linarith
  exact_mod_cast this

theorem TraceSize.occurrences {u : Shape} {G : TraceGraph.Graph}
    (h : TraceSize u (order K u.degree) t G) (hd : 0 < u.degree) (hd' : u.degree ≤ K) :
    2*K ≤ G.s ∧ G.s ≤ 8*K := by
  have h₁ := h.lower
  have h₂ := h.upper
  rw [mul_assoc] at h₁
  rw [mul_assoc 2 (order K u.degree)] at h₂
  have := order_lower K hd
  have := order_upper hd hd'
  omega

theorem TraceSize.sample {u : Shape} {G : TraceGraph.Graph} {h : ℝ}
    (hG : TraceSize u (order K u.degree) t G) (hd : 0 < u.degree) (hd' : u.degree ≤ K)
    (hp : 0 ≤ p) (hh : 0 ≤ h) (hs : 32 * (K:ℝ) * (h/p) ≤ θ^2) :
    4 * (G.s:ℝ) * (h/p) ≤ θ^2 := by
  have hle : (G.s:ℝ) ≤ 8 * K := by exact_mod_cast (hG.occurrences hd hd').2
  exact (mul_le_mul_of_nonneg_right (by linarith : 4 * (G.s:ℝ) ≤ 32 * K)
    (div_nonneg hh hp)).trans hs

/-- One mask event, with its actual moment order and its root saving.
The threshold is η^d divided by t^(1/40), where t = k for a tree and
t = 1 for a frame. -/
theorem Expansion.markov {Y : Finset I → ℝ} {bad : Finset I → Prop}
    (h : Expansion p α C B θ n k t d Y) (hr : Rates p α C B θ)
    (hk : 0 < k) (ht : 0 < t) (hη : 0 < η) (hs : 32*C^2*B^2*θ ≤ η)
    (hb : ∀ Ω, bad Ω → η^d / Gain.root t ≤ |Y Ω|) :
    probability p bad ≤ (2*n:ℝ) / 2^(d*(2*k)) := by
  have ht' : 0 < Gain.root t := by unfold Gain.root; positivity
  have hm : 0 < 2*k := by omega
  have hθ := hr.theta_nonneg
  apply moment_tail hr.p_nonneg hr.p_le (fun Ω => abs_nonneg (Y Ω))
    (by positivity : 0 < η^d / Gain.root t) hb (2*k)
  change moment p (2*k) Y ≤ _
  rw [← lp_pow hr.p_nonneg hr.p_le hm]
  have hbase : 16*C^2*B^2*θ ≤ η/2 := by linarith
  have hnorm := (h.bound hr hk).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d)
      (by positivity)) ht'.le)
  have he : ((2*n:ℝ)^(1/(2*(k:ℝ)) : ℝ))^(2*k) = 2*n := by
    have e : ((2*k:ℕ):ℝ) = 2 * (k:ℝ) := by simp
    rw [one_div, ← e, Real.rpow_inv_natCast_pow (by positivity) hm.ne']
  apply (pow_le_pow_left₀ (lp_nonneg hr.p_nonneg hr.p_le Y) hnorm (2*k)).trans_eq
  rw [div_pow, mul_pow, he, div_pow, div_pow, div_pow, pow_mul 2]
  ring

theorem tail_cost (hn : 2 ≤ n) (hK : cutoff n ≤ K) (hkd : K ≤ k*d) :
    (2*n:ℝ) / 2^(d*(2*k)) ≤ 1/(n:ℝ)^30 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hle : K ≤ d*(2*k) := by
    rw [mul_comm d, mul_assoc]
    omega
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ ((n:ℝ)*n) * (n:ℝ)^30 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn' (by positivity)) (by positivity)
    _ = (n:ℝ)^32 := by ring
    _ ≤ (n:ℝ)^100 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ (2:ℝ)^K := cutoff_pow (by omega) hK
    _ ≤ (2:ℝ)^(d*(2*k)) := pow_le_pow_right₀ (by norm_num) hle

theorem Expansion.tail {Y : Finset I → ℝ} {bad : Finset I → Prop}
    (h : Expansion p α C B θ n (order K d) t d Y) (hr : Rates p α C B θ)
    (hn : 2 ≤ n) (hK : cutoff n ≤ K) (hd : 0 < d) (hd' : d ≤ K)
    (ht : 0 < t) (hη : 0 < η) (hs : 32*C^2*B^2*θ ≤ η)
    (hb : ∀ Ω, bad Ω → η^d / Gain.root t ≤ |Y Ω|) :
    probability p bad ≤ 1/(n:ℝ)^30 :=
  (h.markov hr (order_pos (hd.trans_le hd') hd) ht hη hs hb).trans
    (tail_cost hn hK (order_lower K hd))

theorem uniform (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : 2 ≤ n)
    (s : Finset J) (hc : s.card ≤ n^10) (bad : J → Finset I → Prop)
    {good : Finset I → Prop} (hcovers : ∀ Ω, (∀ j ∈ s, ¬ bad j Ω) → good Ω)
    (hb : ∀ j ∈ s, probability p (bad j) ≤ 1/(n:ℝ)^30) :
    probability p (fun Ω => ¬ good Ω) ≤ 1/(n:ℝ)^20 := by
  apply (failure_union hp hp' s bad ?_).trans
  · apply (sum_le_sum hb).trans
    rw [sum_const, nsmul_eq_mul]
    have h : (s.card : ℝ) ≤ (n:ℝ)^10 := by exact_mod_cast hc
    apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1/(n:ℝ)^30)).trans_eq
    have hn' : (0:ℝ) < n := by positivity
    field_simp
  · intro Ω h
    by_contra! h'
    exact h (hcovers Ω h')

/-- Union over heterogeneous tests. Neither the dimension of the norm
being tested nor its deterministic expansion must be common across tests. -/
theorem simultaneous (hr : Rates p α C B θ) (hn : 2 ≤ n) (hK : cutoff n ≤ K)
    (hη : 0 < η) (hs : 32*C^2*B^2*θ ≤ η)
    (s : Finset J) (hc : s.card ≤ n^10)
    (d t : J → ℕ) (Y : J → Finset I → ℝ) (hd : ∀ j ∈ s, 0 < d j ∧ d j ≤ K ∧ 0 < t j)
    (hex : ∀ j ∈ s, Expansion p α C B θ n (order K (d j)) (t j) (d j) (Y j))
    {good : Finset I → Prop}
    (hcovers : ∀ Ω, (∀ j ∈ s, |Y j Ω| ≤ η^(d j) / Gain.root (t j)) → good Ω) :
    probability p (fun Ω => ¬ good Ω) ≤ 1/(n:ℝ)^20 := by
  apply uniform hr.p_nonneg hr.p_le hn s hc
    (fun j Ω => η^(d j) / Gain.root (t j) < |Y j Ω|)
  · exact fun Ω h => hcovers Ω fun j hj => le_of_not_gt (h j hj)
  · intro j hj
    obtain ⟨hd₁,hd₂,ht⟩ := hd j hj
    exact (hex j hj).tail hr hn hK hd₁ hd₂ ht hη hs fun _ h => h.le

end Fast.Coefficients
