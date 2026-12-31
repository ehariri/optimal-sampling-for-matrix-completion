import Fast.Recovery

/-!
# A mask-independent finite list of possible initial scales

For each fixed target M, membership in the list holds on the tangent RIP
event. This permits selecting the comparison estimate after computing
the initial scale, without any fresh mask or union over iteration times.
-/

open Fast.Recovery Fast.Transport Finset
noncomputable section
namespace Fast.Comparison

variable {n : ℕ}

def doublings (n : ℕ) := ⌈Real.log (2*n*Real.sqrt n) / Real.log 2⌉₊

theorem doublings_cover (hn : 0 < n) :
    2*n*Real.sqrt n ≤ (2:ℝ)^doublings n := by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, ← div_le_iff₀ (Real.log_pos (by norm_num))]
  exact Nat.le_ceil _

def scaleList (M : Mat n) : Finset ℝ :=
  (((univ : Finset (Entry n)) ×ˢ range (doublings n + 1)).image
    (fun z => |M z.1| * 2^z.2)).filter (fun a => ‖M‖ ≤ a ∧ a ≤ 5 * ‖M‖)

theorem scaleList_card (M : Mat n) :
    (scaleList M).card ≤ n^2 * (doublings n + 1) := by
  apply (card_filter_le _ _).trans
  apply card_image_le.trans
  simp [card_product, Entry, sq]

variable [NeZero n]

theorem observed_norm_le_peak (B : Mat n) (he : 0 ≤ peak B) :
    ‖B‖ ≤ n * peak B := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow]
  have hb (i : Entry n) : ‖B i‖^2 ≤ (peak B)^2 := by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (show |B i| ≤ peak B from le_sup' (fun j => |B j|) (mem_univ i)) 2
  apply (sum_le_sum (s := univ) (fun i _ => hb i)).trans_eq
  simp [Entry, nsmul_eq_mul, sq]

theorem peak_entry {Ω : Finset (Entry n)} {M : Mat n} (he : 0 < peak (observe Ω M)) :
    ∃ i, i ∈ Ω ∧ |M i| = peak (observe Ω M) := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => |(observe Ω M) i|)
  change peak (observe Ω M) = _ at hi
  by_cases hm : i ∈ Ω
  · exact ⟨i, hm, by simpa [observe, hm] using hi.symm⟩
  · have hzero : peak (observe Ω M) = 0 := by rw [hi]; simp [observe, hm]
    exact (he.ne' hzero).elim

theorem doubling_budget {p : ℝ} (hp : 0 < p) (hinv : 1/p ≤ n)
    (B : Mat n) (he : 0 ≤ peak B) :
    2 * (‖B‖ / Real.sqrt p) ≤ peak B * 2^doublings n := by
  have hs : 1 / Real.sqrt p ≤ Real.sqrt n := by
    simpa [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1)] using Real.sqrt_le_sqrt hinv
  calc
    _ = 2 * (‖B‖ * (1 / Real.sqrt p)) := by ring
    _ ≤ 2 * (n * peak B * Real.sqrt n) := mul_le_mul_of_nonneg_left
      (mul_le_mul (observed_norm_le_peak B he) hs (by positivity) (by positivity)) (by norm_num)
    _ = peak B * (2*n*Real.sqrt n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (doublings_cover (Nat.pos_of_ne_zero (NeZero.ne n))) he

theorem initial_mem_scaleList {Ω : Finset (Entry n)} {p δ : ℝ}
    {M : Mat n} {T : Submodule ℝ (Mat n)}
    (hp : 0 < p) (hp' : p ≤ 1) (hinv : 1 / p ≤ n)
    (hr : RIP (sampler Ω p) T δ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4)
    (ht : M ∈ T) (hm : M ≠ 0) :
    initial p (observe Ω M) ∈ scaleList M := by
  obtain ⟨he, h₁, h₂⟩ := initial_bounds hp hp' hr hδ hδ' ht hm
  obtain ⟨i, _, hi⟩ := peak_entry he
  have hcap := doubling_budget hp hinv _ he.le
  have hex : ∃ j : ℕ, 2 * (‖observe Ω M‖ / Real.sqrt p) ≤ peak (observe Ω M) * 2^j :=
    ⟨_, hcap⟩
  apply mem_filter.mpr
  refine ⟨?_, h₁, h₂⟩
  unfold initial
  rw [dif_pos he]
  apply mem_image.mpr
  refine ⟨(i, Nat.find hex), mem_product.mpr ⟨mem_univ _, mem_range.mpr ?_⟩, ?_⟩
  · exact Nat.lt_succ_of_le (Nat.find_min' _ hcap)
  · simp only [hi]

end Fast.Comparison
