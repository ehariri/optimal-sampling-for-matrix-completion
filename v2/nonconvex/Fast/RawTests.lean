import Fast.Raw
import Fast.RealizeShape
import Fast.ExpansionNorm

/-! Operator tests on actual products of masked nodes. -/
noncomputable section
namespace Fast.Raw
open Finset TraceGraph Expansion Coefficients Oriented
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n k K : ℕ} {h p θ α C : ℝ} {u : Label n → E}

theorem tree_term (H : Model 𝕜 u K h p θ) (o : Label n) (t : Node 𝕜 E)
    (hk : 0 < k) (ho : k = Comparison.order K t.semantic.degree)
    (hd : t.semantic.degree ≤ K)
    {c : Fin t.semantic.degree → ℝ}
    (hc : ∀ i, |c i| ≤ C^(t.semantic.q i + 1) *
      ((t.semantic.q i).factorial : ℝ)^α) :
    Term p α C B θ n k k t.semantic
      (fun Ω => (∏ i, c i) * ‖t.mat u (cross p Ω)‖) := by
  have ht : TraceSize t.semantic k k (traceSkeleton t.shape k) := by
    obtain ⟨hm,he,hl,hu⟩ := skeleton_size t.shape hk
    refine ⟨?_,he,?_,?_⟩
    · rw [Node.semantic,Shape.realTree_heavy]; exact hm
    · rw [Node.semantic,Shape.realTree_degree]; exact hl
    · rw [Node.semantic,Shape.realTree_degree]; exact hu
  rw [Node.semantic,Shape.realTree_degree] at ho hd
  apply Term.atom ht hc
  have a := tree H o t hk ho hd
  have hf (Ω : Finset (Entry n)) : |‖t.mat u (cross p Ω)‖|^(2*k) * 1 ≤
      RCLike.re (((t.mat u (cross p Ω))ᴴ * t.mat u (cross p Ω))^k).trace := by
    rw [abs_of_nonneg (norm_nonneg _),mul_one]
    convert norm_pow_le_trace (t.mat u (cross p Ω)) hk using 1
    congr!
  have h1 := dominate H.hp.le H.hp' 1 hf
  rw [mul_one] at h1
  refine le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) (a.trans ?_)
  have hx := H.hθ
  have hb : 0 ≤ Oriented.base := le_trans zero_le_one Oriented.base_one
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right B_ge H.hθ) _) (by positivity)

variable {J : Type} [Fintype J] {W : Matrix (Label n) J 𝕜}

inductive Test
  | all | coord | sample
  deriving DecidableEq

def eval (o : Label n) (h : ℝ) (a : Test) (ξ : Mask (Label n))
    (M : Matrix (Label n) J 𝕜) : ℝ :=
  match a with
  | .all => ‖M‖
  | .coord => ‖pinned M o‖ / Real.sqrt h
  | .sample => ‖sampled M ξ o‖

def count (a : Test) (k : ℕ) := if a = .coord then k else 0

def choices (a : Test) (k : ℕ) : Finset (Fin k → Bool) :=
  if a = .sample then univ else {fun _ => false}

def pattern (a : Test) (k : ℕ) (i : Fin k → Bool) : List Center :=
  match a with
  | .all => List.replicate k .plain
  | .coord => List.replicate k .pin
  | .sample => marks i

theorem pattern_len (a : Test) (k : ℕ) (i : Fin k → Bool) :
    (pattern a k i).length = k := by cases a <;> simp [pattern]

theorem pattern_pin (a : Test) (k : ℕ) (i : Fin k → Bool) :
    (pattern a k i).count .pin = count a k := by
  cases a <;> simp [pattern,count,List.count_replicate]

theorem nonneg (hp : 0 < p) (Ω : Finset (Entry n)) (o x : Label n) :
    0 ≤ 1 + (cross p Ω).val o x := by
  simp only [cross,MaskAverage.xi]
  split_ifs <;> linarith [one_div_pos.mpr hp]

theorem plain_or_coord {X : Type} [Fintype X] (A : Matrix X J 𝕜)
    (ξ : Mask X) (o : X) (a : Center) :
    ((List.replicate k a).map (thin A ξ o)).prod = (thin A ξ o a)^k := by
  simp

theorem eval_trace (hp : 0 < p) (hh : 0 < h)
    (o : Label n) (Ω : Finset (Entry n)) (a : Test)
    (hk : 0 < k) (M : Matrix (Label n) J 𝕜) :
    |eval o h a (cross p Ω) M|^(2*k) * h^(count a k) ≤
      RCLike.re (∑ i ∈ choices a k,
        (((pattern a k i).map (thin M (cross p Ω) o)).prod).trace) := by
  cases a with
  | all =>
    have l := norm_pow_le_trace M hk
    rw [plain_gram M (cross p Ω) o] at l
    simpa [choices,eval,count,pattern] using l
  | coord =>
    have l := norm_pow_le_trace (pinned M o) hk
    rw [pin_gram M (cross p Ω) o] at l
    simp only [choices,reduceCtorEq,if_false,sum_singleton,pattern,plain_or_coord,eval,
      abs_of_nonneg (show 0 ≤ ‖pinned M o‖ / Real.sqrt h by positivity),count,if_true,
      div_pow,pow_mul (Real.sqrt h),Real.sq_sqrt hh.le,div_mul_cancel₀ _ (pow_pos hh k).ne']
    exact l
  | sample =>
    have l := norm_pow_le_trace (sampled M (cross p Ω) o) hk
    rw [sample_gram M _ _ (nonneg hp Ω o),sampled_matrix] at l
    simpa [choices,eval,count,pattern] using l

def value (u : Label n → E) (W : Matrix (Label n) J 𝕜) (ts : List (Node 𝕜 E))
    (o : Label n) (h p : ℝ) (a : Test) (Ω : Finset (Entry n)) :=
  eval o h a (cross p Ω) (rowMatrix u ts (cross p Ω) * W)

/-- The operator, normalized row and sampled operator all obey the same
moment estimate. In particular the sampled operator uses the very mask
used to construct the matrix to which it is applied. -/
theorem frame_raw (H : Model 𝕜 u K h p θ) (hh : 0 < h)
    (o : Label n) (ts : List (Node 𝕜 E)) (hk : 0 < k)
    (ho : k = Comparison.order K (shape ts).degree)
    (hd : 0 < (shape ts).degree) (hd' : (shape ts).degree ≤ K)
    (hW : W * Wᴴ = gramBlock u) (a : Test) :
    moment p (2*k) (value u W ts o h p a) * (Gain.gain (quota (shape ts) k) : ℝ) ≤
      (2*n:ℝ) * (B * θ)^(2*k*(shape ts).degree) := by
  let cs (i : ↥(choices a k)) := pattern a k i.val
  have hj : Fintype.card ↥(choices a k) ≤ 2^k := by
    simpa using (Fintype.card_subtype_le (fun i : Fin k → Bool => i ∈ choices a k))
  have bound := sum_bound H o ts hk ho hd hd' cs (fun _ => pattern_len ..) (count a k)
    (fun _ => pattern_pin ..) hj

  have hf (Ω : Finset (Entry n)) :
      |value u W ts o h p a Ω|^(2*k) * h^(count a k) ≤
        RCLike.re (∑ i, blockValue u o ts (cs i) p Ω) := by
    refine le_trans (eval_trace H.hp hh o Ω a hk (rowMatrix u ts (cross p Ω) * W)) ?_
    apply le_of_eq
    congr 1
    rw [← Finset.sum_attach]
    apply sum_congr (by simp) 
    intro i _
    have hne : cs i ≠ [] := by
      have : (cs i).length = k := pattern_len ..
      intro h0; simp [h0] at this; omega
    have e := trace_thin (rowMatrix u ts (cross p Ω)) W (cross p Ω) o hne
    rw [hW] at e
    exact e
  have he := dominate H.hp.le H.hp' _ hf
  apply (mul_le_mul_iff_left₀ (pow_pos hh (count a k))).mp
  rw [mul_right_comm,mul_right_comm ((2:ℝ)*n)]
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans bound

abbrev semantic (ts : List (Node 𝕜 E)) := Shape.realFrame (ts.map Node.shape)

theorem frame_term (H : Model 𝕜 u K h p θ) (hh : 0 < h)
    (o : Label n) (ts : List (Node 𝕜 E)) (hk : 0 < k)
    (ho : k = Comparison.order K (semantic ts).degree)
    (hd : 0 < (semantic ts).degree) (hd' : (semantic ts).degree ≤ K)
    (hW : W * Wᴴ = gramBlock u) (a : Test)
    {c : Fin (semantic ts).degree → ℝ}
    (hc : ∀ i, |c i| ≤ C^((semantic ts).q i + 1) *
      (((semantic ts).q i).factorial : ℝ)^α) :
    Term p α C B θ n k 1 (semantic ts)
      (fun Ω => (∏ i, c i) * value u W ts o h p a Ω) := by
  rw [semantic, Shape.realFrame_degree] at ho hd hd'
  refine Term.raw (Q := quota (shape ts) k) ?_ ?_ hc
  · rw [semantic,Shape.realFrame_degree]
    exact frame_raw H hh o ts hk ho hd hd' hW a
  · rw [semantic, Shape.realFrame_heavy]
    exact quota_match ..

end Fast.Raw
