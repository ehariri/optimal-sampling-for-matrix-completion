import Fast.Oriented
import Fast.ExpansionFrame
import Fast.CoeffTail

/-!
# Uniform moment bounds before the derivative weights

No auxiliary conditioning appears here. Every expectation in this file
uses the same product law, including all the powers and center marks.
The frame estimate uses the least matching size certified simultaneously
for all marks.
-/

noncomputable section
namespace Fast.Raw
open Finset TraceGraph Expansion Coefficients Oriented
open scoped Classical Matrix

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n k K : ℕ} {h p θ : ℝ} {u : Label n → E}

structure Model (𝕜 : Type) [RCLike 𝕜] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (u : Label n → E) (K : ℕ) (h p θ : ℝ) : Prop where
  family : Cycle.Family (fun j => Cycle.gram 𝕜 (u j)) h
  rank : (Module.finrank 𝕜 E : ℝ) ≤ (2*n:ℝ)*h
  hp : 0 < p
  hp' : p ≤ 1
  small : 32 * (K:ℝ) * (h/p) ≤ θ^2
  hθ : 0 ≤ θ
  hθ' : θ ≤ 1

def avg (p : ℝ) (f : Finset (Entry n) → 𝕜) : 𝕜 :=
  ∑ Ω, MaskAverage.weight p Ω • f Ω

theorem skeleton_size (t : TraceGraph.Tree) (hk : 0 < k) :
    TraceSize (Shape.tree t) k k (traceSkeleton t k) := by
  obtain ⟨_,_,hs,_,hQ⟩ := traceSkeleton_spec t hk
  obtain ⟨hd,_,hH⟩ := Shape.tree_counts t
  rw [mul_assoc 2] at hQ
  constructor
  · rw [hH]; omega
  · by_cases hh : 2 ≤ k
    · rw [if_pos hh] at hQ; exact Or.inr ⟨rfl,by omega⟩
    · exact Or.inl (by omega)
  · rw [hd,hs]
  · rw [hd,hs]; omega

theorem degree (t : TraceGraph.Tree) : 0 < (Shape.tree t).degree := by
  rw [(Shape.tree_counts t).1]
  have := t.size
  omega

theorem tree (H : Model 𝕜 u K h p θ) (o : Label n) (t : Node 𝕜 E)
    (hk : 0 < k) (ho : k = Comparison.order K (Shape.tree t.shape).degree)
    (hd : (Shape.tree t.shape).degree ≤ K) :
    ‖avg p (fun Ω => (((t.mat u (cross p Ω))ᴴ * t.mat u (cross p Ω))^k).trace)‖ *
      (Gain.gain (traceSkeleton t.shape k).Q : ℝ) ≤
      (2*n:ℝ) * (Oriented.base * θ)^(traceSkeleton t.shape k).s := by
  subst k
  obtain ⟨g,_,_,hg,_⟩ := traceSkeleton_spec t.shape hk
  have size := skeleton_size t.shape hk
  obtain ⟨w,hw,hc,he⟩ := tree_expansion u t hk
  have a := trace (m := 0) g le_rfl (lt_of_lt_of_le (by have := degree t.shape; positivity)
    size.lower) hg H.family (by positivity) H.rank o w hw hc H.hp H.hp' H.hθ H.hθ'
    (size.sample (degree t.shape) hd H.hp.le H.family.nonneg H.small)
  rw [pow_zero,mul_one] at a
  refine le_trans (le_of_eq ?_) a
  apply congrArg (· * _)
  apply congrArg (‖·‖)
  refine sum_congr rfl fun Ω _ => ?_
  apply congrArg (MaskAverage.weight p Ω • ·)
  convert he (cross p Ω) o using 1
  all_goals simp only [WordSum,factors,left,right] <;> congr!

def quota (v : Shape) (k : ℕ) := (k * Gain.heavy v.q + 1) / 2

theorem quota_match (v : Shape) (k : ℕ) : k * Gain.heavy v.q ≤ 2 * quota v k := by
  unfold quota; omega

theorem gain_mono {x y : ℕ} (hxy : x ≤ y) : Gain.gain x ≤ Gain.gain y :=
  (Nat.pow_le_pow_left (max_le_max le_rfl hxy) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.div_le_div_right (by omega)))

abbrev shape (ts : List (Node 𝕜 E)) := Shape.frame (ts.map Node.shape)

def blockValue (u : Label n → E) (o : Label n) (ts : List (Node 𝕜 E))
    (cs : List Center) (p : ℝ) (Ω : Finset (Entry n)) : 𝕜 :=
  (blocks (rowMatrix u ts (cross p Ω)) (gramBlock u) (cross p Ω) o cs).trace

theorem frame (H : Model 𝕜 u K h p θ) (o : Label n) (ts : List (Node 𝕜 E))
    (hk : 0 < k) (ho : k = Comparison.order K (shape ts).degree)
    (hd : 0 < (shape ts).degree) (hd' : (shape ts).degree ≤ K)
    (cs : List Center) (hl : cs.length = k) :
    ‖avg p (blockValue u o ts cs p)‖ * (Gain.gain (quota (shape ts) k) : ℝ) ≤
      (2*n:ℝ) * h^(cs.count .pin) *
        (Oriented.base^2 * θ)^(2*k*(shape ts).degree) := by
  subst k
  have ht : ts.map Node.shape ≠ [] := by
    intro ht
    unfold shape at hd
    simp [ht,Shape.frame] at hd
  have size := frame_size (ts.map Node.shape) cs hd
  rw [hl] at size
  have hm := size.matching
  have hq : quota (shape ts) cs.length ≤ (frameTrace (ts.map Node.shape) cs).Q := by
    rw [hl]
    unfold quota shape
    unfold shape at hm
    omega
  rw [hl] at hq
  have hg := frameTrace_size _ ht cs
  obtain ⟨g,_,_,_⟩ := frameTrace_spec (ts.map Node.shape) cs
  obtain ⟨w,hw,hc,he⟩ := frame_expansion u ts (cs := cs) (by intro e; simp [e] at hl; omega)

  have a := trace g (by norm_num) (lt_of_lt_of_le (Nat.mul_pos (by omega) hd)
    size.lower) hg H.family (by positivity) H.rank o w hw hc H.hp H.hp' H.hθ H.hθ'
    (size.sample hd hd' H.hp.le H.family.nonneg H.small)
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (gain_mono hq)) (norm_nonneg _)) ?_
  refine le_trans (le_of_eq ?_) (a.trans ?_)
  · apply congrArg (· * _)
    apply congrArg (‖·‖)
    refine sum_congr rfl fun Ω _ => ?_
    apply congrArg (MaskAverage.weight p Ω • ·)
    convert he (cross p Ω) o using 1
    all_goals simp only [WordSum,factors,left,right]
  · have hh := H.family.nonneg
    exact mul_le_mul_of_nonneg_left (Gain.occurrence_cost size.lower size.upper
      Oriented.base_one H.hθ H.hθ') (by positivity)


/-- This constant absorbs the sum over marked and unmarked diagonals. -/
def B : ℝ := 2 * Oriented.base^2

theorem B_ge : Oriented.base ≤ B := by
  unfold B
  nlinarith [Oriented.base_one]

theorem B_one : 1 ≤ B := Oriented.base_one.trans B_ge

theorem dominate {f : Finset (Entry n) → ℝ} {Z : Finset (Entry n) → 𝕜}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (c : ℝ)
    (hf : ∀ Ω, |f Ω|^(2*k) * c ≤ RCLike.re (Z Ω)) :
    moment p (2*k) f * c ≤ ‖avg p Z‖ := by
  refine le_trans ?_ (RCLike.re_le_norm _)
  change _ ≤ RCLike.reCLM _
  unfold moment MaskAverage.bernoulli avg
  rw [sum_mul,map_sum]
  apply sum_le_sum
  intro Ω _
  rw [map_smul,smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf Ω) (MaskAverage.weight_nonneg hp hp' _)

theorem sum_bound {J : Type} [Fintype J] (H : Model 𝕜 u K h p θ)
    (o : Label n) (ts : List (Node 𝕜 E)) (hk : 0 < k)
    (ho : k = Comparison.order K (shape ts).degree)
    (hd : 0 < (shape ts).degree) (hd' : (shape ts).degree ≤ K)
    (cs : J → List Center) (hl : ∀ i, (cs i).length = k) (m : ℕ)
    (hm : ∀ i, (cs i).count .pin = m) (hj : Fintype.card J ≤ 2^k) :
    ‖avg p (fun Ω => ∑ i, blockValue u o ts (cs i) p Ω)‖ *
      (Gain.gain (quota (shape ts) k) : ℝ) ≤
      (2*n:ℝ) * h^m * (B * θ)^(2*k*(shape ts).degree) := by
  let d := 2*k*(shape ts).degree
  have hkd : k ≤ d := by
    have a := Nat.mul_le_mul_left (2*k) hd
    unfold d; omega
  have he : avg p (fun Ω => ∑ i, blockValue u o ts (cs i) p Ω) =
      ∑ i, avg p (blockValue u o ts (cs i) p) := by
    unfold avg
    simp_rw [smul_sum]
    rw [sum_comm]
  rw [he]
  have hh := H.family.nonneg
  have ht := H.hθ
  let T := (2*n:ℝ) * h^m * (Oriented.base^2 * θ)^d
  have hT : 0 ≤ T := by unfold T; positivity
  refine le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)) ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _i : J, T := by
      apply sum_le_sum
      intro i _
      have ha := frame H o ts hk ho hd hd' (cs i) (hl i)
      rw [hm] at ha
      exact ha
    _ = (Fintype.card J : ℝ) * T := by simp
    _ ≤ 2^d * T := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hj.trans (Nat.pow_le_pow_right (by omega) hkd)) hT
    _ = _ := by unfold B T d; rw [mul_assoc 2 (Oriented.base^2),mul_pow 2]; ring

end Fast.Raw
