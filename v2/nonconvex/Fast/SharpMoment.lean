import Fast.SharpTwist
import Fast.AtomsTests

/-!
# Coordinate moments with the individual leverage

On every assignment in the anchored sum, the cyclic replacement produces
a common power of the leverage ratio. Its exponent dominates the number
of pins. Both the shape and the matching quota are unchanged.
-/
noncomputable section
namespace Fast.Sharp
open Finset TraceGraph Expansion Coefficients Oriented Raw
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {n k K : ℕ} {h p θ α C b : ℝ} {u : Label n → E}

theorem scaled_sum {G : Graph} {m : ℕ} (g : G.Good m)
    (o y : Label n) (w : Word ℂ E (Label n) G) (R : Slot ℂ E) {t : ℝ}
    (he : R.op * Cycle.gram ℂ (u y) * (Path.dual R).op = (t:ℂ) • Cycle.gram ℂ (u o))
    (ξ : Mask (Label n)) :
    WordSum g u (close R y w) ξ o = (t:ℂ)^hits w * WordSum g u w ξ o := by
  rw [WordSum,WordSum,Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  split_ifs with ha
  · have h' : R.op * Cycle.gram ℂ (u y) * (Path.dual R).op =
        (t:ℂ) • Cycle.gram ℂ (u (a 0)) := by rw [ha]; exact he
    rw [coefficient_close (P := fun j => Cycle.gram ℂ (u j)) (a:=a) h' w,mul_smul_comm]
  · rw [mul_zero]

theorem frame_blocks (H : Model ℂ u K h p θ) (hh : 0 < h) (o y : Label n)
    (hy : ‖u y‖^2 = h) (ho' : ‖u o‖^2 ≤ b) (hb : 0 < b) (hbh : b ≤ h)
    (ts : List (Node ℂ E))
    (hk : 0 < k) (ho : k = Comparison.order K (shape ts).degree)
    (hd : 0 < (shape ts).degree) (hd' : (shape ts).degree ≤ K)
    (cs : List Center) (hl : cs.length = k) :
    ‖avg p (blockValue u o ts cs p)‖ * (Gain.gain (quota (shape ts) k) : ℝ) ≤
      (2*n:ℝ) * b^(cs.count .pin) *
        (Oriented.base^2 * θ)^(2*k*(shape ts).degree) := by
  subst k
  have ht : ts.map Node.shape ≠ [] := by
    intro ht
    unfold shape at hd
    simp only [ht,Shape.frame] at hd
    exact (Nat.lt_irrefl 0) hd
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
  obtain ⟨w,hw,hpins,hc,he⟩ := anchored_expansion u ts (cs := cs)
    (by intro e; rw [e,List.length_nil] at hl; omega)
  obtain ⟨R,hR⟩ := contract (v:=u y) ho' hb (by rwa [hy])
  rw [hy] at hR
  let w' := close R y w
  have hw' : w'.length = (frameTrace (ts.map Node.shape) cs).n + cs.count .pin :=
    (word_length ..).trans hw
  have hc' : ∀ z, z ≠ 0 → z ∈ Cycle.support w' := fun z hz =>
    word_cover _ _ _ _ z hz (hc z hz)
  have a := Oriented.trace g (by norm_num) (lt_of_lt_of_le (Nat.mul_pos (by omega) hd)
    size.lower) hg H.family (by positivity) H.rank o w' hw' hc' H.hp H.hp' H.hθ H.hθ'
    (size.sample hd hd' H.hp.le H.family.nonneg H.small)
  have heq : avg p (fun Ω => WordSum g u w' (cross p Ω) o) =
      ((h/b:ℝ):ℂ)^hits w * avg p (blockValue u o ts cs p) := by
    unfold avg
    rw [mul_sum]
    apply sum_congr rfl
    intro Ω _
    dsimp only [w',blockValue]
    rw [scaled_sum g o y w R hR,he,mul_smul_comm]
  have a : ‖avg p (fun Ω => WordSum g u w' (cross p Ω) o)‖ *
      (Gain.gain (frameTrace (ts.map Node.shape) cs).Q : ℝ) ≤
      2*n*h^(cs.count .pin) * (Oriented.base*θ)^(frameTrace (ts.map Node.shape) cs).s := by
    simpa only [avg,WordSum,factors,left,right] using a
  rw [heq,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at a
  apply le_of_mul_le_mul_left _ (pow_pos (div_pos hh hb) (cs.count .pin))
  rw [← mul_assoc]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ ((one_le_div hb).mpr hbh) hpins) (norm_nonneg _))
    (Nat.cast_le.mpr (gain_mono hq)) (by positivity) (by positivity)) (a.trans ?_)
  rw [← mul_assoc,← mul_assoc,mul_comm _ ((2:ℝ)*n),mul_assoc ((2:ℝ)*n) ((h/b)^_),← mul_pow,
    div_mul_cancel₀ _ hb.ne']
  exact mul_le_mul_of_nonneg_left (Gain.occurrence_cost size.lower size.upper
    Oriented.base_one H.hθ H.hθ') (by positivity)

variable {J : Type} [Fintype J] {W : Matrix (Label n) J ℂ}

theorem frame_raw (H : Model ℂ u K h p θ) (hh : 0 < h) (o y : Label n)
    (hy : ‖u y‖^2 = h) (ho' : ‖u o‖^2 ≤ b) (hb : 0 < b) (hbh : b ≤ h)
    (ts : List (Node ℂ E)) (hk : 0 < k)
    (ho : k = Comparison.order K (shape ts).degree)
    (hd : 0 < (shape ts).degree) (hd' : (shape ts).degree ≤ K)
    (hW : W * Wᴴ = gramBlock u) :
    moment p (2*k) (value u W ts o b p .coord) * (Gain.gain (quota (shape ts) k) : ℝ) ≤
      (2*n:ℝ) * (B * θ)^(2*k*(shape ts).degree) := by
  have bound := frame_blocks H hh o y hy ho' hb hbh ts hk ho hd hd'
    (List.replicate k .pin) (List.length_replicate ..)
  simp only [List.count_replicate,if_true,beq_self_eq_true] at bound
  have hf (Ω : Finset (Entry n)) :
      |value u W ts o b p .coord Ω|^(2*k) * b^k ≤
        RCLike.re (blockValue u o ts (List.replicate k .pin) p Ω) := by
    have hq := eval_trace H.hp hb o Ω .coord hk (rowMatrix u ts (cross p Ω) * W)
    have hn : List.replicate k Center.pin ≠ [] := by
      intro he
      have he' := congrArg List.length he
      rw [List.length_replicate,List.length_nil] at he'
      omega
    have e := trace_thin (rowMatrix u ts (cross p Ω)) W (cross p Ω) o hn
    rw [hW] at e
    simp only [Raw.count,if_true,choices,reduceCtorEq,if_false,sum_singleton,pattern,e] at hq
    exact hq
  have he := dominate H.hp.le H.hp' _ hf
  apply (mul_le_mul_iff_left₀ (pow_pos hb k)).mp
  rw [mul_right_comm,mul_right_comm ((2:ℝ)*n)]
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans (bound.trans ?_)
  have hθ := H.hθ
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right ?_ hθ) _) (by positivity)
  unfold B
  linarith [sq_nonneg Oriented.base]

theorem frame_term (H : Model ℂ u K h p θ) (hh : 0 < h)
    (o y : Label n) (hy : ‖u y‖^2 = h) (ho' : ‖u o‖^2 ≤ b) (hb : 0 < b) (hbh : b ≤ h)
    (ts : List (Node ℂ E)) (hk : 0 < k)
    (ho : k = Comparison.order K (semantic ts).degree)
    (hd : 0 < (semantic ts).degree) (hd' : (semantic ts).degree ≤ K)
    (hW : W * Wᴴ = gramBlock u)
    {c : Fin (semantic ts).degree → ℝ}
    (hc : ∀ i, |c i| ≤ C^((semantic ts).q i + 1) *
      (((semantic ts).q i).factorial : ℝ)^α) :
    Term p α C B θ n k 1 (semantic ts)
      (fun Ω => (∏ i, c i) * value u W ts o b p .coord Ω) := by
  rw [semantic, Shape.realFrame_degree] at ho hd hd'
  refine Term.raw (Q := quota (shape ts) k) ?_ ?_ hc
  · rw [semantic,Shape.realFrame_degree]
    exact Sharp.frame_raw H hh o y hy ho' hb hbh ts hk ho hd hd' hW
  · rw [semantic, Shape.realFrame_heavy]
    exact quota_match ..

open Atoms
variable {s : Shape} {X : Rand n}

theorem forest (H : Raw.Model ℂ u K h p θ) (hh : 0 < h) (hC : 0 ≤ C)
    (o y : Label n) (hy : ‖u y‖^2 = h) (ho' : ‖u o‖^2 ≤ b) (hb : 0 < b) (hbh : b ≤ h)
    (hk : 0 < k) (ho : k = Comparison.order K s.degree)
    (hd : 0 < s.degree) (hd' : s.degree ≤ K) (hx : X ∈ Forest u p C α s)
    (hW : W * Wᴴ = gramBlock u) :
    Term p α C Raw.B θ n k 1 s
      (fun Ω => Raw.eval o b .coord (cross p Ω) (X Ω * W)) := by
  let L := test W o p b .coord
  have hm (y z : Rand n) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (_ : a+b = 1) (Ω : Finset (Entry n)) :
      |‖L Ω ((a • y + b • z) Ω)‖| ≤ a * ‖L Ω (y Ω)‖ + b * ‖L Ω (z Ω)‖ := by
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
    change |‖((L Ω).restrictScalars ℝ) (a • y Ω + b • z Ω)‖| ≤ _
    rw [map_add,map_smul,map_smul]
    exact mix_norm _ _ _ _ ha hb
  have e (Ω) : Raw.eval o b .coord (cross p Ω) (X Ω * W) = ‖L Ω (X Ω)‖ :=
    (test_apply ..).symm
  simp_rw [e]
  refine Mixtures.via_hull hx (fun y Ω => ‖L Ω (y Ω)‖)
    (continuous_pi fun Ω => ((L Ω).continuous.comp (continuous_apply Ω)).norm) hm ?_

  intro Y hy
  rcases hy with rfl|⟨ts,rfl,z,hz,he⟩
  · simpa using (Term.zero (I := Entry n) (p := p) (α := α) (C := C)
      (B := Raw.B) (θ := θ) (n := n) (k := k) (t := 1) (u := s))
  refine Term.dominated (Sharp.frame_term H hh o y hy ho' hb hbh ts hk ho hd hd' hW
    (local_cost hC α (Raw.semantic ts))) ?_
  intro Ω
  dsimp only
  rw [he,map_smul,norm_smul,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans ?_
  change cost C α (Raw.semantic ts) * ‖test W o p b .coord Ω _‖ ≤ _
  rw [test_apply]
  exact le_abs_self _

end Fast.Sharp
