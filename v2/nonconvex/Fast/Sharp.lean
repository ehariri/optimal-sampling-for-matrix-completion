import Fast.SumsInputs
import Fast.SharpDetBase
import Fast.SharpMoment

/-!
# Local leverage tests of the actual update coefficients

The frame is Parseval, hence its maximal row energy is at least the
normalization floor. The moment comparison at that maximum therefore
works simultaneously for all the desired individual scales and with
the original moment constants.
-/
noncomputable section
namespace Fast.Sharp
open Fast.RawFrames Comparison Windows Numerics Recovery Coefficients Isometry Sums Oriented
open Comparison.Canonical
open scoped Classical Matrix Matrix.Norms.L2Operator InnerProductSpace

variable {n r K : ℕ} {M : MatrixCompletion.Mat n n}
    {S : MatrixCompletion.CompactSVD M r} {Q : Jets n} {C μ p a θ : ℝ}

theorem leverage_eq (S : MatrixCompletion.CompactSVD M r) (i : Label n) :
    ‖u S i‖^2 = Sum.elim (fun j => ∑ k, S.U j k ^ 2) (fun j => ∑ k, S.V j k ^ 2) i := by
  rw [row_eq,norm_embed,norm_sq_halves,first_block,second_block]
  cases i with
  | inl i =>
    have h₁ : first n (EuclideanSpace.single (halves n (.inl i)) 1) = EuclideanSpace.single i 1 := by
      ext j
      change EuclideanSpace.single _ (1:ℝ) (halves n (.inl j)) = _
      simp [EuclideanSpace.single_apply]
    have h₂ : second n (EuclideanSpace.single (halves n (.inl i)) 1) = 0 := by
      ext j
      change EuclideanSpace.single _ (1:ℝ) (halves n (.inr j)) = 0
      simp [EuclideanSpace.single_apply]
    rw [h₁,h₂,map_zero,norm_zero,norm_row]
    simp
  | inr i =>
    have h₁ : first n (EuclideanSpace.single (halves n (.inr i)) 1) = 0 := by
      ext j
      change EuclideanSpace.single _ (1:ℝ) (halves n (.inl j)) = 0
      simp [EuclideanSpace.single_apply]
    have h₂ : second n (EuclideanSpace.single (halves n (.inr i)) 1) = EuclideanSpace.single i 1 := by
      ext j
      change EuclideanSpace.single _ (1:ℝ) (halves n (.inr j)) = _
      simp [EuclideanSpace.single_apply]
    rw [h₁,h₂,map_zero,norm_zero,norm_row]
    simp

theorem energy (S : MatrixCompletion.CompactSVD M r) :
    ∑ i, ‖u S i‖^2 = 2*(r:ℝ) := by
  have col (j : Label r) : ∑ i, ‖u S i j‖^2 = 1 := by
    simpa [EuclideanSpace.inner_single_right] using bessel S (EuclideanSpace.single j 1)
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  simp only [col,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Label,Fintype.card_sum,
    Fintype.card_fin,Nat.cast_add]
  ring

variable [NeZero n]

theorem at_max (H : Raw.Model ℂ (u S) K (μ*r/n) p θ)
    (inc : MatrixCompletion.Incoherent S μ) (hr : 1 ≤ r) :
    ∃ y, (∀ i, max (1/(n:ℝ)) (‖u S i‖^2) ≤ ‖u S y‖^2) ∧
      Raw.Model ℂ (u S) K (‖u S y‖^2) p θ := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image Finset.univ (fun i => ‖u S i‖^2)
    ⟨Sum.inl (0:Fin n),Finset.mem_univ _⟩
  have hmax (i : Label n) := hy i (Finset.mem_univ _)
  have hsum : 2*(r:ℝ) ≤ 2*n*‖u S y‖^2 := by
    have h := Finset.sum_le_sum hy
    rw [energy] at h
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Label,Fintype.card_sum,
      Fintype.card_fin,Nat.cast_add,two_mul] using h
  have floor : 1/(n:ℝ) ≤ ‖u S y‖^2 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
    have h : (1:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  refine ⟨y,fun i => max_le floor (hmax i),?_,?_,H.hp,H.hp',?_,H.hθ,H.hθ'⟩
  · exact Cycle.Family.of_frame _ (sq_nonneg _) hmax (fun z => (bessel S z).le)
  · simpa only [RawFrames.H,finrank_euclideanSpace,Label,Fintype.card_sum,Fintype.card_fin,
      Nat.cast_add,two_mul] using hsum
  · exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (RawFrames.leverage S inc y) H.hp.le) (by positivity)).trans H.small

theorem frame_test (H : Raw.Model ℂ (u S) K (μ*r/n) p θ) (_hh : 0 < μ*r/n)
    (inc : MatrixCompletion.Incoherent S μ) (hr : 1 ≤ r) (_hμ : 1 ≤ μ)
    (hk : 0 < K) (hc : 2 ≤ C) (hC : Atoms.Covers C) (ha : 0 < a) (h : ‖vector M‖ ≤ a)
    (hq : Agrees M Q) (k : ℕ) (s : Shape) (hs : 0 < s.roots) (hd : s.degree ≤ K)
    (left : Bool) (i : Fin n) :
    Term p Gevrey.alpha C Raw.B θ n (order K s.degree) 1 s (fun Ω =>
      frameShape S (weights Ω p) (if left then SharpDet.scale S.U i else SharpDet.scale S.V i)
        ((updates M p Q Ω a).eval k) s.roots left (.inr (.inr i)) s) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hd0 := hs.trans_le (Shape.roots_le s)
  obtain ⟨w,hw,he⟩ := Shape.unpack (rfl : s.roots = s.roots)
  obtain ⟨y,hy,H'⟩ := at_max H inc hr
  let z : FrameIndex n := .inr (.inr i)
  let o := RawFrames.endpoint left z
  let b := max (1/(n:ℝ)) (‖u S o‖^2)
  have hb : 0 < b := lt_of_lt_of_le (by positivity : 0 < 1/(n:ℝ)) (le_max_left _ _)
  have heq : (if left then SharpDet.scale S.U i else SharpDet.scale S.V i) = Real.sqrt b := by
    cases left <;> simp [SharpDet.scale,b,o,z,RawFrames.endpoint,leverage_eq]
  have ht := Atoms.forest_prod (w := w) (fun j => all_trees H hc hC ha h hq k (w j) (hw j))
  rw [he] at ht
  refine Term.dominated (Sharp.forest H' (hb.trans_le (hy o)) (by linarith : 0 ≤ C)
    o y rfl (le_max_right ..) hb (hy o) (order_pos hk hd0) rfl hd0 hd ht (gram S)) ?_
  intro Ω
  have he' := RawFrames.frame_bound S b p left z hw Ω ((updates M p Q Ω a).eval k)
  rw [he] at he'
  rw [heq]
  exact he'

end Fast.Sharp
