import Fast.WindowsSpectral
import Fast.ComparisonFilter

/-!
# From the doubled spectrum to the square response

Transfer the local spectral argument from continuous linear maps
to the orthogonal-coordinate representation used for each Run.F.
Different stages may use unrelated orthogonal eigenbases.
-/

open Fast.Recovery Fast.Numerics Fast.Isometry Fast.Comparison Fast.Comparison.Spectral
open Fast.Gevrey ContinuousLinearMap Filter Topology
open scoped Classical Matrix Matrix.Norms.Frobenius RealInnerProductSpace InnerProduct
noncomputable section
namespace Fast.Windows

variable {n r k l : ℕ} {M : MatrixCompletion.Mat n n} {a : ℝ}
    {X : Mat n} {A B : DiagData (Idx n)}

theorem frame_action (X : Mat n) : frame (matrix n X) = action X := by
  apply ContinuousLinearMap.ext
  intro z
  ext i
  change (matrix n X *ᵥ WithLp.ofLp z) i = ⟪row X i,z⟫
  simp only [Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem frame_transpose (X : Mat n) : frame (matrix n X).transpose = (action X)† := by
  rw [← frame_action, eq_adjoint_iff]
  intro x y
  rw [frame_inner, Matrix.transpose_transpose]

/-- The same dilation linear map on the Euclidean matrix model. -/
def double (n : ℕ) : Mat n →ₗ[ℝ] Sq (2*n) where
  toFun X := dilation (matrix n X)
  map_add' X Y := by
    apply ContinuousLinearMap.ext
    intro z
    apply halves_ext
    · simp only [add_apply,map_add,first_dilation]
      ext i
      exact congrFun (Matrix.add_mulVec (matrix n X) (matrix n Y) _) i
    · simp only [add_apply,map_add,second_dilation,Matrix.transpose_add]
      ext i
      exact congrFun (Matrix.add_mulVec (matrix n X).transpose (matrix n Y).transpose _) i
  map_smul' c X := by
    apply ContinuousLinearMap.ext
    intro z
    apply halves_ext
    · simp only [smul_apply,map_smul,first_dilation,RingHom.id_apply]
      ext i
      exact congrFun (Matrix.smul_mulVec c (matrix n X) _) i
    · simp only [smul_apply,map_smul,second_dilation,Matrix.transpose_smul,RingHom.id_apply]
      ext i
      exact congrFun (Matrix.smul_mulVec c (matrix n X).transpose _) i

theorem double_eq (X : Mat n) : double n X = dilation (matrix n X) := rfl

theorem double_symm (X : Mat n) : double n X = symm (action X) := by
  apply ContinuousLinearMap.ext
  intro z
  rw [double_eq,Comparison.symm]
  apply halves_ext
  · rw [first_dilation,first_swap,frame_action]
  · rw [second_dilation,second_swap,frame_transpose]

def upperRight (n : ℕ) : Comparison.Block n (Row (2*n)) :=
  ⟨first n, inR n, first_contracts n, inR_norm n⟩

@[simp] theorem extract_double (X : Mat n) : (upperRight n).extract (double n X) = X := by
  apply action_injective
  rw [Comparison.Block.extraction]
  apply ContinuousLinearMap.ext
  intro z
  change first n (double n X (inR n z)) = _
  rw [double_eq, first_dilation, second_inR, frame_action]

def column (A : DiagData (Idx n)) (i : Idx n) : Row (2*n) :=
  pair (firstPart A i) (secondPart A i)

theorem column_norm (A : DiagData (Idx n)) (i : Idx n) : ‖column A i‖ = 1 := by
  have he := congrArg (fun H : Matrix (Idx n) (Idx n) ℝ => H i i) A.gram
  dsimp only at he
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply_eq] at he
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_halves, column, first_pair, second_pair, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, one_pow]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [sq]
  exact he

theorem column_eigen (h : A.base = dil X) (i : Idx n) :
    double n X (column A i) = A.d i • column A i := by
  have hd : diagonalizes A X A.d := h.symm
  obtain ⟨h₁,h₂⟩ := directions hd i
  rw [double_symm, Comparison.symm, column]
  apply halves_ext
  · rw [first_swap, map_smul, first_pair, second_pair, h₁]
  · rw [second_swap, map_smul, first_pair, second_pair, h₂]

theorem same_filtered (ha : 0 < a) (h : A.base = B.base) : A.filtered a = B.filtered a := by
  obtain ⟨c,hc,hc'⟩ := kernel_bounds
  have hle := A.lipschitz B ha (zero_le_one.trans hc) (hc' a ha).1
  rw [h,sub_self,norm_zero,mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- The ideal physical matrix output agrees locally whenever two
clean times retain the same rank. -/
theorem local_filtered (S : MatrixCompletion.CompactSVD M r) (ha : 0 < a)
    (hk : ¬ Transition S.σ a k) (hl : ¬ Transition S.σ a l)
    (he : retainedRank S.σ a k = retainedRank S.σ a l) :
    ∀ᶠ X in 𝓝 (vector M), ∀ (A B : DiagData (Idx n)), A.base = dil X → B.base = dil X →
      A.filtered (step a k) = B.filtered (step a l) := by
  have ht : Tendsto (fun X : Mat n => double n X - dilation M) (𝓝 (vector M)) (𝓝 0) := by
    have hc : Continuous (fun X : Mat n => double n X - dilation M) :=
      (double n).continuous_of_finiteDimensional.sub continuous_const
    simpa only [double_eq,matrix_vector,sub_self] using hc.tendsto (vector M)
  filter_upwards [ht.eventually (local_gap S ha hk hl he)] with X hx A B hA hB
  refine Eq.trans ?_ (same_filtered (step_pos ha l) (hA.trans hB.symm))
  have h : (response (step a k) ∘ A.d) = (response (step a l) ∘ A.d) := by
    funext i
    exact hx (column A i) (A.d i) (column_norm _ _) (by
      rw [add_sub_cancel, column_eigen hA])
  rw [DiagData.filtered,DiagData.filtered,h]

theorem full_filtered (S : MatrixCompletion.CompactSVD M r) (ha : 0 < a)
    (hf : ∀ i, 2 * a < S.σ i) (hA : A.base = dil (vector M)) : A.filtered a = A.base := by
  have h : response a ∘ A.d = A.d := by
    funext i
    have hv : column A i ≠ 0 := norm_ne_zero_iff.mp (by rw [column_norm];norm_num)
    rcases eigen_abs S hv (column_eigen hA i) with he | ⟨j,he⟩
    · rw [Function.comp_apply, he]
      exact response_low ha (by simpa using ha.le)
    · exact response_high ha (by rw [he]; exact (hf j).le)
  rw [DiagData.filtered,h]
  rfl

end Fast.Windows
