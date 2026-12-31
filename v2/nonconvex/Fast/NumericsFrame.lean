import Fast.Power
import Fast.Frames
import Fast.Recovery

/-!
# Test estimates, numerical supports, and the matrix interface

A block is a linear map between Euclidean coordinate spaces. Its norm
is the operator norm, whereas the norm of a Recovery.Mat is Frobenius.
The frame calculations use one coefficient map for all tests and allow
a change of width between exact and numerical supports.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Fast.Transport
noncomputable section
namespace Fast.Numerics

abbrev Block (n q : ℕ) := Row q →L[ℝ] Row n
abbrev Sq (n : ℕ) := Block n n
variable {n q r l k : ℕ} {U : Block n q} {V : Block n l}

/-- A column-orthonormal frame. The width may be zero. -/
def Ortho (U : Block n q) : Prop := ∀ x, ‖U x‖ = ‖x‖
def onto (U : Block n q) : Sq n := U.comp (U†)
def off (U : Block n q) : Sq n := ContinuousLinearMap.id ℝ (Row n) - onto U

theorem left_bound {A : Block n q} (ha : ‖A‖ ≤ 1) (X : Block q r) :
    ‖A.comp X‖ ≤ ‖X‖ :=
  (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)

theorem right_bound {A : Block q r} (ha : ‖A‖ ≤ 1) (X : Block n q) :
    ‖X.comp A‖ ≤ ‖X‖ :=
  (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ha)

theorem Ortho.norm (h : Ortho U) : ‖U‖ ≤ 1 :=
  opNorm_le_bound U (by norm_num) fun x => by rw [h x, one_mul]

theorem Ortho.dual (h : Ortho U) : ‖(U†)‖ ≤ 1 := (adjoint.norm_map U).le.trans h.norm

theorem Ortho.inner (h : Ortho U) (x y : Row q) : ⟪U x, U y⟫ = ⟪x, y⟫ :=
  (show Row q →ₗᵢ[ℝ] Row n from ⟨U.toLinearMap, h⟩).inner_map_map x y

theorem Ortho.gram (h : Ortho U) :
    (U†).comp U = ContinuousLinearMap.id ℝ (Row q) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [comp_apply, adjoint_inner_left, h.inner, id_apply]

theorem Ortho.proj (h : Ortho U) : ‖onto U‖ ≤ 1 :=
  (left_bound h.norm (U†)).trans h.dual

theorem Ortho.compl (h : Ortho U) : ‖off U‖ ≤ 1 := by
  apply opNorm_le_bound _ (by norm_num)
  intro x
  rw [one_mul]
  change ‖x - U ((U†) x)‖ ≤ ‖x‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, h ((U†) x), ← adjoint_inner_left, real_inner_self_eq_norm_sq]
  linarith only [sq_nonneg ‖(U†) x‖]

@[simp] theorem onto_adjoint (U : Block n q) : (onto U)† = onto U := by
  rw [onto, adjoint_comp, adjoint_adjoint]

@[simp] theorem off_adjoint (U : Block n q) : (off U)† = off U := by
  simp only [off, map_sub, adjoint_id, onto_adjoint]

theorem Ortho.exact (h : Ortho U) : (off U).comp U = 0 := by
  rw [off, sub_comp, id_comp, onto, comp_assoc, h.gram, comp_id, sub_self]

theorem split (U : Block n q) (X : Block n l) :
    (off U).comp X = X - U.comp ((U†).comp X) := by
  rw [off, sub_comp, id_comp, onto, comp_assoc]

theorem off_idem (h : Ortho U) : (off U).comp (off U) = off U := by
  conv => lhs; rhs; unfold off onto
  rw [comp_sub, comp_id, ← comp_assoc, h.exact, zero_comp, sub_zero]

theorem row_value (z : Row n) (i : Fin n) : |z i| ≤ ‖z‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le z i

theorem weight_bound {w : Fin n → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hw : ∀ i, |w i| ≤ K) : ‖weight w‖ ≤ K := by
  apply opNorm_le_bound _ hK
  intro z
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [weight_apply, norm_mul, Real.norm_eq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)) _

theorem action_sub (X Y : Mat n) : action (X-Y) = action X - action Y := by
  apply ContinuousLinearMap.ext
  intro z
  ext i
  change ⟪row X i - row Y i, z⟫ = ⟪row X i, z⟫ - ⟪row Y i, z⟫
  exact inner_sub_left _ _ _

theorem matrix_norm_bound (X Y : Mat n) :
    ‖X-Y‖ ≤ Real.sqrt n * ‖action X - action Y‖ := by
  have hr : rank (X-Y) ≤ n := by
    simpa only [rank, Row, Vec, finrank_euclideanSpace_fin] using
      (rowSpace (X-Y)).finrank_le
  rw [← action_sub]
  exact (frobenius_le _).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (by exact_mod_cast hr)) (norm_nonneg _))

theorem action_col (X : Mat n) (i : Fin n) :
    action X (EuclideanSpace.single i 1) = fiber (cols n) X i := by
  ext j
  change ⟪row X j, EuclideanSpace.single i (1:ℝ)⟫ = row X j i
  simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]

theorem action_row (X : Mat n) (i : Fin n) :
    ((action X)†) (EuclideanSpace.single i 1) = fiber (rows n) X i := by
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left, EuclideanSpace.inner_single_left, map_one, one_mul]
  rfl

section Frame
variable {T : Submodule ℝ (Mat n)} {m η ε γ K : ℝ}
    {b : Entry n ≃ Entry n} {w : Entry n → ℝ} {X : Mat n}

theorem supported_of_fibers (F : Frame b w T r η m)
    (c : Fin n → Row F.q) (h : ∀ i, fiber b X i = F.L (c i)) :
    Supported b w T r η m X := by
  refine ⟨F, c, ?_⟩
  ext x
  obtain ⟨⟨i,j⟩, rfl⟩ := b.surjective x
  change fiber b X i j = fiber b (synth b F.L c) i j
  rw [h, synth_fiber]

theorem column_support (F : Frame (cols n) w T r η m)
    {H : Block F.q n} (h : action X = F.L.comp H) :
    Supported (cols n) w T r η m X :=
  supported_of_fibers F (fun i => H (EuclideanSpace.single i 1)) fun i => by
    rw [← action_col, h, comp_apply]

theorem row_support (F : Frame (rows n) w T r η m)
    {H : Block F.q n} (h : (action X)† = F.L.comp H) :
    Supported (rows n) w T r η m X :=
  supported_of_fibers F (fun i => H (EuclideanSpace.single i 1)) fun i => by
    rw [← action_row, h, comp_apply]

/-- If a support leaks by less than one then its projection is injective.
This proves a width bound without assuming the implementation has passed
its width test. -/
theorem width_le (hv : Ortho V) (hleak : ‖(off U).comp V‖ < 1) : l ≤ q := by
  have h : Function.Injective ((U†).comp V).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change ((U†).comp V) x = 0 at hx
    by_contra hn
    have h₀ := ((off U).comp V).le_opNorm x
    rw [split, sub_apply, comp_apply U, hx, map_zero, sub_zero, hv] at h₀
    rw [split] at hleak
    linarith only [h₀, mul_lt_mul_of_pos_right hleak (norm_pos_iff.mpr hn)]
  simpa [Row, Vec] using LinearMap.finrank_le_finrank_of_injective h

/-- Transport a true-space approximation through a contraction plus a
small ordinary error. K bounds the sampled tests and also 1/m. -/
def extendFrame (F : Frame b w T r ε m) (hv : Ortho V)
    (hleak : ‖(off F.L).comp V‖ ≤ γ) (hγ : γ < 1)
    (hK : 1 ≤ K) (hw : ∀ i, |w i| ≤ K) (hm : 1 ≤ K*m) (hm₀ : 0 ≤ m)
    (hsmall : ε + K * γ ≤ η) : Frame b w T r η m := by
  let A := F.L†.comp V
  let E := (off F.L).comp V
  have hbase : Ortho F.L := F.iso
  have hA : ‖A‖ ≤ 1 := (left_bound hbase.dual V).trans hv.norm
  have hE : ‖E‖ ≤ γ := hleak
  have hg := (norm_nonneg _).trans hE
  have hk : 0 ≤ K := by linarith only [hK]
  have he : 0 ≤ ε := (norm_nonneg _).trans F.ordinary
  have heq : V - F.L₀.comp A = E + (F.L - F.L₀).comp A := by
    unfold E
    rw [split, sub_comp, sub_add_sub_cancel]
  refine ⟨l, (width_le hv (hleak.trans_lt hγ)).trans F.width, V, F.L₀.comp A,
    hv, fun c => F.tangent (fun i => A (c i)), ?_, ?_, ?_, ?_⟩
  · rw [heq]
    linarith only [norm_add_le E ((F.L - F.L₀).comp A), hE,
      (right_bound hA _).trans F.ordinary, hsmall, mul_le_mul_of_nonneg_right hK hg]
  · intro i
    let S := weight (fun j => w (b (i,j)))
    have hS : ‖S‖ ≤ K := weight_bound hk (fun j => hw _)
    have he₁ := (opNorm_comp_le S E).trans (mul_le_mul hS hE (norm_nonneg _) hk)
    have he₂ : ‖(S.comp (F.L - F.L₀)).comp A‖ ≤ ε :=
      (right_bound hA _).trans (F.weighted i)
    rw [heq, comp_add, ← comp_assoc _ (F.L - F.L₀)]
    change ‖S.comp E + (S.comp (F.L - F.L₀)).comp A‖ ≤ η
    exact (norm_add_le _ _).trans ((add_le_add he₁ he₂).trans (by rwa [add_comm]))
  · exact fun z i => F.incoherent (A z) i
  · intro z i
    have h₁ := (row_value (E z) i).trans (E.le_of_opNorm_le hE z)
    have h₂ := (F.coordinate (A z) i).trans (mul_le_mul_of_nonneg_left
      ((A.le_of_opNorm_le hA z).trans_eq (one_mul _)) (mul_nonneg he hm₀))
    have h₃ : γ + ε * m ≤ η * m := by
      linarith only [mul_le_mul_of_nonneg_left hm hg, mul_le_mul_of_nonneg_right hsmall hm₀]
    rw [heq, add_apply, PiLp.add_apply, comp_apply]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)))

end Frame

section Extraction
variable {b : Entry n ≃ Entry n} {w : Entry n → ℝ} {T : Submodule ℝ (Mat n)}
    {m η Δ ε K : ℝ}

/-- A frame indexed by its actual columns. This lets later lemmas reuse
its singular equations without transporting dependent coefficients. -/
structure Approx (b : Entry n ≃ Entry n) (w : Entry n → ℝ)
    (T : Submodule ℝ (Mat n)) (r : ℕ) (η m : ℝ) (U : Block n q) where
  V : Block n q
  width : q ≤ r
  iso : Ortho U
  tangent : ∀ c, synth b V c ∈ T
  ordinary : ‖U - V‖ ≤ η
  weighted : ∀ i, ‖(weight (fun j => w (b (i,j)))).comp (U - V)‖ ≤ η
  incoherent : ∀ z i, |V z i| ≤ m * ‖V z‖
  coordinate : ∀ z i, |(U - V) z i| ≤ η * m * ‖z‖

def Approx.frame (F : Approx b w T r η m U) : Frame b w T r η m :=
  ⟨q, F.width, U, F.V, F.iso, F.tangent, F.ordinary, F.weighted,
    F.incoherent, F.coordinate⟩

/-- Normalized dilation data. The selected positive and negative eigenspaces
have total width 2q. Extraction by J and side picks the desired q columns
on the left or on the right. -/
structure Dilation (n r q : ℕ) where
  W : Block (2*n) (2*r)
  C : Block (2*r) (2*n)
  N : Sq (2*n)
  B : Sq (2*n)
  B₀ : Sq (2*n)
  L : Block (2*n) (2*q)
  S : Sq (2*q)
  R : Sq (2*q)
  J : Block (2*q) q
  side : Block n (2*n)
  true_iso : Ortho W
  selected_iso : Ortho L
  true_range : W.comp (C.comp N) = N
  eigen : (N + B).comp L = L.comp S
  inverse : S.comp R = ContinuousLinearMap.id ℝ (Row (2*q))
  threshold : ‖R‖ ≤ 4
  combine : ‖J‖ ≤ 1
  restrict : ‖side‖ ≤ 1
  small : ‖B‖ ≤ 1/100
  reference : ‖B₀‖ ≤ 1/100

def Dilation.extracted (d : Dilation n r q) := d.side.comp (d.L.comp d.J)
def Dilation.compare (d : Dilation n r q) :=
  (d.side.comp d.W).comp ((Frames.coeff d.C d.N d.L d.R).comp d.J)

theorem Dilation.width (d : Dilation n r q) : q ≤ r := by
  have h := Frames.dimension_le (Frames.representation d.true_range d.eigen d.inverse)
    d.selected_iso d.threshold d.small
  have h' : 2*q ≤ 2*r := by simpa [Row, Vec] using h
  omega

theorem Dilation.test (d : Dilation n r q) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : Row n →L[ℝ] F) (hΔ : ‖d.B - d.B₀‖ ≤ Δ)
    (hmass : ∀ j, Frames.mass (P.comp d.side) d.B₀ d.W j ≤ ε) :
    ‖P.comp (d.extracted - d.compare)‖ ≤ (ε + 5 * ‖P‖ * Δ) * (1 + 4 * ‖d.B‖) := by
  have ht := Frames.eigenframe_transfer d.true_range d.eigen d.inverse d.true_iso
    d.selected_iso d.threshold d.small d.reference hΔ hmass d.combine
  rw [extracted, compare, comp_assoc d.side d.W, ← comp_sub, ← comp_assoc]
  have hd := (norm_nonneg _).trans hΔ
  apply ht.trans
  refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) d.restrict))
      (by norm_num)) hd

def coord (i : Fin n) : Row n →L[ℝ] ℝ := EuclideanSpace.proj i

theorem coord_norm (i : Fin n) : ‖coord i‖ ≤ 1 := by
  apply opNorm_le_bound _ (by norm_num)
  intro x
  rw [one_mul]
  exact PiLp.norm_apply_le x i

/-- Input to frame extraction. The test bounds concern the reference
polynomial perturbation only, not the data-dependent singular vectors. -/
structure Powers (b : Entry n ≃ Entry n) (w : Entry n → ℝ)
    (T : Submodule ℝ (Mat n)) (r : ℕ) (ε m Δ : ℝ) (U : Block n q) where
  d : Dilation n r q
  basis : d.extracted = U
  iso : Ortho U
  perturb : ‖d.B - d.B₀‖ ≤ Δ
  tangent : ∀ c, synth b (d.side.comp d.W) c ∈ T
  incoherent : ∀ z i, |(d.side.comp d.W) z i| ≤ m * ‖(d.side.comp d.W) z‖
  ordinary : ∀ j, Frames.mass d.side d.B₀ d.W j ≤ ε
  weighted : ∀ i j,
    Frames.mass ((weight (fun t => w (b (i,t)))).comp d.side) d.B₀ d.W j ≤ ε
  coordinate : ∀ i j, Frames.mass ((coord i).comp d.side) d.B₀ d.W j ≤ ε * m

/-- Simultaneous extraction with one coefficient map for all three norms. -/
def Powers.approx (h : Powers b w T r ε m Δ U)
    (hK : 1 ≤ K) (hw : ∀ i, |w i| ≤ K) (hm : 1 ≤ K*m)
    (hsmall : (ε + 5*K*Δ) * (1 + 4/100) ≤ η) :
    Approx b w T r η m U := by
  have hδ := (norm_nonneg _).trans h.perturb
  have he : 0 ≤ ε := by simpa [Frames.mass] using h.ordinary 0
  have hk : 0 ≤ K := by linarith only [hK]
  have hl : 1 + 4 * ‖h.d.B‖ ≤ 1 + 4/100 := by linarith only [h.d.small]
  have base {c : ℝ} (hc : c ≤ K) :
      (ε + 5*c*Δ) * (1 + 4*‖h.d.B‖) ≤ η := by
    apply le_trans _ hsmall
    exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (by norm_num)) hδ)) hl (by positivity) (by positivity)
  refine ⟨h.d.compare, h.d.width, h.iso, fun c => h.tangent
    (fun i => ((Frames.coeff h.d.C h.d.N h.d.L h.d.R).comp h.d.J) (c i)),
    ?_, ?_, fun z i => h.incoherent _ i, ?_⟩
  · let I := ContinuousLinearMap.id ℝ (Row n)
    have hi : ‖I‖ ≤ 1 := opNorm_le_bound _ (by norm_num) fun x => (one_mul ‖x‖).symm.le
    have ht := h.d.test I h.perturb (ε := ε) (by simpa [I] using h.ordinary)
    simpa only [I, id_comp, h.basis] using ht.trans (base (hi.trans hK))
  · intro i
    simpa only [h.basis] using (h.d.test _ h.perturb (h.weighted i)).trans
      (base (weight_bound hk (fun j => hw _)))
  · intro z i
    have hm₀ : 0 ≤ m := nonneg_of_mul_nonneg_right
      (show 0 ≤ K*m by linarith only [hm]) (by linarith only [hK] : 0 < K)
    have h₁ : (ε*m + 5*‖coord i‖*Δ) * (1 + 4*‖h.d.B‖) ≤ η*m := by
      calc
        _ ≤ ((ε + 5*K*Δ) * m) * (1 + 4*‖h.d.B‖) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith only [mul_le_mul_of_nonneg_right ((coord_norm i).trans hm) hδ]
        _ = (ε + 5*K*Δ) * (1 + 4*‖h.d.B‖) * m := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (base le_rfl) hm₀
    have h₂ := (h.d.test _ h.perturb (h.coordinate i)).trans h₁
    rw [h.basis] at h₂
    rw [← Real.norm_eq_abs]
    exact le_of_opNorm_le _ h₂ z

end Extraction
end Fast.Numerics
