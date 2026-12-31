import Fast.WindowsHistory

/-!
# Equality of physical Taylor coefficients on a common neighborhood

A polynomial curve through the origin probes an entire retained
coefficient at once. Agreement of the functions on an arbitrarily small
neighborhood, with the Taylor remainder bounds, suffices. This avoids
identifying individual ordered multilinear maps via polarization.
-/

open Finset Filter Topology Fast.Comparison
open scoped Classical
noncomputable section
namespace Fast.Windows

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {K q d : ℕ} {x : ℝ} {T : Submodule ℝ A}

def curve (C : Fin K → A) (x : ℝ) := ∑ i, x^(i.val+1) • C i

theorem curve_mem {C : Fin K → A} (h : ∀ i, C i ∈ T) (x : ℝ) :
    curve C x ∈ T := T.sum_mem (fun i _ => T.smul_mem _ (h i))

theorem curve_small (C : Fin K → A) :
    Tendsto (curve C) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (curve C) := by unfold curve; fun_prop
  have he : curve C 0 = 0 := by simp [curve]
  simpa only [he] using ((h.tendsto 0).mono_left (nhdsWithin_le_nhds
    (s := Set.Ioi (0:ℝ))))

theorem curve_norm (C : Fin K → A) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ‖curve C x‖ ≤ x * ∑ i, ‖C i‖ := by
  apply (norm_sum_le _ _).trans
  rw [mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by
    simpa using pow_le_pow_of_le_one hx hx' (show 1 ≤ i.val+1 by omega)) (norm_nonneg _)

private theorem degree_le (v : Fin q → Fin K) (hq : q ≤ K) : degree v ≤ K*K := by
  calc
    degree v ≤ ∑ _i : Fin q, K := sum_le_sum fun i _ => (v i).isLt
    _ = q*K := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hq

theorem curve_homogeneous (C : Fin K → A) (f : A[×q]→L[ℝ] A) (hq : q ≤ K) (x : ℝ) :
    f (fun _ => curve C x) =
      ∑ d ∈ range (K*K+1), x^d • coefficient f C d := by
  have hb : ∀ v ∈ (univ : Finset (Fin q → Fin K)), degree v ∈ range (K*K+1) :=
    fun v _ => mem_range.mpr (Nat.lt_succ_of_le (degree_le v hq))
  rw [curve, f.map_sum (α := fun _ => Fin K) (fun _ i => x^(i.val+1) • C i),
    ← sum_fiberwise_of_maps_to hb (fun v => f (fun i => x^((v i).val+1) • C (v i)))]
  apply sum_congr rfl
  intro d _
  rw [coefficient, smul_sum]
  apply sum_congr rfl
  intro v hv
  rw [f.map_smul_univ (fun i => x^((v i).val+1)) (fun i => C (v i)),
    prod_pow_eq_pow_sum, ← (mem_filter.mp hv).2]
  rfl

theorem curve_full (C : Fin K → A) (Q : ∀ q : ℕ, A[×q]→L[ℝ] A) (x : ℝ) :
    full Q K (curve C x) = ∑ d ∈ range (K*K+1), x^d • composed Q C d := by
  simp only [full, composed, smul_sum]
  rw [sum_comm (s := range (K*K+1))]
  exact sum_congr rfl fun q hq => curve_homogeneous _ _ (Nat.le_of_lt_succ (mem_range.mp hq)) _

/-- A real vector-valued polynomial that vanishes to order K+1 has no
coefficients through degree K. Its total degree may be much higher. -/
theorem polynomial_unique {s : Finset ℕ} {f : ℕ → A} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖∑ j ∈ s, x^j • f j‖ ≤ b * x^(K+1))
    (hd : d ≤ K) (hs : d ∈ s) : f d = 0 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    let L := ∑ j ∈ s.erase d, ‖f j‖
    have hlim : Tendsto (fun x : ℝ => x * (b + L)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0:ℝ)) ((continuous_id.mul continuous_const).tendsto
          (0:ℝ)) : Tendsto (fun x : ℝ => x * (b + L)) (𝓝[>] 0) (𝓝 (0 * (b + L))))
    refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
    apply ge_of_tendsto hlim
    have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    have hone : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
    filter_upwards [h,hpos,hone] with x hx hp hu
    have htail : ‖∑ j ∈ s.erase d, x^j • f j‖ ≤ x^(d+1) * L := by
      apply (norm_sum_le _ _).trans
      unfold L
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hj' := mem_erase.mp hj
      by_cases he : j < d
      · rw [ih j he (by omega) hj'.2, smul_zero, norm_zero, mul_zero]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le hu.le
          (show d+1 ≤ j by omega)) (norm_nonneg _)
    have hhead := hx.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp.le hu.le (Nat.succ_le_succ hd)) hb)
    have htri := (norm_sub_le (∑ j ∈ s, x^j • f j)
      (∑ j ∈ s.erase d, x^j • f j)).trans (add_le_add hhead htail)
    rw [sum_erase_eq_sub hs, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at htri
    apply le_of_mul_le_mul_left _ (show 0 < x^d by positivity)
    exact htri.trans_eq (by rw [pow_succ]; ring)

/-- The remainder estimate need only hold in a neighborhood of zero,
on perturbations in the stated subspace. -/
def TaylorOn (T : Submodule ℝ A) (K : ℕ) (Q : ∀ q : ℕ, A[×q]→L[ℝ] A)
    (F : A → A) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ z in 𝓝 (0:A), z ∈ T →
    ‖F z - full Q K z‖ ≤ b * ‖z‖^(K+1)

namespace TaylorOn

variable {Q R : ∀ q : ℕ, A[×q]→L[ℝ] A} {F G : A → A}

theorem constant (h : TaylorOn T K Q F) : Q 0 0 = F 0 := by
  obtain ⟨b,_,hb⟩ := h
  have h₀ := hb.self_of_nhds T.zero_mem
  have he : full Q K 0 = Q 0 0 := by
    rw [full, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ _))]
    · rfl
    · intro q _ hq
      haveI : Nonempty (Fin q) := ⟨⟨0, Nat.pos_of_ne_zero hq⟩⟩
      exact (Q q).map_zero
  rw [he, norm_zero, zero_pow (Nat.succ_ne_zero _), mul_zero] at h₀
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h₀ (norm_nonneg _)))).symm

theorem congr (hf : TaylorOn T K Q F) (hg : TaylorOn T K R G)
    (he : F =ᶠ[𝓝 (0:A)] G) {C : Fin K → A} (hc : ∀ i, C i ∈ T)
    (hd : d ≤ K) : composed Q C d = composed R C d := by
  obtain ⟨b,hb,hf⟩ := hf
  obtain ⟨c,hc',hg⟩ := hg
  have hu : 0 ≤ (b+c) * (∑ i, ‖C i‖)^(K+1) := by positivity
  apply sub_eq_zero.mp
  refine polynomial_unique (s := range (K*K+1)) (K := K)
    (f := fun j => composed Q C j - composed R C j) hu ?_ hd ?_
  · have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    have hone : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
    filter_upwards [(curve_small C).eventually hf,(curve_small C).eventually hg,
      (curve_small C).eventually he,hpos,hone] with x h₁ h₂ he' hp hu'
    have hf' := h₁ (curve_mem hc x)
    have hg' := h₂ (curve_mem hc x)
    rw [he'] at hf'
    simp only [smul_sub, sum_sub_distrib, ← curve_full]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (G (curve C x)) _).trans ?_
    rw [norm_sub_rev _ (G (curve C x))]
    apply (add_le_add hf' hg').trans
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (curve_norm C hp.le hu'.le) (K+1)) (by positivity : 0 ≤ b+c)).trans_eq
      (by rw [mul_pow]; ring)
  · apply mem_range.mpr
    nlinarith only [hd, Nat.le_self_pow (by decide : 2 ≠ 0) K]

end TaylorOn
end Fast.Windows
