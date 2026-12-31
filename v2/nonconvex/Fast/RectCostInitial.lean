import Fast.RectTrajectoryBase
import Fast.RuntimePrimitives

/-!
# Initialization using one physical observation scan

The norm and the peak are accumulated over the given pairs. For the
empty set and the all-zero data the scale is zero. Otherwise the same
doubling loop as in the square method uses the larger dimension only
for its iteration bound.
-/

open Fast.Recovery Fast.Rect Finset
noncomputable section
namespace Fast.RectCost

variable {N a b : ℕ}

def dataPeak (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b) : ℝ :=
  if h : Ω.Nonempty then Ω.sup' h (fun i => |B i|) else 0

def dataNorm (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b) : ℝ :=
  Real.sqrt (∑ i ∈ Ω, (B i)^2)

private theorem doubles (z : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ k : ℕ, z ≤ e * 2^k := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (z/e) (by norm_num : (1:ℝ) < 2)
  exact ⟨k,by rw [mul_comm]; exact ((div_lt_iff₀ he).mp hk).le⟩

def scanScale (p e s : ℝ) :=
  if he : 0 < e then e * 2^Nat.find (doubles (2*(s/Real.sqrt p)) he) else 0

def initialPhysical (p : ℝ) (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b) :=
  scanScale p (dataPeak Ω B) (dataNorm Ω B)

theorem norm_eq (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N)
    (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b) :
    ‖observe (Ω.map (pair u v)) (pad u v B)‖ = dataNorm Ω B := by
  rw [observe_pad,RectTrajectory.mask_map,norm_pad]
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,Real.sq_sqrt (by positivity)]
  rw [← sum_subset (subset_univ Ω) (f := fun i => ‖observed Ω B i‖^2)
    (fun i _ hi => by simp [observed,hi])]
  exact sum_congr rfl fun i hi => by simp [observed,hi,Real.norm_eq_abs]

variable [NeZero N]

theorem peak_eq (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N)
    (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b) :
    peak (observe (Ω.map (pair u v)) (pad u v B)) = dataPeak Ω B := by
  by_cases h : Ω.Nonempty
  · rw [dataPeak,dif_pos h,peak]
    apply le_antisymm
    · apply Finset.sup'_le
      intro x _
      by_cases hx : x ∈ Ω.map (pair u v)
      · obtain ⟨e,he,rfl⟩ := mem_map.mp hx
        rw [observe,Transport.weight_apply,if_pos hx,one_mul,pad_apply]
        exact le_sup' (fun i => |B i|) he
      · obtain ⟨e,he⟩ := h
        have hh := (abs_nonneg _).trans (le_sup' (fun i => |B i|) he)
        rw [observe,Transport.weight_apply,if_neg hx,zero_mul,abs_zero]
        exact hh
    · apply Finset.sup'_le
      intro e he
      have hh := le_sup' (fun i => |observe (Ω.map (pair u v)) (pad u v B) i|)
        (mem_univ (pair u v e))
      have hm : pair u v e ∈ Ω.map (pair u v) := mem_map.mpr ⟨e,he,rfl⟩
      have heq : observe (Ω.map (pair u v)) (pad u v B) (pair u v e) = B e := by
        rw [observe,Transport.weight_apply,if_pos hm,one_mul,pad_apply]
      rwa [heq] at hh
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp [peak,dataPeak,observe]

theorem initial_eq (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N) (p : ℝ)
    (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b) :
    initial p (observe (Ω.map (pair u v)) (pad u v B)) = initialPhysical p Ω B := by
  let X := observe (Ω.map (pair u v)) (pad u v B)
  change scanScale p (peak X) ‖X‖ = _
  rw [show X = _ from rfl,peak_eq,norm_eq]
  rfl

theorem initial_loop (u : Fin a ↪ Fin N) (v : Fin b ↪ Fin N) {p : ℝ}
    (hn : 2 ≤ N) (hp : 0 < p) (hinv : 1/p ≤ N)
    (Ω : Finset (Fin a × Fin b)) (B : ArrayM a b) (he : 0 < dataPeak Ω B) :
    ∃ k ≤ 3*Runtime.rounds N, initialPhysical p Ω B = dataPeak Ω B * 2^k ∧
      2*(dataNorm Ω B/Real.sqrt p) ≤ dataPeak Ω B * 2^k ∧
      ∀ j < k, dataPeak Ω B * 2^j < 2*(dataNorm Ω B/Real.sqrt p) := by
  have h := Runtime.initial_loop hn hp hinv (observe (Ω.map (pair u v)) (pad u v B))
    (by rw [peak_eq]; exact he)
  rw [initial_eq,peak_eq,norm_eq] at h
  exact h

end Fast.RectCost

