import Fast.NumericsQR

/-!
# Finite Jacobi accuracy

A single rotation is characterized by an orthonormal output basis,
unchanged vectors outside the chosen pair, and a diagonalized
two-by-two pivot. The proof derives the decrease in off-diagonal
energy. Only b coordinates have to be updated when the inverse Gram
operator is padded by the identity. The iteration bound uses b²
instead of the full ambient dimension squared.
-/

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap Fast.Recovery Finset
noncomputable section
namespace Fast.Numerics.Pivot

variable {n t c : ℕ} {B C : Sq n} {U V : ONB n} {i j : Fin n}

def entry (B : Sq n) (V : ONB n) (i j : Fin n) := ‖⟪V i, B (V j)⟫‖^2

def cost (B : Sq n) (V : ONB n) (i j : Fin n) :=
  if i = j then (0:ℝ) else entry B V i j

theorem symm (hB : B† = B) (V : ONB n) (i j : Fin n) : entry B V i j = entry B V j i := by
  unfold entry
  rw [← adjoint_inner_left, hB, real_inner_comm (B (V i))]

private theorem pairSum (hij : i ≠ j) (f g : Fin n → ℝ)
    (he : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    (∑ k, f k) + g i + g j = (∑ k, g k) + f i + f j := by
  let s := (univ.erase i).erase j
  have heq : ∑ k ∈ s, f k = ∑ k ∈ s, g k := by
    refine sum_congr rfl fun k hk => he _ ?_ ?_
    · exact (mem_erase.mp (mem_erase.mp hk).2).1
    · exact (mem_erase.mp hk).1
  have h (p : Fin n → ℝ) : ∑ k, p k = ∑ k ∈ s, p k + p j + p i := by
    rw [show s = _ from rfl, sum_erase_add _ _ (mem_erase.mpr ⟨hij.symm,mem_univ _⟩),
      sum_erase_add _ _ (mem_univ i)]
  rw [h f, h g, heq]
  ring

theorem pairParseval (hij : i ≠ j) (h : ∀ k, k ≠ i → k ≠ j → U k = V k)
    (x : Row n) :
    ‖⟪U i,x⟫‖^2 + ‖⟪U j,x⟫‖^2 = ‖⟪V i,x⟫‖^2 + ‖⟪V j,x⟫‖^2 := by
  have he := pairSum hij (fun k => ‖⟪U k,x⟫‖^2) (fun k => ‖⟪V k,x⟫‖^2)
    (fun k hi hj => by simp only [h k hi hj])
  rw [U.sum_sq_norm_inner_right, V.sum_sq_norm_inner_right] at he
  linarith only [he]

theorem pairEnergy (hB : B† = B) (hij : i ≠ j) (h : ∀ k, k ≠ i → k ≠ j → U k = V k) :
    entry B U i i + 2 * entry B U i j + entry B U j j =
      entry B V i i + 2 * entry B V i j + entry B V j j := by
  have h₁ (k : Fin n) : entry B U i k + entry B U j k =
      ‖⟪V i,B (U k)⟫‖^2 + ‖⟪V j,B (U k)⟫‖^2 := pairParseval hij h _
  have h₂ (k : Fin n) : ‖⟪V k,B (U i)⟫‖^2 + ‖⟪V k,B (U j)⟫‖^2 =
      entry B V i k + entry B V j k := by
    rw [← adjoint_inner_left B, ← adjoint_inner_left B, hB, real_inner_comm _ (B (V k)),
      real_inner_comm _ (B (V k))]
    exact pairParseval hij h _
  linarith only [h₁ i, h₁ j, h₂ i, h₂ j, symm hB U i j, symm hB V i j]

theorem total (B : Sq n) (U : ONB n) :
    offEnergy B U + (∑ i, entry B U i i) = ∑ i, ‖B (U i)‖^2 := by
  unfold offEnergy
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← U.sum_sq_norm_inner_right]
  have h (j : Fin n) : (if j = i then (0:ℝ) else ‖⟪U j, B (U i)⟫‖^2) =
      ‖⟪U j,B (U i)⟫‖^2 - if j = i then ‖⟪U i,B (U i)⟫‖^2 else 0 := by
    split
    next hji => subst j; ring
    next _ => ring
  simp_rw [h]
  rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _), entry, sub_add_cancel]

theorem invariant (hB : B† = B) (U V : ONB n) :
    ∑ i, ‖B (U i)‖^2 = ∑ i, ‖B (V i)‖^2 := by
  simp_rw [← V.sum_sq_norm_inner_right (B (U _))]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [← adjoint_inner_left B, hB]
  exact U.sum_sq_norm_inner_left _

theorem decrease (hB : B† = B) (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → U k = V k) (hz : ⟪V i, B (V j)⟫ = 0) :
    offEnergy B V + 2 * entry B U i j = offEnergy B U := by
  have h₁ := pairSum hij (fun k => entry B U k k) (fun k => entry B V k k)
    (fun k hi hj => by simp only [entry,h k hi hj])
  have h₂ := pairEnergy hB hij h
  have h₃ : entry B V i j = 0 := by simp [entry, hz]
  linarith only [h₁, h₂, h₃, total B U, total B V, invariant hB U V]

def Padded (B : Sq n) (A : Finset (Fin n)) (V : ONB n) :=
  ∀ i, i ∉ A → B (V i) = V i

def rowCost (B : Sq n) (U : ONB n) (A : Finset (Fin n)) (i : Fin n) :=
  ∑ j ∈ A, cost B U i j

variable {A : Finset (Fin n)}

theorem cost_nonneg (B : Sq n) (U : ONB n) (i j : Fin n) : 0 ≤ cost B U i j := by
  unfold cost entry
  split <;> positivity

theorem energy_nonneg (B : Sq n) (U : ONB n) : 0 ≤ offEnergy B U :=
  sum_nonneg fun j _ => sum_nonneg fun i _ => cost_nonneg B U i j

theorem padded_sum (hB : B† = B) (hp : Padded B A U) :
    offEnergy B U = ∑ i ∈ A, rowCost B U A i := by
  have hz (i j : Fin n) (hj : j ∉ A) : cost B U i j = 0 := by
    unfold cost entry
    rw [hp j hj, orthonormal_iff_ite.mp U.orthonormal]
    split <;> simp [*]
  change ∑ j, ∑ i, cost B U i j = _
  rw [sum_comm]
  refine Eq.trans ?_ (sum_subset (subset_univ A) (f := rowCost B U A) ?_).symm
  · exact sum_congr rfl fun i _ =>
      (sum_subset (subset_univ A) (f := cost B U i) (fun j _ hj => hz i j hj)).symm
  · intro i _ hi
    apply sum_eq_zero
    intro j _
    have h := hz j i hi
    simpa only [cost, symm hB U i j, eq_comm] using h

/-- An already diagonal array may be left unchanged. Otherwise we pick
a largest-energy row and a largest off-diagonal entry of that row. -/
def Rotation (B : Sq n) (A : Finset (Fin n)) (U V : ONB n) : Prop :=
  (U = V ∧ offEnergy B U = 0) ∨
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧
      (∀ k ∈ A, rowCost B U A k ≤ rowCost B U A i) ∧
      (∀ k ∈ A, cost B U i k ≤ entry B U i j) ∧
      (∀ k, k ≠ i → k ≠ j → U k = V k) ∧ ⟪V i, B (V j)⟫ = 0

theorem Rotation.padding (h : Rotation B A U V) (hp : Padded B A U) :
    Padded B A V := by
  rcases h with ⟨rfl,_⟩ | ⟨i,hi,j,hj,_,_,_,he,_⟩
  · exact hp
  intro k hk
  rw [← he k (fun h => hk (h ▸ hi)) (fun h => hk (h ▸ hj))]
  exact hp k hk

theorem Rotation.contract (h : Rotation B A U V) (hs : B† = B)
    (hp : Padded B A U) {b : ℕ} (hb : 1 ≤ b) (hw : A.card ≤ b) :
    offEnergy B V ≤ (1 - 1 / (b:ℝ)^2) * offEnergy B U := by
  rcases h with ⟨rfl,hd⟩ | ⟨i,_,j,_,hij,hr,he,hf,hz⟩
  · rw [hd, mul_zero]
  have h₁ : offEnergy B U ≤ (A.card:ℝ) * rowCost B U A i := by
    rw [padded_sum hs hp]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hr
  have h₂ : rowCost B U A i ≤ (A.card:ℝ) * entry B U i j := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum he
  have h₃ : 0 ≤ entry B U i j := sq_nonneg _
  have h₄ : offEnergy B U ≤ (b:ℝ)^2 * entry B U i j := by
    refine (h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))).trans ?_
    rw [← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hw) _) h₃
  have h₅ : 0 < (b:ℝ) := by exact_mod_cast hb
  have h₆ := (inv_mul_le_iff₀ (pow_pos h₅ 2)).mpr h₄
  rw [sub_mul, one_mul, one_div]
  linarith only [decrease hs hij hf hz, h₃, h₆]

def count (b c : ℕ) := b^2 * (201*c)

/-- The active index set may be strictly smaller than b. The array
can be held constant after the off-diagonal part reaches zero. -/
structure Trace (C : Sq n) (b c : ℕ) where
  B : Sq n
  inverse : B + (C†).comp (C.comp B) = ContinuousLinearMap.id ℝ (Row n)
  A : Finset (Fin n)
  size : A.card ≤ b
  V : ℕ → ONB n
  padded : Padded B A (V 0)
  step : ∀ t < count b c, Rotation B A (V t) (V (t+1))

variable {b : ℕ}

private theorem factor (hb : 1 ≤ b) :
    0 ≤ 1 - 1 / (b:ℝ)^2 ∧ (1 - 1 / (b:ℝ)^2) ^ (b^2) ≤ 1/2 := by
  have h₁ : 1 ≤ (b:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hb)
  have hp : 0 < (b:ℝ)^2 := zero_lt_one.trans_le h₁
  have hs : 0 ≤ 1 - 1/(b:ℝ)^2 := sub_nonneg.mpr ((div_le_one hp).mpr h₁)
  have hd : 2 ≤ (1 + 1/(b:ℝ)^2)^(b^2) := by
    have h := one_add_mul_le_pow (show -2 ≤ 1/(b:ℝ)^2 by
      linarith only [show 0 ≤ 1/(b:ℝ)^2 by positivity]) (b^2)
    rw [Nat.cast_pow, mul_one_div, div_self hp.ne'] at h
    norm_num at h
    simpa only [one_div] using h
  have ht : (1 - 1/(b:ℝ)^2) * (1 + 1/(b:ℝ)^2) ≤ 1 := by
    linarith only [sq_nonneg (1/(b:ℝ)^2)]
  have hg := pow_le_pow_left₀ (mul_nonneg hs (by positivity)) ht (b^2)
  rw [mul_pow, one_pow] at hg
  exact ⟨hs, (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((mul_le_mul_of_nonneg_left hd (pow_nonneg hs _)).trans hg)⟩

namespace Trace
variable (p : Trace C b c)

private def raw : Jacobi C (Real.sqrt (offEnergy p.B (p.V 0))) :=
  ⟨p.B,p.inverse,p.V 0,(Real.sq_sqrt (energy_nonneg _ _)).symm.le,Real.sqrt_nonneg _⟩

theorem initial : offEnergy p.B (p.V 0) ≤ n := by
  have h (i : Fin n) : ‖p.B (p.V 0 i)‖^2 ≤ 1 := by
    let x := p.V 0 i
    have he : x = p.B x + (C†) (C (p.B x)) := (p.raw.equation x).symm
    have hx : ‖x‖^2 = 1 := by unfold x; rw [(p.V 0).norm_eq_one i, one_pow]
    rw [he, norm_add_sq_real, adjoint_inner_right C, real_inner_self_eq_norm_sq] at hx
    change ‖p.B x‖^2 ≤ 1
    linarith only [hx, sq_nonneg ‖C (p.B x)‖, sq_nonneg ‖(C†) (C (p.B x))‖]
  have hdiag : 0 ≤ ∑ i, entry p.B (p.V 0) i i := sum_nonneg fun _ _ => sq_nonneg _
  have hsum := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  linarith only [total p.B (p.V 0), hdiag, hsum]

theorem decay (hb : 1 ≤ b) (t : ℕ) (ht : t ≤ count b c) :
    Padded p.B p.A (p.V t) ∧ offEnergy p.B (p.V t) ≤
      (1 - 1 / (b:ℝ)^2)^t * n := by
  induction t with
  | zero => exact ⟨p.padded, by rw [pow_zero, one_mul]; exact p.initial⟩
  | succ t ih =>
    obtain ⟨hp,he⟩ := ih (Nat.le_of_succ_le ht)
    have h := p.step t ht
    refine ⟨h.padding hp, (h.contract p.raw.symmetric hp hb p.size).trans ?_⟩
    rw [pow_succ' _ t, mul_assoc]
    exact mul_le_mul_of_nonneg_left he (factor hb).1

theorem precision (hb : 1 ≤ b) (hn : 1 ≤ n) (hc : n ≤ 2^c) :
    offEnergy p.B (p.V (count b c)) ≤ (1/(n:ℝ)^100)^2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : (n:ℝ) ≤ 2^c := by exact_mod_cast hc
  refine (p.decay hb _ le_rfl).2.trans ?_
  rw [count, pow_mul]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg (factor hb).1 _)
    (factor hb).2 _) hp.le).trans ?_
  rw [mul_comm 201 c, pow_mul, div_pow, one_pow, div_pow, one_pow]
  refine (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hp.le hs 201)) hp.le).trans ?_
  field_simp
  exact le_rfl

def jacobi (hb : 1 ≤ b) (hn : 1 ≤ n) (hc : n ≤ 2^c) : Jacobi C (1/(n:ℝ)^100) :=
  ⟨p.B,p.inverse,p.V (count b c),p.precision hb hn hc,by positivity⟩

end Trace
end Fast.Numerics.Pivot
