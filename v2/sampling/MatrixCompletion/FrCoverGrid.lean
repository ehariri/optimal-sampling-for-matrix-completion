import MatrixCompletion.FrCoverPerturb
import MatrixCompletion.FixRisk

/-! # Every bad mask must fail on a common perturbation grid

For each bad mask choose an invisible direction in the left factor.
Use a separate cyclic coordinate for each mask. A displacement in this
coordinate preserves the observations but traverses distinct targets.
The entire grid fits inside the incoherence class by strict slack.
-/
namespace MatrixCompletion.Nonadaptive.FrCover
noncomputable section
open Finset Classical Minimax MeasureTheory Filter Topology
attribute [local instance] rectMatSpace rectMatSingleton

variable {n m r L : ℕ} {α δ : ℝ} {W : Weight n m}

open private shifted_success from MatrixCompletion.FixRisk in
private theorem grid_success {ι : Type} [Fintype ι] [Nonempty ι] [NeZero L]
    (ok : HiddenSolves r α δ W) (E : Sample n m → Prop) (F : ι → Mat n m)
    (good : ∀ b, ∃ D : CompactSVD (F b) r, Incoherent D α)
    (move : ∀ Ω, ¬ E Ω → ∃ P : Fin L → Equiv.Perm ι,
      (∀ b a, sampleProj Ω (F (P a b)) = sampleProj Ω (F b)) ∧
      ∀ b, Function.Injective (fun a => F (P a b))) :
    1 - δ ≤ chance W E + 1 / L := by
  obtain ⟨β,fin,f,p,hp,mass,law,A,hA⟩ := ok
  let N : ℝ := Fintype.card ι
  let hit (t : β) (b : ι) :=
    (A t (sampleProj (f t) (F b)) : Measure (Mat n m)).real {F b}
  let g (t : β) : ℝ := (if E (f t) then 1 else 0) + 1 / L
  have each (t : β) : (∑ b, hit t b) ≤ N * g t := by
    by_cases h : E (f t)
    · rw [show g t = 1 + 1/(L:ℝ) by simp [g,h]]
      calc
        _ ≤ ∑ _b : ι, (1:ℝ) := sum_le_sum fun b _ => measureReal_le_one
        _ = N := by simp [N]
        _ ≤ _ := le_mul_of_one_le_right (by unfold N; positivity)
          (le_add_of_nonneg_right (by positivity))
    obtain ⟨P,obs,inj⟩ := move (f t) h
    rw [show g t = 1/(L:ℝ) by simp [g,h]]
    exact shifted_success F P (f t) (A t) obs inj
  have input (b : ι) : 1 - δ ≤ ∑ t, p t * hit t b := by
    obtain ⟨D,hD⟩ := good b
    have h : (∑ t, p t * (1 - hit t b)) ≤ δ := hA _ D hD
    simp only [mul_sub,mul_one,sum_sub_distrib,mass] at h
    exact sub_le_comm.mp h
  have avg : (∑ t, p t * g t) = chance W E + 1 / L := by
    rw [law]
    simp only [g,mul_add,mul_ite,mul_zero,mul_one,sum_add_distrib,← sum_mul,mass,one_mul]
  apply le_of_mul_le_mul_left _ (show 0 < N by unfold N; positivity)
  calc
    _ = ∑ _ : ι, (1 - δ) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ ∑ b, ∑ t, p t * hit t b := sum_le_sum fun b _ => input b
    _ = ∑ t, p t * ∑ b, hit t b := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ t, p t * (N * g t) :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (each t) (hp t)
    _ = N * (chance W E + 1 / L) := by
      rw [← avg, mul_sum]
      exact sum_congr rfl fun t _ => mul_left_comm _ _ _


private abbrev Input (n m L : ℕ) := Sample n m → Fin L

private def offset (D : Sample n m → Mat n r) (b : Input n m L) : Mat n r :=
  ∑ Ω, ((b Ω).val : ℝ) • D Ω

private def target (U : Mat n r) (V : Mat m r) (D : Sample n m → Mat n r)
    (t : ℝ) (b : Input n m L) : Mat n m :=
  (U + t • offset D b) * V.transpose

private theorem diff (U : Mat n r) (V : Mat m r) (D : Sample n m → Mat n r)
    (t : ℝ) (Ω : Sample n m) (b c : Input n m L) (h : ∀ T, T ≠ Ω → b T = c T) :
    target U V D t b - target U V D t c =
      (t * (((b Ω).val : ℝ) - (c Ω).val)) • (D Ω * V.transpose) := by
  have e : offset D b - offset D c = (((b Ω).val : ℝ) - (c Ω).val) • D Ω := by
    unfold offset
    rw [← sum_sub_distrib, sum_eq_single Ω]
    · rw [sub_smul]
    · intro T _ ne
      rw [h T ne,sub_self]
    · simp
  unfold target
  rw [← Matrix.sub_mul,add_sub_add_left_eq_sub,← smul_sub,e,smul_smul,Matrix.smul_mul]

private theorem shift [NeZero L] (U : Mat n r) (V : Mat m r) (D : Sample n m → Mat n r)
    (hv : V.transpose * V = 1) {t : ℝ} (ht : 0 < t) (Ω : Sample n m)
    (ne : D Ω ≠ 0) (silent : ∀ e ∈ Ω, (D Ω * V.transpose) e.1 e.2 = 0) :
    ∃ P : Fin L → Equiv.Perm (Input n m L),
      (∀ b a, sampleProj Ω (target U V D t (P a b)) = sampleProj Ω (target U V D t b)) ∧
      ∀ b, Function.Injective (fun a => target U V D t (P a b)) := by
  let P (a : Fin L) : Equiv.Perm (Input n m L) :=
    Equiv.addRight (fun T => if T = Ω then a else 0)
  have fix (b : Input n m L) (a : Fin L) (T : Sample n m) (hne : T ≠ Ω) :
      P a b T = b T := by simp [P,Equiv.addRight,hne]
  refine ⟨P,?_,?_⟩
  · intro b a
    ext i j
    by_cases h : (i,j) ∈ Ω
    · simp only [sampleProj,h,if_true]
      have eq := congrFun (congrFun (diff U V D t Ω (P a b) b (fix b a)) i) j
      rw [Matrix.sub_apply,Matrix.smul_apply,silent _ h,smul_zero] at eq
      exact sub_eq_zero.mp eq
    · simp [sampleProj,h]
  · intro b a c eq
    have nz : D Ω * V.transpose ≠ 0 := by
      intro hz
      apply ne
      simpa only [Matrix.mul_assoc,hv,Matrix.mul_one,Matrix.zero_mul] using
        congrArg (fun X : Mat n m => X * V) hz
    have zero := diff U V D t Ω (P a b) (P c b)
      (fun T h => (fix b a T h).trans (fix b c T h).symm)
    dsimp only at eq
    rw [eq,sub_self] at zero
    have e := sub_eq_zero.mp ((mul_eq_zero.mp ((smul_eq_zero.mp zero.symm).resolve_right nz)).resolve_left ht.ne')
    have vals := Nat.cast_injective (R := ℝ) e
    simp [P,Equiv.addRight] at vals
    exact add_left_cancel (Fin.val_injective vals)


/-- A successful record must determine an arbitrary left factor against
each fixed admissible right frame. The record can refine its mask. -/
theorem necessary (hr : 0 < r) (hrn : r ≤ n) (ha : 1 < α)
    (ok : HiddenSolves r α δ W) (V : Mat m r) (hv : V.transpose * V = 1)
    (lev : ∀ j, energy V j ≤ α*r/m) (E : Sample n m → Prop)
    (bad : ∀ Ω, ¬ E Ω → ∃ D : Mat n r, D ≠ 0 ∧
      ∀ e ∈ Ω, (D * V.transpose) e.1 e.2 = 0) :
    1 - δ ≤ chance W E := by
  obtain ⟨U,hu,le⟩ := flatFrame hr hrn
  have dirs (Ω) : ∃ D : Mat n r, ¬ E Ω → D ≠ 0 ∧
      ∀ e ∈ Ω, (D * V.transpose) e.1 e.2 = 0 := by
    by_cases h : E Ω
    · exact ⟨0,fun ne => (ne h).elim⟩
    obtain ⟨D,d⟩ := bad Ω h
    exact ⟨D,fun _ => d⟩
  choose D hd using dirs
  by_contra! fail
  obtain ⟨p,hp⟩ := exists_nat_one_div_lt (sub_pos.mpr fail)
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ b : Input n m (p+1),
      ∃ S : CompactSVD (target U V D t b) r, Incoherent S α :=
    eventually_all.mpr fun b => perturb hr hrn ha U hu le V hv lev (offset D b)
  obtain ⟨t,ht,good⟩ := (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)
    |>.and (near.filter_mono nhdsWithin_le_nhds)).exists
  have bound := grid_success (L := p+1) ok E (target U V D t) good
    (fun Ω h => shift U V D hv ht Ω (hd Ω h).1 (hd Ω h).2)
  rw [Nat.cast_add,Nat.cast_one] at bound
  linarith only [bound,hp]

end
end MatrixCompletion.Nonadaptive.FrCover

