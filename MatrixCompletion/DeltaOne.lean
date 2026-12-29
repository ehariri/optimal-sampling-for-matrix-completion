import MatrixCompletion.DeltaRisk

/-! # Sharp lower bound on expected cost at rank one

The first row sign is fixed. The remaining row signs and all column signs
are free, whereas each observation can reveal at most one bit.
-/
namespace MatrixCompletion.Nonadaptive
noncomputable section
open Finset Classical Leverage Minimax
namespace OneBit
variable {n m : ℕ}

private def sign (b : Bool) : ℝ := if b then -1 else 1

private theorem sign_sq (b : Bool) : (sign b)^2 = 1 := by
  cases b <;> norm_num [sign]

private theorem sign_inj : Function.Injective sign := by
  intro b c
  cases b <;> cases c <;> norm_num [sign]

private def frame (u : Fin n → Bool) : Mat n 1 := fun i _ =>
  sign (u i) * √(1/(n:ℝ))

private theorem norm_row (u : Fin n → Bool) (i : Fin n) (j : Fin 1) :
    (frame u i j)^2 = 1/(n:ℝ) := by
  simp only [frame, mul_pow, sign_sq, one_mul, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1/n)]

private theorem gram (hn : 0 < n) (u : Fin n → Bool) :
    (frame u).transpose * frame u = 1 := by
  ext i j
  have one : i = j := Subsingleton.elim _ _
  subst j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two, norm_row,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.one_apply_eq]
  field_simp

private abbrev Bits (n m : ℕ) := (Fin n → Bool) × (Fin m → Bool)

private def input (u : Bits n m) : Mat (n+1) m := fun i j =>
  sign (Fin.cons (α := fun _ => Bool) false u.1 i) * sign (u.2 j)

private theorem admissible (hm : 0 < m) (u : Bits n m) :
    ∃ S : CompactSVD (input u) 1, scores S = flat (n+1) m 1 := by
  let v := Fin.cons (α := fun _ => Bool) false u.1
  let σ := (√(1/((n+1:ℕ):ℝ)) * √(1/(m:ℝ)))⁻¹
  have recon : input u =
      frame v * Matrix.diagonal (fun _ : Fin 1 => σ) * (frame u.2).transpose := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Fintype.sum_unique, if_true, frame, input, v, σ]
    field_simp
  let S : CompactSVD (input u) 1 :=
    ⟨frame v, frame u.2, fun _ => σ, gram (by omega) _, gram hm _,
      by intro i; dsimp [σ]; positivity, recon⟩
  refine ⟨S,?_⟩
  simp [scores, flat, S, norm_row]

private theorem unique (hm : 0 < m) : Function.Injective (input (n := n) (m := m)) := by
  intro u v eq
  have col : u.2 = v.2 := by
    funext j
    apply sign_inj
    simpa [input, sign] using congrFun (congrFun eq 0) j
  refine Prod.ext ?_ col
  funext i
  let j : Fin m := ⟨0,hm⟩
  have row := congrFun (congrFun eq i.succ) j
  simp only [input, Fin.cons_succ, col] at row
  have nz : sign (v.2 j) ≠ 0 := by cases v.2 j <;> norm_num [sign]
  exact sign_inj (mul_right_cancel₀ nz row)

private theorem observations (Ω : Sample (n+1) m) :
    (univ.image (fun u : Bits n m => sampleProj Ω (input u))).card ≤
      2^Ω.card := by
  let decode (z : ↥Ω → Bool) : Mat (n+1) m := fun i j =>
    if h : (i,j) ∈ Ω then sign (z ⟨(i,j), h⟩) else 0
  have count : (univ : Finset (↥Ω → Bool)).card = 2^Ω.card := by simp
  rw [← count]
  apply card_le_card_of_surjOn decode
  rintro X hX
  obtain ⟨u,_,rfl⟩ := mem_image.mp hX
  let v := Fin.cons (α := fun _ => Bool) false u.1
  refine ⟨fun e => xor (v e.val.1) (u.2 e.val.2), mem_univ _, ?_⟩
  ext i j
  by_cases h : (i,j) ∈ Ω
  · simp only [decode, sampleProj, h, dif_pos, if_pos, input, v]
    cases Fin.cons (α := fun _ => Bool) false u.1 i <;> cases u.2 j <;> simp [sign]
  · simp [decode,sampleProj,h]

private theorem bits_card (n m : ℕ) : Fintype.card (Bits n m) = 2^(n+m) := by
  simp [Bits,pow_add]

private theorem cost_per_bit {k h : ℕ} (hk : 0 < k) (kh : k ≤ h) :
    2^k * h ≤ 2^h * k := by
  have low : h ≤ 2^(h-k) * k := by
    have e : h-k < 2^(h-k) := Nat.lt_two_pow_self
    calc
      h = (h-k)*1+k := by omega
      _ ≤ (h-k)*k + k := Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _
      _ = (h-k+1)*k := by ring
      _ ≤ _ := Nat.mul_le_mul_right k e
  calc
    2^k * h ≤ 2^k * (2^(h-k) * k) := Nat.mul_le_mul_left _ low
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le kh]

private theorem image_le (hm : 0 < m) (Ω : Sample (n+1) m) (h : Ω ≠ ∅) :
    ((univ.image (fun u : Bits n m => sampleProj Ω (input u))).card : ℝ) ≤
      (Fintype.card (Bits n m) : ℝ) * (Ω.card / (↑(n+m):ℝ)) := by
  rw [← mul_div_assoc, le_div_iff₀ (show (0:ℝ) < ↑(n+m) by positivity)]
  have kpos := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  rcases le_total Ω.card (n+m) with k | k
  · rw [bits_card]
    exact_mod_cast (Nat.mul_le_mul_right (n+m) (observations Ω)).trans (cost_per_bit kpos k)
  · have bound : (univ.image (fun u : Bits n m => sampleProj Ω (input u))).card ≤
        Fintype.card (Bits n m) := card_image_le.trans (card_univ.le)
    exact_mod_cast Nat.mul_le_mul bound k

end OneBit
open OneBit

/-- Every mask law on the flat rank-one profile pays at least one observation
per free sign, scaled by its worst-case success probability. -/
theorem one_success_cost {n m : ℕ} {δ : ℝ} {w : Weight n m}
    (hm : 0 < m) (hmn : m ≤ n) (_hw : IsLaw w) (ok : Solves 1 δ (flat n m 1) w) :
    (1-δ)*(↑(n+m-1 : ℕ) : ℝ) ≤ cost w := by
  cases n with
  | zero => omega
  | succ n =>
    rw [show n.succ + m - 1 = n+m by omega]
    let g (Ω : Sample (n+1) m) := (Ω.card:ℝ) / ↑(n+m)
    have bound := ok.image_bound (by decide) OneBit.input (admissible hm) (OneBit.unique hm)
      g (by simp [g]) (image_le hm)
    apply (le_div_iff₀ (show (0:ℝ) < ↑(n+m) by positivity)).mp
    simpa only [cost, sum_div, mul_div_assoc, g] using bound

/-- The empty mask gives no scale information. A nonempty mask of size k
distinguishes at most 2^k of the 2^h possible sign patterns. -/
def bitSuccess (h k : ℕ) : ℝ := if k = 0 then 0 else min 1 ((2:ℝ)^k / 2^h)

/-- The full distribution of mask sizes controls rank-one success for
arbitrary score-based rules and any requested error level. -/
theorem one_success_count {n m : ℕ} {δ : ℝ} {w : Weight n m}
    (hm : 0 < m) (hmn : m ≤ n) (ok : Solves 1 δ (flat n m 1) w) :
    1-δ ≤ ∑ Ω, w Ω * bitSuccess (n+m-1) Ω.card := by
  cases n with
  | zero => omega
  | succ n =>
    rw [show n.succ + m - 1 = n+m by omega]
    refine ok.image_bound (by decide) OneBit.input (admissible hm) (OneBit.unique hm)
      (fun Ω => bitSuccess (n+m) Ω.card) (by simp [bitSuccess]) ?_
    intro Ω ne
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    simp only [bitSuccess, if_neg pos.ne']
    rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
    apply le_min
    · exact Nat.cast_le.mpr (card_image_le.trans card_univ.le)
    · rw [bits_card, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
      exact_mod_cast observations Ω

end
end MatrixCompletion.Nonadaptive
