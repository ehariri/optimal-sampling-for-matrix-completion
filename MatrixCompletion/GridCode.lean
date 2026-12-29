import MatrixCompletion.GridSquare

/-! # Freezing the Gram matrix and every row norm on a large integer grid -/

namespace MatrixCompletion.Nonadaptive.Grid
noncomputable section
open Finset Classical Matrix

variable {h r B : ℕ}

abbrev Arr (h r B : ℕ) := Fin h → Fin r → Fin B

def raw (x : Arr h r B) : Mat h r := fun i j => (x i j).val

private theorem max_fiber {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι]
    (f : ι → κ) :
    ∃ a : ι, Fintype.card ι ≤ Fintype.card κ * (univ.filter fun x => f x = f a).card := by
  letI : Nonempty κ := Nonempty.map f inferInstance
  let g (y : κ) := (univ.filter fun x => f x = y).card
  obtain ⟨b,_,hi⟩ := exists_max_image univ g univ_nonempty
  have ub : Fintype.card ι ≤ Fintype.card κ * g b := by
    calc
      _ = ∑ y, g y := by
        unfold g
        rw [sum_card_fiberwise_eq_card_filter _ _ f]
        simp
      _ ≤ ∑ _ : κ, g b := sum_le_sum hi
      _ = _ := by simp
  have pos : 0 < g b := Nat.pos_of_ne_zero fun he => by
    rw [he,mul_zero] at ub
    exact (Fintype.card_pos (α := ι)).not_ge ub
  obtain ⟨a,ha⟩ := card_pos.mp pos
  refine ⟨a,?_⟩
  rw [(mem_filter.mp ha).2]
  exact ub

private def recordDot {d n : ℕ} (hn : d ≤ n) (u v : Fin d → Fin B) :
    Fin (n*B^2+1) :=
  ⟨∑ i, (u i).val * (v i).val, Nat.lt_succ_of_le (by
    calc
      _ ≤ ∑ _ : Fin d, B*B :=
        sum_le_sum fun i _ => Nat.mul_le_mul (u i).isLt.le (v i).isLt.le
      _ = d * B^2 := by simp [pow_two]
      _ ≤ _ := Nat.mul_le_mul_right _ hn)⟩

private abbrev Code (h r B : ℕ) :=
  (Upper r → Fin ((h+r)*B^2+1)) × (Fin h → Fin ((h+r)*B^2+1))

private def encode (x : Arr h r B) : Code h r B :=
  (fun p => recordDot (Nat.le_add_right h r) (fun k => x k p.val.1) (fun k => x k p.val.2),
   fun i => recordDot (Nat.le_add_left r h) (x i) (x i))

private theorem gram_of_code {x y : Arr h r B} (eq : encode x = encode y) :
    (raw x).transpose * raw x = (raw y).transpose * raw y := by
  have entry (i j : Fin r) (hij : i ≤ j) :
      (∑ k, (x k i).val * (x k j).val) = ∑ k, (y k i).val * (y k j).val :=
    congrArg (fun z => (z.1 ⟨(i,j),hij⟩).val) eq
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, raw]
  rcases le_total i j with hij|hji
  · exact_mod_cast entry i j hij
  · simp_rw [mul_comm _ ((x _ j).val : ℝ),mul_comm _ ((y _ j).val : ℝ)]
    exact_mod_cast entry j i hji

private theorem norm_of_code {x y : Arr h r B} (eq : encode x = encode y) (i : Fin h) :
    (∑ j, (raw x i j)^2) = ∑ j, (raw y i j)^2 := by
  have h := congrArg (fun z => (z.2 i).val) eq
  simp only [encode, recordDot] at h
  simp only [raw, pow_two]
  exact_mod_cast h

private theorem cost (h r : ℕ) (hb : 0 < B) :
    Fintype.card (Code h r B) ≤ (h+r+1)^(Fintype.card (Upper r)+h) * B^(2*(Fintype.card (Upper r)+h)) := by
  have sz : (h+r)*B^2+1 ≤ (h+r+1)*B^2 := by
    rw [Nat.add_mul (h+r) 1,one_mul]
    have pos : 0 < B^2 := by positivity
    omega
  simp only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_add]
  rw [pow_mul B, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left sz _

/-- One fiber carries all but the loss incurred by the integer summary. -/
theorem fiber (h r : ℕ) (hb : 0 < B) :
    ∃ (a : Arr h r B) (F : Finset (Arr h r B)),
      B^(r*h) ≤ (h+r+1)^(Fintype.card (Upper r)+h) * B^(2*(Fintype.card (Upper r)+h)) * F.card ∧
      (∀ x ∈ F, (raw x).transpose * raw x = (raw a).transpose * raw a) ∧
      ∀ x ∈ F, ∀ i, (∑ j, (raw x i j)^2) = ∑ j, (raw a i j)^2 := by
  letI : NeZero B := ⟨hb.ne'⟩
  obtain ⟨a,sz⟩ := max_fiber (encode (h:=h) (r:=r) (B:=B))
  refine ⟨a,univ.filter fun x => encode x = encode a,?_,?_,?_⟩
  · have h := sz.trans (Nat.mul_le_mul_right _ (cost h r hb))
    simpa only [Arr,Fintype.card_fun,Fintype.card_fin,← pow_mul] using h
  · exact fun x hx => gram_of_code (mem_filter.mp hx).2
  · exact fun x hx => norm_of_code (mem_filter.mp hx).2

end
end MatrixCompletion.Nonadaptive.Grid
