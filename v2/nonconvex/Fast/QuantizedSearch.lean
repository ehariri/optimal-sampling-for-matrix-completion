import Fast.QuantizedRun

/-!
# Implementing the finite grid by comparisons

The floor in the definition of the code is only a mathematical
specification. A single guard handles the tails. On the retained interval
there are at most 80c + 2 comparisons after precomputing the powers of two,
where 2^c is an upper bound on the dimension.
-/

open Fast.Gaussian
noncomputable section
namespace Fast.Quantized

variable {n r : ℕ}

theorem finite_codes (n : ℕ) : (Set.range (encode n)).Finite := by
  refine (Set.finite_Icc (-(n:ℤ)^80) ((n:ℤ)^80)).subset ?_
  rintro _ ⟨x,rfl⟩
  exact code_bound n x

theorem finite_prefixes (n r t : ℕ) :
    (Set.range (prefixCode (n := n) (r := r) t)).Finite := by
  let B := Set.range (encode n)
  let C : Set (Fin n → ℤ) := Set.univ.pi (fun _ => B)
  let D : Set (Fin r → Fin n → ℤ) := Set.univ.pi (fun _ => C)
  have hc : C.Finite := Set.Finite.pi (fun _ => finite_codes n)
  have hd : D.Finite := Set.Finite.pi (fun _ => hc)
  refine (Set.Finite.pi (ι := Fin t) (t := fun _ => D) (fun _ => hd)).subset ?_
  rintro _ ⟨y,rfl⟩ k _ j _ i _
  exact ⟨y k j i, rfl⟩

/-- Search an integer interval of width 2^k. Each recursive step performs
one comparison, stores one lower endpoint and decrements k. -/
def search (z : ℝ) : ℕ → ℤ → ℤ
  | 0, l => l
  | k+1, l =>
      let m := l + 2^k
      search z k (if (m : ℝ) ≤ z then m else l)

theorem search_floor (z : ℝ) (k : ℕ) (l : ℤ)
    (hl : (l:ℝ) ≤ z) (hh : z < l + (2:ℝ)^k) : ⌊z⌋ = search z k l := by
  induction k generalizing l with
  | zero =>
    rw [search, Int.floor_eq_iff]
    exact ⟨hl, by simpa using hh⟩
  | succ k ih =>
    rw [search]
    split_ifs with h
    · refine ih _ h ?_
      push_cast
      rw [pow_succ] at hh
      linarith only [hh]
    · apply ih l hl
      push_cast at h
      exact lt_of_not_ge h

/-- The tails are discarded before any floor or search takes place. -/
theorem encode_by_search {c : ℕ} (hc : n ≤ 2^c) (x : ℝ) :
    encode n x = if |x| ≤ (n : ℝ)^19 then
      search (x * (n:ℝ)^61) (80*c+2) (-(n:ℤ)^80) else 0 := by
  unfold encode
  split_ifs with hx
  · have hb : |x * (n:ℝ)^61| ≤ (n:ℝ)^80 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (n:ℝ)^61 by positivity)]
      exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans_eq (by ring)
    apply search_floor
    · push_cast
      exact (abs_le.mp hb).1
    · have h : (n:ℝ)^80 ≤ (2:ℝ)^(80*c) := by
        rw [Nat.mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hc) _
      push_cast
      rw [pow_add]
      linarith only [h,(abs_le.mp hb).2,show 0 < (2:ℝ)^(80*c) by positivity]
  · rfl

end Fast.Quantized
