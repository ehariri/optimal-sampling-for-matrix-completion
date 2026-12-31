import MatrixCompletion.Lead
import MatrixCompletion.BorFull

/-! # The leading coefficient for square full rank -/

namespace MatrixCompletion.Nonadaptive
open Filter Topology

/-- At square full rank, positive fixed-size success first occurs at
the number of entries. -/
theorem square_first_positive {n : ℕ} (hn : 0 < n) : FirstPositive n n n (n*n) := by
  obtain ⟨d,_,dim,first,_⟩ := bern_power hn le_rfl le_rfl
  obtain ⟨c,hc,bd⟩ := (fixed_positive_iff (r:=n) dim).mp first.1
  have eq : d = n*n := le_antisymm dim (projection_floor_square le_rfl le_rfl hc bd)
  exact eq ▸ first

/-- With N entries the exact budget N q^(1/N) implies H* = 1/N^N. -/
theorem lead_square {n : ℕ} (hn : 0 < n) :
    leadStar n n n (n*n) = 1 / ((↑(n*n):ℝ)^(n*n)) := by
  let H := leadStar n n n (n*n)
  let N := n*n
  have np : 0 < N := Nat.mul_pos hn hn
  obtain ⟨hp,_,eqv⟩ := bern_leading_equiv hn le_rfl le_rfl (square_first_positive hn)
  have pos : 0 < H := hp
  have small : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q ∧ q < 1 :=
    (show ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q from self_mem_nhdsWithin).and
      ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  have nz : ∀ᶠ q : ℝ in 𝓝[>] 0, (q/H)^((1:ℝ)/N) ≠ 0 := by
    filter_upwards [small] with q hq
    exact (Real.rpow_pos_of_pos (div_pos hq.1 pos) _).ne'
  have lim := ((Asymptotics.isEquivalent_iff_tendsto_one nz).mp eqv).pow N
  rw [one_pow] at lim
  have const : Tendsto (fun _ : ℝ => H * (N:ℝ)^N) (𝓝[>] 0) (𝓝 1) := by
    refine lim.congr' ?_
    filter_upwards [small] with q hq
    change (budget .bernoulli n n n (1-q) / (q/H)^((1:ℝ)/N))^N = _
    rw [(bern_square_full hn (sub_nonneg.mpr hq.2.le) (sub_le_self _ hq.1.le)).1,sub_sub_cancel]
    change (((N:ℝ) * q^((N:ℝ)⁻¹)) / (q/H)^((1:ℝ)/N))^N = H * (N:ℝ)^N
    rw [div_pow,mul_pow,one_div,Real.rpow_inv_natCast_pow hq.1.le np.ne',
      Real.rpow_inv_natCast_pow (div_pos hq.1 pos).le np.ne']
    have qp := hq.1
    field_simp
  exact (eq_div_iff (by positivity : (N:ℝ)^N ≠ 0)).mpr
    (tendsto_nhds_unique tendsto_const_nhds const)

end MatrixCompletion.Nonadaptive
