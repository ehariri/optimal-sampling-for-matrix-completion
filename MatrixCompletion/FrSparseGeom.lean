import MatrixCompletion.FrSparse
import MatrixCompletion.FrSparseDim
import MatrixCompletion.FrSparseKer
import MatrixCompletion.FrTreeOrdered

/-! # A finite measurable list at all ranks, without exact scores -/

namespace MatrixCompletion.Nonadaptive
noncomputable section
open Classical Finset Module Leverage SampleReuse FrSparse
variable {n m r : ℕ}

private theorem sparse_hit {U : Mat n r} (g : Sparse U) {Y : Mat r m}
    {Z : Mat m r} (hy : Y*Z = 1) (Ω : Sample n m)
    (inj : Set.InjOn (sampleProj Ω) (motions g Y : Set (Mat n m))) :
    (sampleProj Ω (g.C*Y),g.C*Y) ∈ (poly (supp g.C) Ω).pairs := by
  refine ⟨pair g.C Y,rfl,satisfies g Y Ω,?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro h hz
  obtain ⟨fixed,obs⟩ := FrSparse.kernel g hz
  have mem : left h * Y + g.C * right h ∈ motions g Y :=
    ⟨_,_,rfl,fun i j z => fixed i j (Or.inl (by simp [supp,z])),
      fun j => fixed _ j (Or.inr rfl)⟩
  have z : sampleProj Ω (0 : Mat n m) = 0 := by ext i j; simp [sampleProj]
  have van := inj mem (motions g Y).zero_mem (obs.trans z.symm)
  obtain ⟨hl,hr⟩ := g.deriv hy van fixed
  funext e
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · exact congrFun (congrFun hl i) j
  · exact congrFun (congrFun hr i) j

/-- The same collection of charts works for every profile of upper scores. -/
theorem fr_sparse_geom (hrm : r ≤ m) (hmn : m ≤ n) : FrTreeGeom n m r := by
  obtain ⟨hp,hs⟩ := slots_size r hmn
  choose L meas ok using fun Ω : Sample n m => FrSparse.enumerate r Ω
  refine ⟨_,hp,hs,L,meas,fun X S => ?_⟩
  obtain ⟨g⟩ := sparse S.U S.orthU
  obtain ⟨Y,eq,Z,hy⟩ := g.core S
  let W := motions g Y
  have est (V : Submodule ℝ (Mat n m)) (sub : V ≤ W) :=
    FrSparse.bounds g Y V (univ.filter (detects V)) (hrm.trans hmn) hmn
      (fun A hA i j miss => by_contra fun nz =>
        miss (mem_filter.mpr ⟨mem_univ _,A,hA,nz⟩)) (fun _ h => sub h)
  refine ⟨W,motions_le S g eq,(est W le_rfl).1,?_,?_⟩
  · intro V sub
    by_cases h : r*n ≤ finrank ℝ V
    · have b := (est V sub).2
      rw [Nat.cast_sub h,Nat.cast_mul]
      have e := pow_le_pow_left₀
        (sub_nonneg.mpr (show (r:ℝ)*n ≤ finrank ℝ V by exact_mod_cast h))
        (sub_le_iff_le_add'.mpr b) 2
      rw [mul_pow,Real.sq_sqrt (by positivity)] at e
      exact e.trans_eq (by ring)
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    simp only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  · intro Ω inj
    apply ok
    rw [eq]
    exact ⟨_,sparse_hit g hy Ω inj⟩

end
end MatrixCompletion.Nonadaptive
