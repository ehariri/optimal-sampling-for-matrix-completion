import MatrixCompletion.FrEntropyCompose

/-! # Measurable two-batch recovery under upper score bounds

Once the first stage supplies a measurable list with the descent
guarantee, entropy contraction and a finite matching problem suffice.
-/
namespace MatrixCompletion.Nonadaptive.FrUpper
noncomputable section
open Finset Classical Leverage Minimax
attribute [local instance] rectMatSpace rectMatSingleton
variable {n m r : ℕ} {α : ℝ}

/-- Two batches drawn from the same law attain the middle range. -/
theorem OrderedLists.middle (tree : OrderedLists n m r α)
    (hr : 2 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n) (ha : 1 ≤ α) :
    Middle n m r α := by
  intro a ha₀ hu
  let R := (r:ℝ)*n
  let c := 4*B n m r α
  let k := ⌈32*P n m r α a⌉₊
  have rh : 0 < r := by omega
  have hn : 0 < n := by omega
  have hh := B_ge (n:=n) hrm ha
  have hb : 1 ≤ B n m r α := by linarith only [hh,R_ge hr hrm hmn]
  have cp : 1 ≤ c := by unfold c; linarith only [hb]
  have rc : 2*R ≤ c := by unfold R c; linarith only [hh,hb]
  have nl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have ap : 0 < a := lt_of_lt_of_le (by positivity) ha₀
  have ac : 8*FrEntropy.overhead n r ≤ a := by
    unfold FrEntropy.overhead
    linarith only [ha₀]
  have lk : c*(8+Real.log (R/a)) ≤ k := by
    refine le_trans ?_ (Nat.le_ceil (32*P n m r α a))
    have lp := Real.log_nonneg ((one_le_div ap).mpr hu)
    unfold c P R
    linarith only [mul_nonneg (zero_le_one.trans hb) lp]
  change FrIID n m r (k+k) α _
  intro u v su sv real
  obtain ⟨π,dom,N,hN,cap,F,meas,procs⟩ := tree u v su sv real
  let z : Scores n m := (fun i => min (u i) 1,fun j => min (v j) 1)
  have first (X : Mat n m) (S : CompactSVD X r) (hs : scores S ≤ z) :
      Real.exp (-a/8) ≤ ∑ x : Fin k → Entry n m,
        if ∃ i, F k x i (sampleProj (univ.image x) X) = X
        then ∏ t, π.prob (x t) else 0 := by
    obtain ⟨d,init,mono,drop,_,finish⟩ := procs X S
      (fun i => (hs.1 i).trans (min_le_left _ _))
      (fun j => (hs.2 j).trans (min_le_left _ _))
    have cover := FrEntropy.first_success init mono drop rh hn hmn rc ap hu lk
    refine cover.trans (sum_le_sum fun x _ => ?_)
    by_cases h : d k x = 0
    · rw [if_pos h,if_pos (finish k x h)]
    rw [if_neg h]
    exact ite_nonneg (prod_nonneg fun _ _ => π.nonneg _) le_rfl

  choose A second using fun x : Fin k → Entry n m =>
    FrEntropy.borel_second_batch (z:=z) (p:=π) hN cap (by positivity) rh hn hmn cp dom k
      (univ.image x) (F k x) (meas k x)
  obtain ⟨C,ok⟩ := FrEntropy.assemble (F k) A first second (Real.exp_pos _).le
  refine ⟨π,C,fun X S hU hV => ?_⟩
  have capped : scores S ≤ z :=
    ⟨fun i => le_min (hU i) (fr_lev_cap S.U S.orthU i),
     fun j => le_min (hV j) (fr_lev_cap S.V S.orthV j)⟩
  exact (FrEntropy.batch_exponent ap ac hu (lt_of_lt_of_le zero_lt_one cp) lk).trans
    (ok X S capped)

end
end MatrixCompletion.Nonadaptive.FrUpper
