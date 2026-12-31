import Fast.Isometry.Basis

/-!
This module adapts the finite matrix-completion proof accompanying E. Hariri,
*Optimal Matrix Completion* (arXiv:2611.40571). The dependency subset for
tangent isometry is kept here so the project builds independently.

Original modules: TerminalMoments, TerminalSingleRepeatCumulant, TerminalSingleRepeatTracePartitions, TerminalSingleRepeatTraceCount, TerminalSingleRepeatTraceTransfer, TerminalSingleRepeatTraceMatrix, TerminalSingleRepeatTraceReveal, TerminalSingleRepeatTraceClasses, BernoulliTails.
-/

/-! # Bernoulli moment rules for paths on one terminal mask -/

namespace MatrixCompletion.Online
open SampleReuse
open scoped BigOperators
noncomputable section
variable {n₁ n₂ : ℕ}

def drawMoment (p : ℝ) (k : ℕ) : ℝ := (1-p)*(-1:ℝ)^k + p*((1-p)/p)^k

theorem terminal_draw_moments {p : ℝ} (hp : 0 < p) (k : Entry n₁ n₂ → ℕ) :
    (∑ Ω : Sample n₁ n₂, bernoulliWeight p Ω * ∏ e, (prefixDraw p Ω e)^(k e)) =
      ∏ e, drawMoment p (k e) := by
  classical
  simp_rw [drawMoment, add_comm ((1-p)*_)]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun Ω _ => ?_
  have on (e) (h : e ∈ Ω) : (prefixDraw p Ω e)^(k e) = ((1-p)/p)^(k e) := by simp [prefixDraw, h]
  have off (e) (h : e ∈ Finset.univ \ Ω) : (prefixDraw p Ω e)^(k e) = (-1:ℝ)^(k e) := by
    simp [prefixDraw, (Finset.mem_sdiff.mp h).2, hp.ne']
  rw [← Finset.prod_sdiff (Finset.subset_univ Ω), Finset.prod_congr rfl on, Finset.prod_congr rfl off,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.subset_univ Ω), bernoulliWeight]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Entry]; ring

end
end MatrixCompletion.Online

/-! # Cumulants of the centered Bernoulli draw for physical trace contractions -/
namespace MatrixCompletion.Online.Register
open scoped BigOperators Classical
noncomputable section

def drawCumulant (p : ℝ) (n : ℕ) : ℝ :=
  drawMoment p (n+1) - ∑ i : Fin n, (n.choose i.val : ℝ) * drawCumulant p i.val * drawMoment p (n - i.val)
termination_by n

theorem drawCumulant_one {p : ℝ} (hp : 0 < p) : drawCumulant p 0 = 0 := by
  rw [drawCumulant]; simp [drawMoment]; field_simp; ring

private theorem moment_le {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) : ∀ n, |drawMoment p n| ≤ (p⁻¹)^(n-1)
  | 0 => by simp [drawMoment]
  | 1 => by simp only [drawMoment, pow_one, Nat.sub_self, pow_zero]; rw [show (1-p)*(-1)+p*((1-p)/p)=0 by field_simp; ring]; simp
  | n+2 => by
    have h₀ := sub_nonneg.mpr hp₁
    have inv1 : 1 ≤ (p⁻¹)^n := one_le_pow₀ ((one_le_inv₀ hp).mpr hp₁)
    have ratio : (1-p)/p ≤ p⁻¹ := by rw [← one_div]; gcongr; linarith
    calc |drawMoment p (n+2)| ≤ |(1-p)*(-1:ℝ)^(n+2)| + |p*((1-p)/p)^(n+2)| := abs_add_le ..
      _ = (1-p) + (1-p)*((1-p)/p)^(n+1) := by
          rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one,
            abs_of_nonneg h₀, abs_of_pos hp, abs_of_nonneg (div_nonneg h₀ hp.le), pow_succ']; field_simp
      _ ≤ p*(p⁻¹)^(n+1) + (1-p)*(p⁻¹)^(n+1) := by
          gcongr; rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]; linarith
      _ = (p⁻¹)^(n+1) := by ring

theorem drawCumulant_abs {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (n : ℕ) :
    |drawCumulant p n| ≤ (n.factorial : ℝ) * (2 * p⁻¹)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [drawCumulant]; apply (abs_sub _ _).trans
    have inv1 := (one_le_inv₀ hp).mpr hp₁
    have geo : (∑ i : Fin n, (2:ℝ)^i.val) = 2^n - 1 := by
      rw [Fin.sum_univ_eq_sum_range, geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]; ring
    have hsum : |∑ i : Fin n, (n.choose i.val : ℝ) * drawCumulant p i.val * drawMoment p (n - i.val)| ≤
        (n.factorial : ℝ) * (p⁻¹)^n * (2^n - 1) := by
      rw [← geo, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
      have fact : (n.choose i.val : ℝ) * i.val.factorial ≤ n.factorial := by
        exact_mod_cast (Nat.le_mul_of_pos_right _ (Nat.factorial_pos (n - i.val))).trans_eq
          (Nat.choose_mul_factorial_mul_factorial i.isLt.le)
      have mom : |drawMoment p (n - i.val)| ≤ (p⁻¹)^(n - i.val) :=
        (moment_le hp hp₁ (n - i.val)).trans (pow_le_pow_right₀ inv1 (Nat.sub_le ..))
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc _ ≤ (n.choose i.val : ℝ) * (i.val.factorial * (2 * p⁻¹)^i.val) * (p⁻¹)^(n - i.val) := by gcongr; exact ih i.val i.isLt
        _ = ((n.choose i.val : ℝ) * i.val.factorial) * (2:ℝ)^i.val * ((p⁻¹)^i.val * (p⁻¹)^(n - i.val)) := by rw [mul_pow]; ring
        _ ≤ (n.factorial : ℝ) * (2:ℝ)^i.val * (p⁻¹)^n := by rw [← pow_add, Nat.add_sub_of_le i.isLt.le]; gcongr
        _ = _ := by ring
    have head : |drawMoment p (n+1)| ≤ (n.factorial : ℝ) * (p⁻¹)^n := by
      simpa using (moment_le hp hp₁ (n+1)).trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos n))
    rw [mul_pow]; linarith

theorem drawMoment_cumulant (p : ℝ) (n : ℕ) :
    drawMoment p (n+1) = ∑ j : Fin (n+1), (n.choose j.val : ℝ) * drawCumulant p j.val * drawMoment p (n - j.val) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.val_last, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    show drawMoment p 0 = 1 by simp [drawMoment], mul_one]
  rw [drawCumulant.eq_1 p n]; ring

end
end MatrixCompletion.Online.Register

/-! # Peeling the block of one distinguished draw position -/
namespace MatrixCompletion.Online.Register
open Matrix SampleReuse
open scoped BigOperators Classical
noncomputable section
variable {ι E : Type*} [DecidableEq ι] [Fintype E] [DecidableEq E]

def occurrenceMoment (p : ℝ) (s : Finset ι) (label : ι → E) :=
  ∏ e:E,drawMoment p (s.filter (fun i => label i=e)).card

def onBlock (label : ι → E) (B : Finset ι) := ∀ i∈B,∀j∈B,label i=label j

omit [DecidableEq ι] in
private theorem moment_subset_sum (p : ℝ) (s : Finset ι) :
    drawMoment p (s.card+1)=∑B∈s.powerset,drawCumulant p B.card*drawMoment p (s.card-B.card) := by
  rw [Finset.sum_powerset_apply_card (fun m => drawCumulant p m*drawMoment p (s.card-m)),
    ←Fin.sum_univ_eq_sum_range,drawMoment_cumulant]
  simp only [nsmul_eq_mul,mul_assoc]

theorem occurrenceMoment_insert (p : ℝ) (s : Finset ι) (i : ι) (hi : i∉s) (label : ι → E) :
    occurrenceMoment p (insert i s) label=
    ∑B∈s.powerset,if onBlock label (insert i B) then drawCumulant p B.card*occurrenceMoment p (s\B) label else 0 := by
  let e := label i
  let T := s.filter (fun j => label j=e)
  let Z := ∏ x∈Finset.univ.erase e,drawMoment p (s.filter (fun j => label j=x)).card
  have iffB (B : Finset ι) (bs : B⊆s) : onBlock label (insert i B) ↔ B⊆T := by
    constructor
    · intro h j hj; exact Finset.mem_filter.mpr ⟨bs hj,h j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self ..)⟩
    · intro h; have col (j:ι) (hj : j∈insert i B) : label j=e := by
        rcases Finset.mem_insert.mp hj with rfl|m; exact rfl; exact (Finset.mem_filter.mp (h m)).2
      intro x hx y hy; exact (col x hx).trans (col y hy).symm
  have prodOut (u : Finset ι) (eq : ∀x:E,x≠e → u.filter (fun j => label j=x)=s.filter (fun j => label j=x)) :
      occurrenceMoment p u label=Z*drawMoment p (u.filter (fun j => label j=e)).card := by
    unfold occurrenceMoment; rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ e)]; congr 1
    exact Finset.prod_congr rfl fun x hx => by rw [eq x (Finset.ne_of_mem_erase hx)]
  have left : occurrenceMoment p (insert i s) label=Z*drawMoment p (T.card+1) := by
    rw [prodOut _ (fun x hx => by simp [Finset.filter_insert,e,Ne.symm hx] at *)]
    change _=Z*drawMoment p ((s.filter _).card+1)
    simp [Finset.filter_insert,e,hi]
  have part (B : Finset ι) (sub : B⊆T) : occurrenceMoment p (s\B) label=Z*drawMoment p (T.card-B.card) := by
    have other (x : E) (hx : x≠e) : (s\B).filter (fun j => label j=x)=s.filter (fun j => label j=x) := by
      ext j; simp only [Finset.mem_filter,Finset.mem_sdiff]; constructor
      · tauto
      · intro h; exact ⟨⟨h.1,fun b => hx (h.2.symm.trans (Finset.mem_filter.mp (sub b)).2)⟩,h.2⟩
    have same : (s\B).filter (fun j => label j=e)=T\B := by ext j; simp [T]; tauto
    rw [prodOut _ other,same,Finset.card_sdiff_of_subset sub]
  have select : s.powerset.filter (onBlock label <| insert i ·)=T.powerset := by
    ext B; simp only [Finset.mem_filter,Finset.mem_powerset]; constructor
    · rintro ⟨sub,yes⟩; exact (iffB B sub).mp yes
    · intro sub; have ss := sub.trans (Finset.filter_subset ..); exact ⟨ss,(iffB B ss).mpr sub⟩
  rw [left,←Finset.sum_filter,select,moment_subset_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun B hB => by rw [part B (Finset.mem_powerset.mp hB)]; ring

end
end MatrixCompletion.Online.Register

/-! # Counting the cumulant contractions at a bounded trace order -/
namespace MatrixCompletion.Online.Register
open scoped BigOperators Classical
noncomputable section
variable {ι : Type*}

/-- Budget for all choices of partners for one distinguished position. -/
theorem block_step_cost {p L b : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (ln : 0 ≤ L) (bp : 0 < b) (b1 : b ≤ 1)
    (U : Finset ι) (width : 8 * (U.card : ℝ) * (L / p) ≤ b ^ 2) :
    ∑ B ∈ U.powerset, |drawCumulant p B.card| * L^B.card * b^(U.card-B.card) ≤ b^(U.card+1) := by
    let n := U.card
    let f (j : ℕ) := (if j=0 then 0 else (j.factorial:ℝ)*(2*(L/p))^j)*b^(n-j)
    calc _ ≤ ∑ B ∈ U.powerset, f B.card := Finset.sum_le_sum fun B _ => by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg bp.le _)
          split_ifs with hz
          · simp [hz, drawCumulant_one hp]
          · exact (mul_le_mul_of_nonneg_right (drawCumulant_abs hp hp₁ B.card) (pow_nonneg ln _)).trans_eq
              (by rw [mul_assoc, ← mul_pow]; congr 2; ring)
      _ = ∑ j ∈ Finset.range n, (n.choose (j+1):ℝ)*((j+1).factorial*(2*(L/p))^(j+1)*b^(n-(j+1))) := by
          rw [Finset.sum_powerset_apply_card f, Finset.sum_range_succ']; simp [f]; rfl
      _ ≤ ∑ j ∈ Finset.range n, b^(n+1)*(1/2:ℝ)^(j+1) := Finset.sum_le_sum fun j hj => by
          have hj' : j+1 ≤ n := Finset.mem_range.mp hj
          have comb : (n.choose (j+1):ℝ)*(j+1).factorial ≤ (n:ℝ)^(j+1) := by
            have := Nat.descFactorial_le_pow n (j+1)
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at this; exact_mod_cast this
          have step : (2*(n:ℝ)*(L/p))^(j+1) ≤ (b^2*(1/2))^(j+1) :=
            pow_le_pow_left₀ (by positivity) (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (div_nonneg ln hp.le)]) _
          have powle : b^(2*(j+1)+(n-(j+1))) ≤ b^(n+1) := pow_le_pow_of_le_one bp.le b1 (by omega)
          calc _ = ((n.choose (j+1):ℝ)*(j+1).factorial)*(2*(L/p))^(j+1)*b^(n-(j+1)) := by ring
            _ ≤ (n:ℝ)^(j+1)*(2*(L/p))^(j+1)*b^(n-(j+1)) := by gcongr
            _ = (2*(n:ℝ)*(L/p))^(j+1)*b^(n-(j+1)) := by rw [← mul_pow]; congr 2; ring
            _ ≤ (b^2*(1/2))^(j+1)*b^(n-(j+1)) := by gcongr
            _ = b^(2*(j+1)+(n-(j+1)))*(1/2:ℝ)^(j+1) := by rw [mul_pow, ← pow_mul, pow_add]; ring
            _ ≤ _ := by gcongr
      _ ≤ b^(n+1)*1 := by
          rw [← Finset.mul_sum]; gcongr; simp_rw [pow_succ']
          rw [← Finset.mul_sum]; linarith [sum_geometric_two_le n]
      _ = b^(n+1) := mul_one _

end
end MatrixCompletion.Online.Register

/-! # A deterministic cumulant contraction criterion for moments of signed scalar traces -/
namespace MatrixCompletion.Online.Register
open SampleReuse
open scoped BigOperators Classical
noncomputable section
variable {ι : Type*} [DecidableEq ι] {α : Type*} [Fintype α] {n₁ n₂ : ℕ}
local notation "E" => Entry n₁ n₂
local notation "Samp" => Sample n₁ n₂

def partitionContraction (w : α → ℝ) (label : α → ι → E) (R : Finset (Finset ι)) :=
  ∑ a:α, if ∀ B ∈ R, onBlock (label a) B then w a else 0

/-- Peel a cumulant block, imposing its equality constraint on the coefficient weight. -/
private theorem occurrence_bound {p L b : ℝ} (hp : 0<p) (hp₁ : p≤1) (ln : 0≤L) (bp : 0<b) (b1 : b≤1)
    (label : α → ι → E) (s : Finset ι) (width : 8*(s.card:ℝ)*(L/p)≤b^2)
    (w : α → ℝ) (K : ℝ) (kn : 0≤K) (test : ∀ P : Finpartition s, (∀ B ∈ P.parts, 2 ≤ B.card) →
      |partitionContraction w label P.parts| ≤ K * ∏ B ∈ P.parts, L^(B.card-1)) :
    |∑ a, w a * occurrenceMoment p s (label a)| ≤ K*b^s.card := by
  induction s using Finset.case_strong_induction_on generalizing w K with
  | h₀ => simpa [partitionContraction, occurrenceMoment, drawMoment, Finpartition.empty] using
               test (Finpartition.empty (Finset ι)) (by simp [Finpartition.empty])
  | h₁ i U fresh ih =>
    have budget : 8*(U.card:ℝ)*(L/p) ≤ b^2 := le_trans (by gcongr; exact Finset.subset_insert ..) width
    simp_rw [occurrenceMoment_insert p U i fresh, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.card_insert_of_notMem fresh]
    refine (Finset.abs_sum_le_sum_abs ..).trans <| le_trans ?_ (mul_le_mul_of_nonneg_left
      (block_step_cost hp hp₁ ln bp b1 U budget) kn)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro B hB
    have sub := Finset.mem_powerset.mp hB
    have ib : i ∉ B := fun h => fresh (sub h)
    let A := insert i B
    let v (a : α) := if onBlock (label a) A then w a else 0
    have factor : (∑ a, w a * (if onBlock (label a) A then drawCumulant p B.card *
          occurrenceMoment p (U\B) (label a) else 0)) =
        drawCumulant p B.card * ∑ a, v a * occurrenceMoment p (U\B) (label a) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; unfold v; split_ifs <;> ring
    rw [factor, abs_mul]
    by_cases singleton : B.card=0
    · simp [singleton, drawCumulant_one hp]
    -- A residual partition extends by the chosen block, so its contraction costs one additional factor.
    have residual := ih (U\B) Finset.sdiff_subset
      (le_trans (by gcongr; exact Finset.sdiff_subset) budget) v (K*L^B.card)
      (mul_nonneg kn (pow_nonneg ln _)) (fun P all => by
        let Q : Finpartition (insert i U) := P.extend (b:=A) (Finset.insert_nonempty ..).ne_empty
          (by rw [Finset.disjoint_left]; simp [A]; grind)
          (by ext j; simp [A]; grind)
        have newBlock : A ∉ P.parts := fun h => fresh (Finset.sdiff_subset (P.le h (Finset.mem_insert_self ..)))
        have cardA : A.card = B.card+1 := Finset.card_insert_of_notMem ib
        have cap := test Q (by
          change ∀ D ∈ insert A P.parts, _
          intro D hd; rcases Finset.mem_insert.mp hd with rfl | h
          · omega
          · exact all D h)
        change |partitionContraction w label (insert A P.parts)| ≤ _ at cap
        have eq : partitionContraction v label P.parts = partitionContraction w label (insert A P.parts) := by
          apply Finset.sum_congr rfl; intro a _; simp [v]; split_ifs <;> tauto
        rw [eq]
        simpa [Q, Finpartition.extend, Finset.prod_insert newBlock, A, Finset.card_insert_of_notMem ib,
          mul_assoc] using cap)
    rw [Finset.card_sdiff_of_subset sub] at residual
    exact (mul_le_mul_of_nonneg_left residual (abs_nonneg _)).trans_eq (by ring)

theorem trace_moment_of_contractions (p L b K : ℝ) (hp : 0<p) (hp₁ : p≤1) (ln : 0≤L) (bp : 0<b) (b1 : b≤1)
    (kn : 0≤K) (s : Finset ι) (width : 8*(s.card:ℝ)*(L/p)≤b^2) (w : α → ℝ) (label : α → ι → E)
    (test : ∀ P : Finpartition s, (∀ B ∈ P.parts, 2 ≤ B.card) →
      |partitionContraction w label P.parts| ≤ K * ∏ B ∈ P.parts, L^(B.card-1)) :
    |∑ Ω:Samp, bernoulliWeight p Ω * ∑ a:α, w a * ∏ j∈s, prefixDraw p Ω (label a j)| ≤ K*b^s.card := by
  have moment (a : α) : (∑ Ω : Samp, bernoulliWeight p Ω * ∏ j ∈ s, prefixDraw p Ω (label a j)) =
      occurrenceMoment p s (label a) := by
    unfold occurrenceMoment; rw [← terminal_draw_moments hp]
    apply Finset.sum_congr rfl; intro Ω _; congr 1
    rw [← Finset.prod_fiberwise_of_maps_to (s:=s) (t:=Finset.univ) (g:=label a) (fun _ _ => Finset.mem_univ _)]
    exact Finset.prod_congr rfl fun e _ => by
      rw [← Finset.prod_const]; exact Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [mul_left_comm (bernoulliWeight p _) (w _), ← Finset.mul_sum, moment]
  exact occurrence_bound hp hp₁ ln bp b1 label s width w K kn test

end
end MatrixCompletion.Online.Register

/-! # Rectangular chaos moments from the deterministic partition contractions -/
namespace MatrixCompletion.Online.Register
open Matrix SampleReuse
open scoped BigOperators Classical Matrix.Norms.L2Operator
noncomputable section
variable {n₁ n₂ m n d k : ℕ} {γ : Type*} [Fintype γ]
local notation "E" => Entry n₁ n₂
local notation "Samp" => Sample n₁ n₂

def matrixChaos (p : ℝ) (A : γ → Mat m n) (sites : γ → Fin d → E) (Ω : Samp) :=
  ∑ g, (∏ t, prefixDraw p Ω (sites g t)) • A g

def traceWord (A : γ → Mat m n) (u : Fin k → γ × γ) :=
  (List.ofFn (fun j => (A (u j).1).transpose * A (u j).2)).prod.trace

def wordPositions (k d : ℕ) : Fin k × (Fin 2 × Fin d) ≃ Fin (k*(2*d)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def traceSite (sites : γ → Fin d → E) (u : Fin k → γ × γ) (t : Fin (k*(2*d))) :=
  let x := (wordPositions k d).symm t
  sites (if x.2.1=0 then (u x.1).1 else (u x.1).2) x.2.2

theorem chaos_trace_moment (p L b K : ℝ) (hp : 0<p) (hp₁ : p≤1) (ln : 0≤L) (bp : 0<b) (b1 : b≤1)
    (kn : 0≤K) (k : ℕ) (width : 8*(k*(2*d):ℕ)*(L/p)≤b^2) (A : γ → Mat m n) (sites : γ → Fin d → E)
    (test : ∀ P : Finpartition (Finset.univ : Finset (Fin (k*(2*d)))), (∀ B ∈ P.parts, 2 ≤ B.card) →
      |partitionContraction (traceWord A) (traceSite sites) P.parts| ≤ K * ∏ B ∈ P.parts, L^(B.card-1)) :
    (∑ Ω:Samp, bernoulliWeight p Ω * (((matrixChaos p A sites Ω).transpose*(matrixChaos p A sites Ω))^k).trace) ≤
      K * b^(k*(2*d)) := by
  have expand (Ω : Samp) : (((matrixChaos p A sites Ω).transpose*(matrixChaos p A sites Ω))^k).trace =
      ∑ u : Fin k → γ × γ, traceWord A u * ∏ t : Fin (k*(2*d)), prefixDraw p Ω (traceSite sites u t) := by
    let z g := ∏ t, prefixDraw p Ω (sites g t)
    have gram : (matrixChaos p A sites Ω).transpose*(matrixChaos p A sites Ω) =
        ∑ h : γ × γ, (z h.1 * z h.2) • ((A h.1).transpose * A h.2) := by
      simp only [matrixChaos, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mul, Matrix.mul_sum,
        Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul, Fintype.sum_prod_type, z]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    have pow := (MultilinearMap.mkPiAlgebraFin ℝ k (Mat n n)).map_sum
      (fun (_ : Fin k) (h : γ × γ) => (z h.1 * z h.2) • ((A h.1).transpose * A h.2))
    simp only [MultilinearMap.map_smul_univ, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate] at pow
    rw [gram, pow, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, mul_comm]; congr 1
    rw [← (wordPositions k d).prod_comp (fun t => prefixDraw p Ω (traceSite sites u t)), Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => by
      simp only [Fintype.prod_prod_type, traceSite, Equiv.symm_apply_apply, Fin.prod_univ_two, z,
        if_true, if_neg (by decide : (1:Fin 2) ≠ 0)]
  simp_rw [expand]
  simpa using (le_abs_self _).trans
    (trace_moment_of_contractions p L b K hp hp₁ ln bp b1 kn Finset.univ (by simpa using width) (traceWord A) (traceSite sites) test)

end
end MatrixCompletion.Online.Register

/-! # Trace contraction bound for partitions without singleton blocks -/
namespace MatrixCompletion.Online.Register
open Matrix SampleReuse
open scoped BigOperators Classical Matrix.Norms.L2Operator
noncomputable section
variable {n₁ n₂ N d : ℕ} {γ : Type*} [Fintype γ]
local notation "E" => Entry n₁ n₂
local notation "Samp" => Sample n₁ n₂

def ContractionTest {m n : ℕ} (k d : ℕ) (C : γ → Mat m n) (sites : γ → Fin d → E) (L K : ℝ) :=
  ∀ P : Finpartition (Finset.univ : Finset (Fin (k*(2*d)))), (∀ B ∈ P.parts, 2 ≤ B.card) →
    |partitionContraction (traceWord C) (traceSite sites) P.parts| ≤ K * ∏ B ∈ P.parts, L^(B.card-1)

end
end MatrixCompletion.Online.Register

/-! # Assigning a free site to each block of a trace partition -/
namespace MatrixCompletion.Online.Register
open scoped BigOperators Classical
noncomputable section
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

namespace TracePartition

variable (P : Finpartition (Finset.univ : Finset ι))

/-- The free coordinate carrying the common label of a partition block. -/
def blockTag (j : ι) : P.parts := ⟨P.part j, P.part_mem.mpr (Finset.mem_univ _)⟩

variable {n₁ n₂ : ℕ}
local notation "E" => Entry n₁ n₂

def blockAssignments :
    (P.parts → E) ≃ {w : ι → E // ∀ B ∈ P.parts, onBlock w B} where
  toFun z := ⟨fun t => z (blockTag P t), fun B hb i hi j hj =>
    congrArg z (Subtype.ext ((P.part_eq_of_mem hb hi).trans (P.part_eq_of_mem hb hj).symm))⟩
  invFun w B := w.val (P.nonempty_of_mem_parts B.property).choose
  left_inv z := by
    funext B; apply congrArg z
    exact Subtype.ext (P.part_eq_of_mem B.property (P.nonempty_of_mem_parts B.property).choose_spec)
  right_inv w := by
    apply Subtype.ext; funext t
    let B := blockTag P t
    exact w.property B.val B.property _ (P.nonempty_of_mem_parts B.property).choose_spec t
      (P.mem_part (Finset.mem_univ t))

theorem constrained_sum (w : (ι → E) → ℝ) :
    (∑ a : ι → E, if ∀ B ∈ P.parts, onBlock a B then w a else 0) =
      ∑ z : P.parts → E, w (fun t => z (blockTag P t)) := by
  rw [←Finset.sum_filter, Finset.sum_subtype (p:=fun a : ι → E => ∀ B ∈ P.parts, onBlock a B) _ (by simp) w]
  exact ((blockAssignments P (n₁:=n₁) (n₂:=n₂)).sum_comp (fun a => w a.val)).symm

end TracePartition
end
end MatrixCompletion.Online.Register

/-! # Markov's inequality and the union bound on a finite Bernoulli mask -/
namespace MatrixCompletion.Online.Register
open scoped BigOperators Classical
noncomputable section
variable {m n : ℕ} {p : ℝ}

/-- A bad event on which a scalar exceeds its threshold is controlled by any moment. -/
theorem tail_of_moment (hp : 0 ≤ p) (hp₁ : p ≤ 1) {z δ : ℝ} (hz : 0 < z) {s : ℕ}
    {E : Sample m n → Prop} {x : Sample m n → ℝ} (xn : ∀ Ω, 0 ≤ x Ω)
    (large : ∀ Ω, E Ω → z ≤ x Ω)
    (moment : ∑ Ω, bernoulliWeight p Ω * (x Ω)^s ≤ δ*z^s) : eventProbability p E ≤ δ := by
  apply le_of_mul_le_mul_right (a := z^s) _ (pow_pos hz s)
  rw [eventProbability, Finset.sum_mul]
  refine (Finset.sum_le_sum fun Ω _ => ?_).trans moment
  have w := bernoulliWeight_nonneg hp hp₁ Ω
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le (large Ω h) s) w
  · simpa using mul_nonneg w (pow_nonneg (xn Ω) s)

end
end MatrixCompletion.Online.Register
