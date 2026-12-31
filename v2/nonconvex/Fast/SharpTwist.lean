import Fast.SharpPaths
import Mathlib.Analysis.Complex.Basic

/-!
# Moving a pinned operator to a maximal row

For a fixed coordinate o choose a maximal row y. A contraction R
sends u_y to sqrt(h / h_o) u_o. Thus R P_y R* = (h / h_o) P_o.
We insert R and R* into the adjacent slots of the cyclic word and
replace each visit to the anchor symbol by a pin to y. This puts
the rescaled word under the existing cycle estimate with the
original count of free symbols. The mask labels are unchanged.
-/
noncomputable section
namespace Fast.Sharp
open Expansion Cycle
open scoped Classical InnerProductSpace

variable {E X I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [DecidableEq I] [Zero I]
local notation "V" => Cycle.Visit ℂ E I X
local notation "W" => List (Cycle.Visit ℂ E I X)
local notation "Op" => Module.End ℂ E

def amp (i : I) := if i = 0 then 1 else 0

def multiplicity : V → ℕ
  | .free i _ _ => amp i
  | .pin _ _ _ => 0

omit [FiniteDimensional ℂ E] in
theorem hits_cons (t : V) (w : W) : hits (t::w) = multiplicity t + hits w := by
  cases t <;> simp [hits, multiplicity, amp]

def start (R : Slot ℂ E) : V → Slot ℂ E
  | .free i _ _ => if i = 0 then R else unitSlot ℂ E
  | .pin _ _ _ => unitSlot ℂ E

def lead (R L : Slot ℂ E) : W → Slot ℂ E
  | [] => L
  | t :: _ => start R t

def vertex (R : Slot ℂ E) (y : X) (L : Slot ℂ E) : V → V
  | .free i D h =>
    if i = 0 then
      .pin y ((Path.dual R).op * D * L.op)
        (fun v => ((Path.dual R).bound _).trans ((h _).trans (L.bound v)))
    else .free i (D * L.op) (fun v => (h _).trans (L.bound v))
  | .pin x D h => .pin x (D * L.op) (fun v => (h _).trans (L.bound v))

def word (R : Slot ℂ E) (y : X) (L : Slot ℂ E) : W → W
  | [] => []
  | t :: w => vertex R y (lead R L w) t :: word R y L w

def close (R : Slot ℂ E) (y : X) (w : W) : W :=
  word R y (lead R (unitSlot ℂ E) w) w

theorem word_length (R : Slot ℂ E) (y : X) (L : Slot ℂ E) (w : W) :
    (word R y L w).length = w.length := by
  induction w <;> simp_all [word]

theorem word_cover (R : Slot ℂ E) (y : X) (L : Slot ℂ E) (w : W)
    (i : I) (hi : i ≠ 0) (h : i ∈ support w) : i ∈ support (word R y L w) := by
  induction w with
  | nil => simp [support] at h
  | cons t w ih =>
    cases t with
    | pin => exact ih h
    | free j D hc =>
      rw [word,vertex]
      by_cases hj : j = 0
      · rw [if_pos hj]
        simp only [support,Finset.mem_insert] at h
        exact ih (h.resolve_left (fun he => hi (he.trans hj)))
      · simp only [if_neg hj,support,Finset.mem_insert]
        simp only [support,Finset.mem_insert] at h
        exact h.imp_right ih

variable {P : X → Module.End ℂ E} {a : I → X} {R : Slot ℂ E} {y : X} {c : ℂ}

def part (P : X → Op) (a : I → X) (R : Slot ℂ E) (y : X) : V → Op
  | .free i D _ => if i = 0 then P y * (Path.dual R).op * D else P (a i) * D
  | .pin x D _ => P x * D

theorem factor_vertex (P : X → Op) (a : I → X) (R L : Slot ℂ E) (y : X) (t : V) :
    factor P a (vertex R y L t) = part P a R y t * L.op := by
  cases t with
  | pin => simp [vertex,part,factor,mul_assoc]
  | free i _ _ => by_cases hi : i = 0 <;> simp [vertex,part,factor,hi,mul_assoc]

theorem join (h : R.op * P y * (Path.dual R).op = c • P (a 0)) (t : V) :
    (start R t).op * part P a R y t = c^(multiplicity t) • factor P a t := by
  cases t with
  | pin => simp [start,part,unitSlot,multiplicity,factor]
  | free i D hi =>
    by_cases he : i = 0
    · subst i
      rw [start,part,if_pos rfl,if_pos rfl,← mul_assoc,← mul_assoc,h,smul_mul_assoc]
      simp [factor,multiplicity,amp]
    · simp [start,part,he,unitSlot,multiplicity,amp,factor]

theorem product (h : R.op * P y * (Path.dual R).op = c • P (a 0))
    (L : Slot ℂ E) (w : W) :
    (lead R L w).op * ((word R y L w).map (factor P a)).prod =
      c^(hits w) • (w.map (factor P a)).prod * L.op := by
  induction w with
  | nil => simp [lead,word,hits]
  | cons t w ih =>
    rw [lead,word,List.map_cons,List.prod_cons,factor_vertex,mul_assoc (part _ _ _ _ _),
      ih,← mul_assoc (part _ _ _ _ _),← mul_assoc,← mul_assoc,join h,hits_cons,pow_add,
      List.map_cons,List.prod_cons,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem coefficient_close (h : R.op * P y * (Path.dual R).op = c • P (a 0)) (w : W) :
    coefficient P (close R y w) a = c^(hits w) * coefficient P w a := by
  cases w with
  | nil => simp [close,word,hits]
  | cons t w =>
    rw [coefficient,close,lead,word,List.map_cons,List.prod_cons,factor_vertex,
      mul_assoc,product h,← mul_assoc,LinearMap.trace_mul_comm,
      ← mul_assoc,join h,smul_mul_assoc,mul_smul_comm,smul_smul,
      map_smul,smul_eq_mul,hits_cons,pow_add,coefficient,List.map_cons,List.prod_cons]

/-- A single contraction to realize the leverage correction at this pin. -/
theorem contract {v w : E} {b : ℝ} (hb : ‖w‖^2 ≤ b) (hp : 0 < b)
    (hv : 0 < ‖v‖^2) :
    ∃ L : Slot ℂ E, L.op * gram ℂ v * (Path.dual L).op = ((‖v‖^2/b:ℝ) : ℂ) • gram ℂ w := by
  let c := Real.sqrt (‖v‖^2/b)
  have hc : c^2 = ‖v‖^2/b := Real.sq_sqrt (by positivity)
  have hc' : 0 ≤ c := Real.sqrt_nonneg _
  let z := (c:ℂ) • w
  have hz : ‖z‖ ≤ ‖v‖ := by
    rw [show z = _ from rfl,norm_smul,Complex.norm_real,Real.norm_of_nonneg hc']
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,hc]
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ‖v‖^2/b)).trans_eq
      (div_mul_cancel₀ _ hp.ne')
  let D : Op := (innerₛₗ ℂ v).smulRight (((‖v‖^2 : ℝ) : ℂ)⁻¹ • z)
  have hD (x : E) : ‖D x‖ ≤ ‖x‖ := by
    change ‖⟪v,x⟫_ℂ • (((‖v‖^2 : ℝ) : ℂ)⁻¹ • z)‖ ≤ _
    rw [norm_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hv.le]
    apply (mul_le_mul (norm_inner_le_norm _ _)
      (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (‖v‖^2)⁻¹))
        (by positivity) (by positivity)).trans_eq
    have hne : ‖v‖ ≠ 0 := by intro he; rw [he] at hv; norm_num at hv
    field_simp
  have he : D v = z := by
    change ⟪v,v⟫_ℂ • (((‖v‖^2 : ℝ) : ℂ)⁻¹ • z) = z
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    exact smul_inv_smul₀ (by simpa [Complex.ofReal_pow] using (Complex.ofReal_ne_zero.mpr hv.ne')) _
  refine ⟨⟨D,hD⟩,?_⟩
  ext x
  change D (⟪v, LinearMap.adjoint D x⟫_ℂ • v) =
    ((‖v‖^2/b : ℝ):ℂ) • (⟪w,x⟫_ℂ • w)
  rw [LinearMap.adjoint_inner_right,map_smul,he]
  unfold z
  rw [inner_smul_left,Complex.conj_ofReal,smul_smul,smul_smul,← hc,Complex.ofReal_pow]
  congr 1
  ring

end Fast.Sharp
