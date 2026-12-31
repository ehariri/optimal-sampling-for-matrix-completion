import Fast.CoeffShapes
import Fast.ComparisonSeries

/-!
# Exact indexing of Taylor terms by ordered forests

A tuple of component trees has a unique degree word. The map which
packs that tuple as a forest is a bijection on the words of fixed
total degree. This also handles the empty word and degree zero.
-/

open Finset
namespace Fast.Coefficients.Shape
open TraceGraph

variable {q d K : ℕ} {s : Shape}

def forests (q d : ℕ) : Finset Shape := (all d).filter (fun u => u.roots = q)

@[simp] theorem mem_forests : s ∈ forests q d ↔ s.degree = d ∧ s.roots = q := by
  simp [forests]

theorem card_forests (q d : ℕ) : (forests q d).card ≤ 4^d :=
  (card_filter_le _ _).trans (card_all d)

theorem roots_le (s : Shape) : s.roots ≤ s.degree := by
  have := s.sum_arities
  omega

theorem roots_zero : s.roots = 0 ↔ s = nil := by cases s <;> simp [roots]

theorem roots_one : s.roots = 1 ↔ ∃ c, s = cons c nil := by
  cases s with
  | nil => simp [roots]
  | cons c r => simp [roots, roots_zero]

def components : Shape → List Shape
  | .nil => []
  | .cons c r => .cons c .nil :: components r

@[simp] theorem components_length (s : Shape) : s.components.length = s.roots := by
  induction s <;> simp_all [components,roots]

theorem component (s : Shape) : ∀ u ∈ s.components, u.roots = 1 := by
  induction s with
  | nil => simp [components]
  | cons c r _ ih => simp [components, roots]; exact ih

def packList : List Shape → Shape
  | [] => nil
  | u :: us => u.append (packList us)

def pack (w : Fin q → Shape) : Shape := packList (List.ofFn w)

def node (w : Fin q → Shape) : Shape := cons (pack w) nil

theorem components_packList (xs : List Shape) (hx : ∀ u ∈ xs, u.roots = 1) :
    (packList xs).components = xs := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨c,rfl⟩ := roots_one.mp (hx u (by simp))
    simp [packList, append, components, ih (fun v hv => hx v (by simp [hv]))]

theorem components_pack {w : Fin q → Shape} (hw : ∀ i, (w i).roots = 1) :
    (pack w).components = List.ofFn w := by
  apply components_packList
  intro u hu
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  exact hw i

@[simp] theorem packList_components (s : Shape) : packList s.components = s := by
  induction s <;> simp_all [components, packList, append]

theorem pack_inj {v w : Fin q → Shape} (hv : ∀ i, (v i).roots = 1)
    (hw : ∀ i, (w i).roots = 1) (he : pack v = pack w) : v = w := by
  have h := congrArg components he
  rw [components_pack hv, components_pack hw] at h
  exact List.ofFn_injective h

theorem pack_roots {w : Fin q → Shape} (hw : ∀ i, (w i).roots = 1) : (pack w).roots = q := by
  rw [← components_length, components_pack hw, List.length_ofFn]

@[simp] theorem node_roots (w : Fin q → Shape) : (node w).roots = 1 := rfl

theorem unpack (hs : s.roots = q) :
    ∃ w : Fin q → Shape, (∀ i, (w i).roots = 1) ∧ pack w = s := by
  have he := s.components_length.trans hs
  clear hs
  subst q
  refine ⟨s.components.get,fun i => s.component _ (List.get_mem _ _),?_⟩
  rw [pack,List.ofFn_get,packList_components]

theorem unpack_tree (hs : s.roots = 1) :
    ∃ (q : ℕ) (w : Fin q → Shape), (∀ i, (w i).roots = 1) ∧ node w = s := by
  obtain ⟨c,rfl⟩ := roots_one.mp hs
  obtain ⟨w,hw,he⟩ := unpack (rfl : c.roots = c.roots)
  exact ⟨c.roots,w,hw,by rw [node,he]⟩

theorem packList_degree (xs : List Shape) :
    (packList xs).degree = (xs.map degree).sum := by
  induction xs <;> simp_all [packList]

theorem pack_degree (w : Fin q → Shape) : (pack w).degree = ∑ i, (w i).degree := by
  rw [pack, packList_degree, List.map_ofFn, List.sum_ofFn]
  rfl

theorem node_degree (w : Fin q → Shape) : (node w).degree = (∑ i, (w i).degree) + 1 := by
  simp [node,pack_degree]

theorem arities_append (u v : Shape) : (u.append v).arities = u.arities ++ v.arities := by
  induction u <;> simp_all [append, arities]

theorem arities_packList (xs : List Shape) :
    (packList xs).arities = (xs.map arities).flatten := by
  induction xs <;> simp_all [packList, arities_append, arities]

theorem arities_pack (w : Fin q → Shape) :
    (pack w).arities = (List.ofFn fun i => (w i).arities).flatten := by
  rw [pack,arities_packList,List.map_ofFn]
  rfl

theorem arities_node {w : Fin q → Shape} (hw : ∀ i, (w i).roots = 1) :
    (node w).arities = q :: (List.ofFn fun i => (w i).arities).flatten := by
  simp [node,arities,pack_roots hw,arities_pack]

theorem heavy_packList (xs : List Shape) :
    Gain.heavy (packList xs).q = (xs.map fun u => Gain.heavy u.q).sum := by
  induction xs with
  | nil => exact heavy_nil
  | cons u us ih => simp [packList,ih]

theorem heavy_pack (w : Fin q → Shape) :
    Gain.heavy (pack w).q = ∑ i, Gain.heavy (w i).q := by
  rw [pack,heavy_packList,List.map_ofFn,List.sum_ofFn]
  rfl

theorem heavy_node {w : Fin q → Shape} (hw : ∀ i, (w i).roots = 1) :
    Gain.heavy (node w).q = high q + ∑ i, Gain.heavy (w i).q := by
  rw [node,heavy_cons,pack_roots hw,heavy_pack,heavy_nil,add_zero]

@[simp] theorem frame_eq_packList (ts : List Tree) : frame ts = packList (ts.map tree) := by
  induction ts <;> simp_all [frame,packList]

theorem frame_eq_pack (ts : Fin q → Tree) :
    frame (List.ofFn ts) = pack (fun i => tree (ts i)) := by
  rw [frame_eq_packList,List.map_ofFn]; rfl

theorem side_eq_frame {q : ℕ} {ts : Fin q → Tree} {l r : Side}
    (he : (side l).append (side r).reverse = frame (List.ofFn ts)) :
    tree (.node l r) = node (fun i => tree (ts i)) := by
  rw [tree,he,frame_eq_pack]; rfl

/-! ## Degree words and their component trees -/

def choices (v : Fin q → Fin K) : Finset (Fin q → Shape) :=
  Fintype.piFinset (fun i => forests 1 ((v i).val+1))

theorem mem_choices {v : Fin q → Fin K} {w : Fin q → Shape} :
    w ∈ choices v ↔ ∀ i, (w i).degree = (v i).val+1 ∧ (w i).roots = 1 := by
  simp [choices,Fintype.mem_piFinset]

theorem choices_disjoint {v v' : Fin q → Fin K} (hv : v ≠ v') :
    Disjoint (choices v) (choices v') := by
  rw [disjoint_left]
  intro w hw hw'
  apply hv
  ext i
  have := (mem_choices.mp hw i).1
  have := (mem_choices.mp hw' i).1
  omega

def words (K q d : ℕ) : Finset (Fin q → Shape) :=
  (univ.filter (fun v : Fin q → Fin K => Comparison.degree v = d)).biUnion choices

theorem mem_words {w : Fin q → Shape} (hd : d ≤ K) :
    w ∈ words K q d ↔ (∀ i, (w i).roots = 1) ∧ (∑ i, (w i).degree) = d := by
  constructor
  · intro h
    obtain ⟨v,hv,hw⟩ := mem_biUnion.mp h
    have he := mem_choices.mp hw
    exact ⟨fun i => (he i).2, (sum_congr rfl fun i _ => (he i).1).trans (mem_filter.mp hv).2⟩
  · rintro ⟨hw,he⟩
    have hi (i) : (w i).degree ≤ K := by
      apply le_trans _ hd
      rw [← he]
      exact single_le_sum (f := fun j => (w j).degree) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hp (i) : 0 < (w i).degree := by have := (w i).roots_le; have := hw i; omega
    let v : Fin q → Fin K := fun i => ⟨(w i).degree-1,by have := hp i; have := hi i; omega⟩
    have hv (i) : (w i).degree = (v i).val+1 := (Nat.sub_add_cancel (hp i)).symm
    exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _,
      (sum_congr rfl fun i _ => (hv i).symm).trans he⟩,
      mem_choices.mpr fun i => ⟨hv i,hw i⟩⟩

end Fast.Coefficients.Shape
