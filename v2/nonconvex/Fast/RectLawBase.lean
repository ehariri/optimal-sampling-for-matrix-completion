import Fast.GaussianAdaptive

/-!
# Restriction to physical entries and columns

The embeddings may select arbitrary subsets of coordinates. Restriction
of the seed acts before quantization, so the grid can retain the ambient
dimension even on a rectangular problem.
-/

noncomputable section
namespace Fast.RectLaw

variable {I J : Type*} {n₂ N r : ℕ}

def mask (e : I ↪ J) (Θ : Finset J) : Finset I :=
  Θ.preimage e e.injective.injOn

@[simp] theorem mem_mask {e : I ↪ J} {Θ : Finset J} {i : I} :
    i ∈ mask e Θ ↔ e i ∈ Θ := Finset.mem_preimage

def seed (f : Fin n₂ ↪ Fin N) (y : Gaussian.Seed N r) : Gaussian.Seed n₂ r :=
  fun k j i => y k j (f i)

@[simp] theorem seed_apply (f : Fin n₂ ↪ Fin N) (y : Gaussian.Seed N r) (k : ℕ)
    (j : Fin r) (i : Fin n₂) : seed f y k j i = y k j (f i) := rfl

end Fast.RectLaw
