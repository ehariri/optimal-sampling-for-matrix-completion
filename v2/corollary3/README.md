# Corollary 3 · Uniform sampling among nonadaptive designs

The declaration [`Corollary3.uniform_design`](Corollary3.lean) proves the comparison on page 4 of *Optimal Sampling and Nonconvex Recovery for Matrix Completion*. The theorem chooses one absolute constant before the dimensions, rank and incoherence parameter. Use [Statement.lean](Statement.lean) to inspect its types and [audit.log](audit.log) for the checked output.

## What is checked

Here `n` is the larger dimension, `m` the smaller, `2 ≤ r ≤ m ≤ n`, and `1 ≤ μ`. The error bound is 1/10 on each fixed admissible input. The sampler has the dimensions, rank and incoherence bound. It has no leverage oracle.

| Model in Lean | Cost up to absolute constants |
| --- | --- |
| `bernoulli` and `successive` | `min (n*m) (μ*r*n*log n)` |
| `joint` and `fixed` | `min (n*m) (μ*r*n*log r)` |
| `deterministic` | `n*m` |

[Rates.lean](Corollary3/Rates.lean) bounds each actual `blindBudget` between the displayed cost divided by 2²⁰ and the cost multiplied by 2⁵³. These are comparison constants from the sampling proof. The recovery construction has its own absolute constant.

[Attainment.lean](Corollary3/Attainment.lean) chooses a single integer `k` and probability `p` with `p*n*m = k`. It handles the ceiling and the full-observation cap and proves the physical guarantee and success of the nonconvex limit decoder under both laws. The smallest dimension case `n = m = r = 2` is included. Exact recovery is a limit statement. Finite operation counts apply to a positive tolerance.

[Uniform.lean](Corollary3/Uniform.lean) proves from the successive draw recursion that equal weights produce a uniform subset. The proof includes the empty and full subsets.

[Laws.lean](Corollary3/Laws.lean) identifies the observation records, transfers the SVD without changing its factors, and proves that the risk equals one minus the success probability. Both laws have cost `k` and the same decoder witnesses the two risk guarantees. [Corollary3.lean](Corollary3.lean) combines these facts with the five two-sided bounds.

## Running the audit

Keep this folder beside `sampling/` and `nonconvex/`. With Lean 4.24.0, Lake and Python 3.10 or later, run the following from the repository’s `v2/` directory. If the pinned Mathlib dependencies are already cached under `sampling/`, the first line is optional.

```sh
(cd sampling && lake exe cache get)
python3 corollary3/check.py
```

The two independent libraries share several declaration names, including `MatrixCompletion.CompactSVD`. [check.py](check.py) checks their dependency pins, takes a build copy of the Fast sources, and replaces `MatrixCompletion` with `RecoveryMatrix` in that copy. The originals stay intact. Lean checks both libraries together with the explicit SVD conversion and risk identity. The build cache defaults to `corollary3/.lake/comparison/`.

[Replay.lean](Replay.lean) checks the final theorem's dependencies, including the original minimax classification and the physical recovery and decoder theorems. It checks the axiom list and sends the comparison and its project dependencies to the kernel over Mathlib. It rejects a missing theorem, a missing required dependency, conflicting declarations, any skipped declaration in the five new modules, or an axiom beyond `propext`, `Classical.choice` and `Quot.sound` in the new proof. Replay totals include imported project declarations and overlap with the two original audits.
