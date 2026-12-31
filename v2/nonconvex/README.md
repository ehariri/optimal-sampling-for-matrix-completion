# Optimal Nonconvex Matrix Completion

Emaan Hariri · December 2026

[Physical algorithm theorem](Fast/RectExecution.lean) · [Minimax theorem](Fast/RectMinimaxRate.lean) · [Proof map](audit/REVIEW.md) · [Printed Lean statements](audit/statements.txt)

## Rectangular recovery

Fix a real \(n_1\times n_2\) target \(M=U\Sigma V^\top\) before sampling. Put \(N=\max(n_1,n_2)\ge2\), \(s=\min(n_1,n_2)\), \(L=Ns\). The compact decomposition has \(1\le r\le s\) positive singular values. Assume \(\mu\ge1\) and the standard leverage bounds \(\ell_i(U)\le\mu r/n_1,\ \ell_j(V)\le\mu r/n_2\).

[`Fast.Rect.physical_optimal`](Fast/RectExecution.lean) places a universal constant \(D\ge2\) before all problem parameters. It covers both laws.

| Observation model | Sufficient sampling level |
| --- | --- |
| Independent Bernoulli entries | \(1\ge p\ge\min\{1,D\mu r\log(2N)/s\}\) |
| Uniform subset of exactly \(m\) distinct entries | \(L\ge m\ge\min\{L,\lceil D\mu rN\log(2N)\rceil\}\), with \(p=m/L\) |

One mask gives the initial scale and all subsequent corrections. At \(p=1\) the algorithm returns the data. Otherwise the [streaming recurrence](Fast/RectRuntimeRun.lean) retains thin rectangular factors and uses independent rounded \(n_2\times r\) Gaussian starts. The estimator needs the rank, dimensions and sampling fraction. It never uses the SVD, leverage scores, coherence parameter or threshold constant.

With probability at least \(1-N^{-10}\) over observations and internal randomness, a single event works for every \(k\ge1\), every filling of the unobserved entries, and every \(0<\varepsilon<1\). The estimates have rank at most \(r\), converge to \(M\), and satisfy

\[
 \|Z_k-M\|_{\rm op}\le15\,2^{-k}\|M\|_F,\qquad
 \|Z_k-M\|_F\le15\sqrt{2r}\,2^{-k}\|M\|_F .
\]

[`Rect.Recovers.scores`](Fast/RectScores.lean) gives the following inequalities for every compact SVD of each output, including empty frames.

\[
 \ell_i(U_k)\le 4\max\{N^{-1},\ell_i(U)\}\le4\mu r/n_1,\qquad
 \ell_j(V_k)\le 4\max\{N^{-1},\ell_j(V)\}\le4\mu r/n_2.
\]

`Rect.square` sets \(n_1=n_2=n\), giving \(O(\mu nr\log n)\) up to saturation. Rank may grow and aspect ratios are unrestricted. The theorem is pointwise in the target.

## Accuracy and work

Exact recovery is the limit. Relative Frobenius error at most \(\varepsilon\) holds after \(\lceil\log_2(24\sqrt r/\varepsilon)\rceil\) steps. The specified schedule, for \(m=|\Omega|\), uses at most

\[
 24{,}002{,}400(mr+Nr^2)\log(2N)\log(2r/\varepsilon)
 \quad\text{operations and}\quad 512(m+Nr)\quad\text{words}.
\]

At the respective thresholds the work is \(O(\mu Nr^2\log^2(2N)\log(2r/\varepsilon))\). Both sampling and relative-accuracy work are independent of the condition number. The universal sampling constant is existential and large. The paper explains the separate logarithmic dependence on \(\kappa\) for resolving the last singular direction.

The cost model charges exact real arithmetic, comparisons, square roots and standard normal draws. `RectRuntime.execute_spec` verifies the returned factors or copy, accuracy and the cost bounds. The schedule counts thin products, sparse operations, quantization, QR and the finite spectral routines. The definitions use noncomputable reals. The claims exclude compiled performance, machine memory allocation, floating-point errors and bit complexity.

## Necessity

For \(N\ge16\) and budget \(b=pL\) or \(m\), suppose \(b\le\min\{L,\mu rN\log(2N)\}/128\). [`LowerBound.lower_bound` and `convergence_lower`](Fast/LowerBound.lean) give, for any randomized decoder or trajectory law, a fixed admissible matrix with all positive singular values one on which success has probability at most \(48/(2N)^{7/8}\). This vanishes as \(N\) grows. [`RectMinimax.class_order`](Fast/RectClass.lean) combines the bounds for every class between this subclass and the full incoherent class. This is order optimality, including saturation. The smallest sufficient fraction in the saturated regime is not determined.

## Recheck

Lean 4.24.0 and mathlib are pinned. The project includes the required isometry and sign-family arguments adapted from E. Hariri's earlier work with attribution in the corresponding sources. No sibling research project is required. The archive omits external packages and build products. After making the pinned packages and mathlib cache available, use the following commands from the project root.

```sh
shasum -a 256 -c SHA256SUMS
sh audit/check.sh
python3 audit/check_graphs.py
```

To repeat all proof checks in a new temporary directory with an empty project build cache, run `python3 audit/cold.py`. This shares only the pinned external package directory.

The check script builds the umbrella module, audits dependencies, reports named axiom dependencies, prints key statements and replays the safe project declarations against the imported libraries. The graph enumeration is an independent small-case check.

[Build](audit/build.log) · [Dependencies](audit/dependencies.log) · [Axioms](audit/axioms.txt) · [Kernel replay](audit/replay.log) · [Small cases](audit/graphs.log)
