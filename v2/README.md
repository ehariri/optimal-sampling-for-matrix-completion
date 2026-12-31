# Optimal Sampling and Nonconvex Recovery for Matrix Completion

**Emaan Hariri · Version 2 of [arXiv:2612.47139](https://arxiv.org/abs/2612.47139)**

[Combined paper](paper/optimal-sampling-and-nonconvex-recovery-for-matrix-completion-v2.pdf) · [LaTeX source](paper/main.tex) · [Corollary 3](corollary3/Corollary3.lean) · [Verification log](corollary3/audit.log)

## Reading the proofs

This directory contains two self-contained Lean projects with matching toolchain and Mathlib versions. Each has its own package configuration, proof sources, audit scripts and original audit logs. The [proof of Corollary 3](corollary3/README.md) combines the two projects and has a separate audit.

The documentation and logs inside each project retain the original numbering and historical release instructions. For v2, follow the directory layout and commands on this page. The arXiv source package for v2 contains only the manuscript source. References inside `sampling/` follow *Optimal Sampling for Matrix Completion*, version 1. References inside `nonconvex/` follow the December 29 manuscript of *Optimal Nonconvex Matrix Completion*. See [NUMBERING.md](NUMBERING.md) for the correspondence with the combined paper.

| Subject | Declaration or guide |
| --- | --- |
| Uniform recovery among sampling designs | [`Corollary3.uniform_design`](corollary3/Corollary3.lean) |
| Sampling models and scope | [Guide to the sampling claims](sampling/audit/Claims.md) |
| Nonadaptive sampling with exact leverage scores | [`MatrixCompletion.Nonadaptive.classification`](sampling/MatrixCompletion/NAClassification.lean) |
| Sampling at low success probabilities | [`higher_classification`](sampling/MatrixCompletion/HigherClassification.lean) |
| Nonconvex algorithm and assumptions | [Guide to the nonconvex proofs](nonconvex/audit/REVIEW.md) |
| Recovery from a single observation mask | [`Fast.Rect.physical_optimal`](nonconvex/Fast/RectExecution.lean) |
| Cost for a positive error tolerance | [`Fast.RectRuntime.execute_spec`](nonconvex/Fast/RectRuntimeRun.lean) |
| Optimality under uniform sampling | [`Fast.RectMinimax.minimax_order`](nonconvex/Fast/RectMinimaxRate.lean) |

For the rank-two refinement of the pointwise sampling exponent, the Lean statements take the arithmetic input `FrUnit.RealTower` as an explicit hypothesis. The nonconvex work bound counts exact real operations. The proofs of convergence and the cost of reaching a positive tolerance are separate statements. See the two guides for full verification scope.

## Reproduction

Use Lean 4.24.0 via elan and Python 3.10 or later. Both projects pin their dependencies. On a fresh installation, the cache commands require internet access. If the dependencies and caches are already present, skip those commands.

Starting in the directory containing this README, run the following commands in a POSIX shell.

```sh
(cd sampling && lake exe cache get && bash audit/check.sh)
(cd nonconvex && lake exe cache get && sh audit/check.sh)
python3 corollary3/check.py
```

The scripts compile the project, check the declarations and replay proofs in the Lean kernel. To inspect the statements separately after a successful build, run

```sh
(cd sampling && lake env lean audit/Statements.lean)
(cd nonconvex && lake env lean audit/Statement.lean)
```

To reproduce the finite projection experiments and the separate graph checks, run

```sh
(cd sampling && python3 experiments/projections.py --minimum 2)
(cd sampling && python3 experiments/projections.py --minimum 3)
(cd nonconvex && python3 audit/check_graphs.py)
```

Compare the printed values with [depth 2](sampling/experiments/depth-2.txt), [depth 3](sampling/experiments/depth-3.txt) and the [graph log](nonconvex/audit/graphs.log). The finite checks supplement the proofs.

## Integrity and provenance

The two project trees preserve all files from the original Lean archives, including their own manifests. Only the enclosing directory names have changed. The new proof and its [audit log](corollary3/audit.log) are in `corollary3/`. The original ZIP digests below identify those archives. To check this directory against its top-level file manifest, run `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux.

| Project | Original lean.zip SHA-256 |
| --- | --- |
| Sampling | `ca11e89231ae4ca89cfa96d732baa6933fc9876b9a767038014aa865c517ca7d` |
| Nonconvex | `9db34a8dd60be9155e1cf25cacfe861b815cabbe5834d80c0422c4296d0fa8a5` |

