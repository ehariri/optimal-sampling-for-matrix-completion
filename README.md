# Optimal Sampling for Matrix Completion

Emaan Hariri · [Paper (PDF)](paper/optimal-sampling-for-matrix-completion.pdf) · [LaTeX](paper/main.tex) · [Results and proof guide](RESULTS.md) · [Claim index](audit/Claims.md)

How many entries are needed to recover a low-rank matrix when the sampler knows the row and column leverage scores? The sampler chooses every position before seeing any values.

For rank $r\ge 2$, exact leverage scores and failure probability at most $1/10$, let $L=\max(n,m)$ and $D=n+m$. The following comparisons give minimax orders for an $n\times m$ matrix.

| Sampling rule | What counts toward the budget | Optimal order |
| --- | --- | --- |
| Independent draws from one law | All draws, including repeats | $\Theta(rL\log D)$ |
| Independent entry inclusion | Expected distinct entries | $\Theta(\min\{nm,rL\log D\})$ |
| Arbitrary randomized mask | Expected distinct entries | $\Theta(\min\{nm,rL\log r\})$ |
| Deterministic mask | Worst-case distinct entries | $\Theta(nm)$ |

The [six-model comparison](MatrixCompletion/NAClassification.lean) also covers fixed-size masks and successive sampling. The [proof guide](RESULTS.md) gives the rank-one cases, imperfect scores, rare success and the distinction between pointwise and Borel decoding.

## Verify the proofs

This checkout contains the Lean project and experiments described in the paper's ancillary file. With Git and [elan](https://lean-lang.org/install/) installed, run these commands from the repository root.

```bash
lake exe cache get
bash audit/check.sh
```

The [audit](audit/check.sh) builds the project with Lean 4.24.0, checks the [statements](audit/Statements.lean) and [axiom dependencies](audit/ProofAudit.lean), then [replays the proofs](audit/Replay.lean). The [recorded run](audit/clean-build.txt) checked 5,507 declarations across 481 modules and skipped eight runtime helpers. Run `lake env lean audit/Statements.lean` to see the hypotheses and signatures.

**Scope of the rank-two result.** Theorem 26 and Corollary 27 use [`FrUnit.RealTower`](MatrixCompletion/FrUnitReal.lean) as an explicit hypothesis in Lean. Section 13.2 supplies the number-theoretic input from Sawin. The other sampling bounds do not depend on it.

## Reproduce Appendix B

The [finite search](experiments/projections.py) uses Python 3.10 or later and the standard library. It is independent of the Lean audit.

```bash
python3 experiments/projections.py --minimum 2
python3 experiments/projections.py --minimum 3
```

Compare the outputs with the logs for [multiplicity two](experiments/depth-2.txt) and [multiplicity three](experiments/depth-3.txt). In the largest family, 67,680 of 5,319,064 triples survive at multiplicity two and none at multiplicity three. This calculation covers the finite families in Appendix B.

## Check the files and build the paper

On a fresh checkout, verify the [checksums](SHA256SUMS) with `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`. To typeset the manuscript with a LaTeX distribution and `latexmk`, run the following from the repository root. The build goes into `paper/build/`, leaving the reference PDF intact.

```bash
cd paper
latexmk -pdf -outdir=build -interaction=nonstopmode -halt-on-error main.tex
```

The manuscript's formal verification section describes the scope of the checks and acknowledges AI assistance.
