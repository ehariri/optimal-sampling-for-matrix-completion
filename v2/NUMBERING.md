# Optimal Sampling and Nonconvex Recovery for Matrix Completion

## Numbering guide for the Lean projects

The project documentation and audit logs retain the numbers of the two source papers. Use the left column to look up an old reference and the next column to find its counterpart in the combined paper. The label column shows what to search for in the combined LaTeX source. Section numbers are marked with §. Equations are in parentheses.

| Project | Source | Numbering guide |
| --- | --- | --- |
| [sampling](sampling/) | [Optimal Sampling for Matrix Completion, v1](https://arxiv.org/abs/2612.47139v1) | [Sections](#sampling-sections) · [Results](#sampling-results) · [Tables and figures](#sampling-tables-and-figures) · [Equations](#sampling-equations) |
| [nonconvex](nonconvex/) | Optimal Nonconvex Matrix Completion, December 29 manuscript | [Sections](#nonconvex-sections) · [Results](#nonconvex-results) · [Tables and figures](#nonconvex-tables-and-figures) · [Equations](#nonconvex-equations) |

**New comparison in the combined paper.** Corollary 3 (`cor:uniform-design`) relates the uniform algorithm to the sampling bounds. The declaration [`Corollary3.uniform_design`](corollary3/Corollary3.lean) proves it. This comparison first appears in v2. The tables below track numbering only. See the formal verification discussion in the paper for the precise scope of each audit.

## Sampling sections

| Original | Combined | Original heading | Label |
| --- | --- | --- | --- |
| §1 | §1 including §1.4 | Which logarithms are necessary? | `sec:results` |
| §1.1 | §1.1 | The experiment and the high-confidence classification | `sec:design-main` |
| §1.2 | §1.5 | How the rates change with the required success probability | — |
| §1.3 | §1.6 | How the bounds compare | — |
| §2 | §2 | Upper bounds for sampling entries | `sec:upper` |
| §2.1 | §2.1 | Splitting coordinates | — |
| §2.2 | §2.2 | Projecting the observations | — |
| §2.3 | §2.3 | From draws to independent inclusions | `sec:poisson` |
| §2.4 | §2.4 | A comparison for successive sampling | `sec:compare` |
| §3 | §3 | Upper bounds from whole rows and columns | `sec:cross` |
| §4 | §4 | What the observations must reveal | `sec:lower` |
| §4.1 | §4.1 | Matrices with indistinguishable scores | — |
| §4.2 | §4.2 | Pairing indistinguishable inputs | `sec:pair` |
| §5 | §5 | The lower bound for arbitrary randomized masks | `sec:joint` |
| §6 | §6 | The dimension logarithm for entry sampling | `sec:entries` |
| §6.1 | §6.1 | Independent draws with replacement | `sec:iidlower` |
| §6.2 | §6.2 | Independent inclusion and successive weights | — |
| §7 | §7 | Imperfect leverage information | `sec:envelopes` |
| §8 | §16 | Arbitrary success probabilities | `sec:delta` |
| §8.1 | §16.1 | Counting all the missing signs | `sec:missing-signs` |
| §8.2 | §16.2 | Arbitrary masks charged in expectation | — |
| §8.3 | §16.3 | A separation at success probability 1/n | — |
| §9 | §17 | All six models at rank one | `sec:one-delta` |
| §10 | §18 | Fixed budgets at every success level | `sec:delta-fixed` |
| §10.1 | §18.1 | A finite counting bound for every positive success probability | — |
| §10.2 | §18.2 | Arbitrary randomized masks of fixed size | — |
| §10.3 | §18.3 | Flat scores for deterministic lower bounds | — |
| §10.4 | §18.4 | A deterministic design at rank two | — |
| §11 | §19 | Entry sampling at small success probabilities | `sec:delta-entry` |
| §11.1 | §19.1 | Spanning the tangent space gives a short list | — |
| §11.2 | §19.2 | Entropy contraction for a common score profile | — |
| §11.3 | §19.3 | Upper bounds for the three entry models | — |
| §11.4 | §19.4 | Comparison with independent masks for the converse | — |
| §11.5 | §19.5 | Two families of disjoint supports | — |
| §11.6 | §19.6 | Large budgets for independent draws | — |
| §12 | §20 | Independent inclusion at very small success | `sec:rare` |
| §12.1 | §20.1 | An exact threshold for independent inclusions | `sec:delta-rare` |
| §12.1.1 | §20.1.1 | Eliminating the decoder | — |
| §12.2 | §20.2 | The power and leading coefficient at small success | — |
| §12.3 | §20.3 | Borel decoding at a fixed score profile | `sec:bor` |
| §13 | §21 | The rank-two exponent with pointwise decoding | `sec:exponent` |
| §13.1 | §21.1 | A finite test across score profiles | — |
| §13.2 | §21.2 | An arithmetic supply of rotations | — |
| §13.3 | §21.3 | Paying for symmetric shifts | — |
| §13.4 | §21.4 | Planar frames and the observation graph | — |
| §14 | §22 | What survives imperfect score information | `sec:delta-imperfect` |
| §14.1 | §22.1 | The rank-two transition on square matrices | — |
| §14.2 | §22.2 | Rank one with imperfect scores and an expected budget | `sec:imp-one` |
| §14.3 | §22.3 | Rank one with imperfect scores and a fixed budget | `sec:fix-one` |
| §15 | §23 | Fixed-size masks under imperfect information | `sec:fixed` |
| §15.1 | §23.1 | Spanning by a cross | — |
| §15.2 | §23.2 | Grid and block lower bounds | — |
| §16 | §24 | Entry sampling with imperfect information | `sec:impentry` |
| §16.1 | §24.1 | A simultaneous coverage requirement | — |
| §16.2 | §24.2 | Independent draws | — |
| §16.3 | §24.3 | Independent inclusion and successive draws | — |
| §16.4 | §24.4 | A common draw law and a sparse column basis | — |
| §16.5 | §24.5 | Reducing a list under score bounds | — |
| §16.6 | §24.6 | Independent draws through λ = R | — |
| §16.7 | §24.7 | Independent draws beyond λ = R | — |
| §16.8 | §24.8 | Transfers and the small Bernoulli budget | — |
| §16.9 | §24.9 | The Borel dimension bound | — |
| §17 | §25 | What remains open | `sec:outlook` |
| §18 | §26.1 | Formal verification | `sec:sampling-lean` |
| Appendix A | Appendix A | Four observations at rank two | `sec:smallcase` |
| §A.1 | §A.1 | Removing the column scales | — |
| §A.2 | §A.2 | A three-variable test on the flat four-row profile | — |
| §A.3 | §A.3 | A restriction on any four-entry strategy | — |
| §A.4 | §A.4 | Two observations per column suffice for the threshold test | `sec:balanced` |
| §A.5 | §A.5 | Three observed coordinates at arbitrary profiles | — |
| §A.6 | §A.6 | Restrictions on the joint law of the row pairs | — |
| §A.7 | §A.7 | A bound for every mixture | — |
| Appendix B | Appendix B | A finite search for simultaneous collisions | `sec:foursearch` |

## Sampling results

| Original | Combined | Result or subject | Label |
| --- | --- | --- | --- |
| Theorem 1 | Theorem 1 | Nonadaptive minimax classification with exact scores | `thm:main` |
| Proposition 2 | Proposition 4 | Uniform draws | `prop:uniform` |
| Lemma 3 | Lemma 5 | Incoherence after splitting coordinates | `lem:split` |
| Proposition 4 | Proposition 6 | A batch of product draws | `prop:batch` |
| Lemma 5 | Lemma 7 | Successive weighted draws and independent inclusion | `lem:successive` |
| Lemma 6 | Lemma 8 | Spanning the two singular spaces | `lem:span` |
| Lemma 7 | Lemma 9 | Flat scores and local changes | `lem:family` |
| Lemma 8 | Lemma 10 | Missing rectangles under column permutations | `lem:perm` |
| Corollary 9 | Corollary 11 | Leverage sampling at constant error | `cor:leverage` |
| Lemma 10 | Lemma 12 | Missing rectangles under independent inclusion | `lem:bern` |
| Theorem 11 | Theorem 13 | Incoherence and score overestimates | `thm:over` |
| Theorem 12 | Theorem 36 | Expected size of arbitrary randomized masks | `thm:delta-joint` |
| Corollary 13 | Corollary 37 | Expected versus fixed budgets at rank two | `cor:delta-gap` |
| Theorem 14 | Theorem 38 | Rank one across six sampling laws | `thm:delta-one` |
| Theorem 15 | Theorem 39 | Fixed and deterministic masks at all success levels | `thm:delta-fixed` |
| Lemma 16 | Lemma 40 | Fixed budgets for positive success | `lem:delta-grid` |
| Lemma 17 | Lemma 41 | A graph for deterministic sampling | `lem:delta-hit` |
| Lemma 18 | Lemma 42 | Short lists for the rank-two design | `lem:delta-list` |
| Theorem 19 | Theorem 43 | Entry sampling at small success probabilities | `thm:delta-entry` |
| Lemma 20 | Lemma 44 | A list from the tangent-space condition | `lem:delta-list-entry` |
| Theorem 21 | Theorem 45 | Logarithmic bounds at very small success | `thm:delta-log` |
| Theorem 22 | Theorem 46 | Finite-family characterization of independent inclusion | `thm:delta-finite` |
| Proposition 23 | Proposition 47 | Bounds on the sampling exponent | `prop:delta-exponent` |
| Theorem 24 | Theorem 48 | Leading coefficient at small success | `thm:delta-rare` |
| Theorem 25 | Theorem 49 | Borel decoding and rare independent inclusion | `thm:bor` |
| Theorem 26 | Theorem 50 | Comparing pointwise and Borel exponents at rank two | `thm:near` |
| Corollary 27 | Corollary 51 | A rank-two budget range | `cor:window` |
| Lemma 28 | Lemma 52 | Algebraic units and rotations | `lem:units` |
| Lemma 29 | Lemma 53 | Weights for symmetric shifts | `lem:weights` |
| Theorem 30 | Theorem 54 | Expected costs with imperfect scores | `thm:delta-imperfect` |
| Theorem 31 | Theorem 55 | Rank-one expected budgets | `thm:imp-one` |
| Theorem 32 | Theorem 56 | Fixed-size rank-one masks | `thm:fix-one` |
| Corollary 33 | Corollary 57 | Three budgets at success 1/n | `cor:fix-gap` |
| Theorem 34 | Theorem 58 | Fixed-size masks with imperfect information | `thm:fixed` |
| Theorem 35 | Theorem 59 | Entry sampling with imperfect information | `thm:impentry` |
| Lemma 36 | Lemma 60 | A Borel list of candidate matrices | `lem:impentry-tree` |
| Proposition A.1 | Proposition A.1 | Adding a zero column | `prop:padding` |
| Proposition A.2 | Proposition A.2 | Restrictions on observed row pairs | `prop:rich` |
| Theorem A.3 | Theorem A.3 | Balanced masks and finite fibers | `thm:balanced` |
| Proposition A.4 | Proposition A.4 | Three observations in one column | `prop:three` |
| Proposition A.5 | Proposition A.5 | Probability constraints for four-entry masks | `prop:fourmass` |
| Proposition A.6 | Proposition A.6 | Twelve planes | `prop:twelve` |

## Sampling tables and figures

| Original | Combined | Subject | Label |
| --- | --- | --- | --- |
| Table 1 | Table 1 | Sampling guarantees and optimal rates | `tab:prior` |
| Table 2 | Table 3 | Optimal budgets with exact scores | `tab:all` |
| Table 3 | Table 4 | Imperfect information with strict slack | `tab:slack` |
| Figure 1 | Figure 1 | Coordinate splitting in a rank-one example | `fig:split` |
| Figure 2 | Figure 2 | Indistinguishable signs under a fixed mask | `fig:signs` |
| Figure 3 | Figure 4 | Rank-one costs at varying success levels | `fig:fixed` |

## Sampling equations

| Original | Combined | Label |
| --- | --- | --- |
| (1) | (1) | `eq:scores` |
| (2) | (7) | `eq:counts` |
| (3) | (8) | `eq:law` |
| (4) | (9) | `eq:nnp` |
| (5) | (10) | `eq:lift` |
| (6) | (11) | `eq:poisson` |
| (7) | (12) | `eq:cur` |
| (8) | (13) | `eq:necessary` |
| (9) | (14) | `eq:rows` |
| (10) | (15) | `eq:pzero` |
| (11) | (16) | `eq:second` |
| (12) | (17) | `eq:mean` |
| (13) | (18) | `eq:small` |
| (14) | (19) | `eq:meanmiss` |
| (15) | (20) | `eq:over` |
| (16) | (48) | `eq:payoff` |
| (17) | (49) | `eq:survival` |
| (18) | (50) | `eq:delta-det-ambiguity` |
| (19) | (51) | `eq:delta-entropy` |
| (20) | (52) | `eq:delta-bayes` |
| (21) | (53) | `eq:delta-entry-signs` |
| (22) | (54) | `eq:delta-finite` |
| (23) | (55) | `eq:delta-cuts` |
| (24) | (56) | `eq:law-cuts` |
| (25) | (57) | `eq:first-positive` |
| (26) | (58) | `eq:delta-factorial` |
| (27) | (59) | `eq:power-all` |
| (28) | (60) | `eq:score-dimension` |
| (29) | (61) | `eq:rank-two-bracket` |
| (30) | (62) | `eq:fr-capacity` |
| (31) | (63) | `eq:wtest` |
| (32) | (64) | `eq:gramcount` |
| (33) | (65) | `eq:imp-width` |
| (34) | (66) | `eq:imp-cost` |
| (35) | (67) | `eq:imp-hyper` |
| (36) | (68) | `eq:fix-rate` |
| (37) | (69) | `eq:fix-hit` |
| (38) | (70) | `eq:fix-pairs` |
| (39) | (71) | `eq:impentry-draws` |
| (40) | (72) | `eq:impentry-inclusion` |
| (41) | (73) | `eq:impentry-dimension` |
| (42) | (74) | `eq:impentry-floor` |
| (43) | (75) | `eq:impentry-cover` |
| (44) | (76) | `eq:impentry-iid` |
| (45) | (77) | `eq:impentry-law` |
| (46) | (78) | `eq:impentry-entropy` |
| (47) | (79) | `eq:impentry-second` |
| (48) | (80) | `eq:impentry-margin` |
| (49) | (81) | `eq:impentry-block` |
| (A.1) | (A.1) | `eq:fourcore` |
| (A.2) | (A.2) | `eq:duptail` |
| (A.3) | (A.3) | `eq:quartic` |

## Nonconvex sections

| Original | Combined | Original heading | Label |
| --- | --- | --- | --- |
| §1 | §1.2 | Main result | `sec:main` |
| §1.1 | §1.7 | Where the extra logarithms arose | — |
| §1.2 | §1.8 | From hard cuts to smooth continuation | — |
| §2 | §8 | One update per scale | `sec:algorithm` |
| §2.1 | §8.1 | The square estimate used in the proof | — |
| §3 | §9 | Finite expansions of the cutoff | `sec:filter` |
| §4 | §10 | Repeated observations in nested products | `sec:moments` |
| §4.1 | §10.1 | Contraction with exact equalities | — |
| §4.2 | §10.2 | How a matching saves choices | — |
| §4.3 | §10.3 | Trees and frames | — |
| §5 | §11 | A finite comparison valid at all scales | `sec:comparison` |
| §5.1 | §11.1 | Coefficients | — |
| §5.2 | §11.2 | Remainder and weighted powers | — |
| §5.3 | §11.3 | Singular frames without rank agreement | — |
| §6 | §12 | Finite spectral computations | `sec:num` |
| §6.1 | §12.1 | The small matrix routine | `sec:core` |
| §6.2 | §12.2 | Power iteration with a recycled space | — |
| §6.3 | §12.3 | The implemented response | — |
| §7 | §13 | Stability on the original observations | `sec:stability` |
| §8 | §14 | From square estimates to rectangular recovery | `sec:rectangular` |
| §8.1 | §14.1 | A separate scale for each pinned coordinate | `sec:pin-refinement` |
| §8.2 | §14.2 | Coordinate leverage of the computed iterates | `sec:det-refinement` |
| §8.3 | §14.3 | Coupling the entire computation | `sec:couple` |
| §8.4 | §14.4 | Probability on the physical rectangle | `sec:rectlaw` |
| §9 | §15 | A matching lower bound for rectangular matrices | `sec:rect-lower` |
| §10 | §26.2 | Formal verification | `sec:lean` |
| Appendix A | Appendix C | An obstruction for clipped proximal restarts | `sec:prox` |

## Nonconvex results

| Original | Combined | Result or subject | Label |
| --- | --- | --- | --- |
| Theorem 1 | Theorem 2 | Rectangular recovery | `thm:nonconvex` |
| Proposition 2 | Proposition 14 | Recovery on square matrices | `prop:square` |
| Lemma 3 | Lemma 15 | Finite polynomial expansion of the spectral cutoff | `lem:filter` |
| Lemma 4 | Lemma 16 | Lipschitz bound and singular frames | `lem:linear` |
| Lemma 5 | Lemma 17 | Cycle contraction | `lem:cycle` |
| Lemma 6 | Lemma 18 | Matching count | `lem:matching` |
| Lemma 7 | Lemma 19 | Nested moments | `lem:tree` |
| Lemma 8 | Lemma 20 | Simultaneous bounds on the coefficients | `lem:coeff` |
| Lemma 9 | Lemma 21 | Remainder and weighted powers | `lem:tail` |
| Lemma 10 | Lemma 22 | Singular frames near the comparison matrix | `lem:frame` |
| Lemma 11 | Lemma 23 | Accuracy of the small matrix routine | `lem:core` |
| Lemma 12 | Lemma 24 | Power iteration with a recycled space | `lem:power` |
| Lemma 13 | Lemma 25 | Accuracy of the implemented response | `lem:response` |
| Lemma 14 | Lemma 26 | Transport | `lem:transport` |
| Corollary 15 | Corollary 27 | Resolving the last singular direction | `cor:last-direction` |
| Lemma 16 | Lemma 28 | Individual coordinate tests | `lem:pin-coeff` |
| Proposition 17 | Proposition 29 | Coordinate bounds for computed singular vectors | `prop:det-refinement` |
| Lemma 18 | Lemma 30 | Physical iteration | `lem:coupling` |
| Proposition 19 | Proposition 31 | A high-probability event on the physical rectangle | `prop:rectlaw` |
| Theorem 20 | Theorem 32 | Lower bound for the two uniform sampling laws | `thm:rect-lower` |
| Lemma 21 | Lemma 33 | Equal row energies and localized supports | `lem:rect-frame` |
| Lemma 22 | Lemma 34 | Disjoint rectangles with independent signs | `lem:rect-signs` |
| Corollary 23 | Corollary 35 | Minimax order | `cor:minimax` |
| Proposition A.1 | Proposition C.1 | Obstruction for clipped proximal restarts | `prop:clip` |

## Nonconvex tables and figures

| Original | Combined | Subject | Label |
| --- | --- | --- | --- |
| Table 1 | Table 2 | Algorithms under uniform Bernoulli sampling | `tab:progress` |
| Figure 1 | Figure 3 | A vertex with five children | `fig:path` |

## Nonconvex equations

| Original | Combined | Label |
| --- | --- | --- |
| (1) | (2) | `eq:inco` |
| (2) | (3) | `eq:rate` |
| (3) | (4) | `eq:target` |
| (4) | (5) | `eq:rectscores` |
| (5) | (6) | `eq:time` |
| (6) | (21) | `eq:duhamel` |
| (7) | (22) | `eq:gevrey` |
| (8) | (23) | `eq:fourier` |
| (9) | (24) | `eq:rip` |
| (10) | (25) | `eq:count` |
| (11) | (26) | `eq:tree` |
| (12) | (27) | `eq:treebound` |
| (13) | (28) | `eq:forestbound` |
| (14) | (29) | `eq:excess` |
| (15) | (30) | `eq:initial` |
| (16) | (31) | `eq:poly` |
| (17) | (32) | `eq:coeff` |
| (18) | (33) | `eq:shrink` |
| (19) | (34) | `eq:residual` |
| (20) | (35) | `eq:weighted` |
| (21) | (36) | `eq:support` |
| (22) | (37) | `eq:core` |
| (23) | (38) | `eq:slack` |
| (24) | (39) | `eq:power` |
| (25) | (40) | `eq:response` |
| (26) | (41) | `eq:ind` |
| (27) | (42) | `eq:projected` |
| (28) | (43) | `eq:pin-scale` |
| (29) | (44) | `eq:pin-coeff` |
| (30) | (45) | `eq:det-leverage` |
| (31) | (46) | `eq:rectfailure` |
| (32) | (47) | `eq:rect-lower-budget` |
| (A.1) | (C.1) | `eq:block` |
