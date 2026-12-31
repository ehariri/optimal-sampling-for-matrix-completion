# Optimal Sampling for Matrix Completion

**Emaan Hariri · December 29, 2026 · Nonadaptive sampling · arXiv draft**

[Opening claims and verification](audit/Claims.md) · [Product plan](MatrixCompletion/LevPlan.lean) · [Six-law comparison](MatrixCompletion/NAClassification.lean) · [Six models at higher ranks](MatrixCompletion/HigherClassification.lean) · [Borel threshold](MatrixCompletion/BorFixed.lean) · [Leading coefficient](MatrixCompletion/Lead.lean) · [Exact tests and power law](MatrixCompletion/CutClassification.lean) · [Fixed size](MatrixCompletion/FixClassification.lean) · [Expected size](MatrixCompletion/ImpClassification.lean) · [Mask models](MatrixCompletion/NAClass.lean) · [I.i.d. model](MatrixCompletion/NAConfidence.lean) · [Proof audit](audit/clean-build.txt)

Table 1 compares previous guarantees with the sharp bounds. Table 2 gives the six nonadaptive rates for exact scores. Table 3 covers imperfect information and distinguishes matching rates from bounds that can leave a gap. The manuscript also gives the fixed and expected rank-one classifications with imperfect scores. It supersedes *Optimal Matrix Completion with Leverage Scores* and retains all of that paper’s results. The earlier theorem names remain available under `MatrixCompletion.Leverage`.

The [uniform companion](https://arxiv.org/abs/2611.40571) removes the extra logarithm in the nuclear-norm guarantee under standard incoherence. This paper asks how much a sampler can save by designing the law before observing any values.

With exact leverage scores and error $1/10$, a positive rounded product law and ordinary nuclear-norm minimization attain $\Theta(rL\log D)$ i.i.d. draws including repeats. This holds at all positive ranks. The lower bound covers any score-based i.i.d. law, even with dependence between the two coordinates of a draw, and any randomized decoder. Independent inclusion has its own budget. For $r\ge2$, Poissonization gives the optimal $\Theta(\min(N,rL\log D))$ expected entries. The classical additive rule with one logarithm remains open. At rank one a deterministic cross costs order $L$.

With exact scores at ranks $r\ge2$ the optimal cost of an arbitrary randomized pattern is $\Theta(\min(N,rL\log r))$ at error $1/10$. The lower bound allows every joint law on masks under an expected budget, and the upper bound works with a common fixed count. Here $L$ is the longer dimension, $D$ the sum of the dimensions and $N$ the number of entries.

On an $n\times n$ matrix at fixed rank $r\ge 2$ and constant error, independent sampling and successive weighted draws cost $\Theta(n\log n)$. Arbitrary randomized patterns cost $\Theta(n)$, attained by whole rows and columns. Deterministic patterns cost $\Theta(n^2)$ in the worst case.

The full archive includes the manuscript, PDF and LaTeX sources in `paper/`. The Lean-only archive contains the complete formal development and audits. Both include the finite experiments. Neither requires an earlier matrix completion project.

## Exact tests and rare success

At each exact score profile let $w$ be the distribution of the set of observed entries. A pointwise decoder with worst-case success $q$ exists exactly when every finite set $G$ of targets at that profile satisfies

$$q|G|\le \sum_A w_A |\pi_A G|.$$

Here $\pi_A G$ is the set of distinguishable observations of $G$ on $A$. One law passes all the tests for that profile. For i.i.d. draws we charge the length of the ordered record, including repetitions.

- [CutNecessary](MatrixCompletion/CutNecessary.lean), [CutHall](MatrixCompletion/CutHall.lean), [CutFinite](MatrixCompletion/CutFinite.lean), [CutDecoder](MatrixCompletion/CutDecoder.lean) and [CutCompact](MatrixCompletion/CutCompact.lean) establish **solves_iff_cuts**. The proof matches copies of targets to copies of observations, takes a limit on finite families and uses compactness across families.
- [CutClassification](MatrixCompletion/CutClassification.lean) and [CutIID](MatrixCompletion/CutIID.lean) prove **masks_iff_cuts** and **iid_iff_cuts**. These exact criteria eliminate the decoder for all six laws. They need not give a finite algorithm.
- **bern_threshold** and [bern_minimum](MatrixCompletion/CutMinimum.lean) give the Bernoulli budget test and attainment of the minimum. For each finite family a single inclusion vector must satisfy every subfamily inequality.
- [CutFixed](MatrixCompletion/CutFixed.lean), [CutPower](MatrixCompletion/CutPower.lean) and [CutClassification](MatrixCompletion/CutClassification.lean) identify $d$ as the smallest fixed mask size that admits positive uniform success. **bern_power** proves $q\,d!\le K_{\rm Bern}(q)^d\le C_{n,m,r}q$ for all $0\le q\le1$. The constant in the upper bound may depend on shape and rank.

[LeadExact](MatrixCompletion/LeadExact.lean) expresses the finite-family extrema and [Lead](MatrixCompletion/Lead.lean) proves `bern_leading` and `bern_leading_equiv`. At fixed dimensions, $V(b)\sim H_* b^d$ and $K_{\rm Bern}(q)\sim(q/H_*)^{1/d}$. The explicit examples are $H_*=2^{-(n+m-2)}$ at [rank one](MatrixCompletion/BorCodimOne.lean) and $H_*=N^{-N}$ at [square full rank](MatrixCompletion/LeadSquare.lean). [LeadHierarchy](MatrixCompletion/LeadHierarchy.lean) proves that bounding the size of each test family gives lower bounds increasing to the exact budget.

## Borel decoding

The default decoder specifies an output law separately at each observation. [BorModel](MatrixCompletion/BorModel.lean) requires a Markov kernel in the observed real values for each fixed score profile and finite record. No joint measurability across profiles is assumed. The sampler still chooses the entire mask before seeing any data.

Write $n\ge m\ge r\ge1$, $R=nr$ and $D_*=r^2+(r-1)((n-r-1)_++(m-r-1)_+)$. Theorem 25 has three conclusions.

* [`bor_first` and `bor_power`](MatrixCompletion/BorFixed.lean) identify $D_*$ as the first fixed size with positive uniform success and prove $D_*!\,q\le K_{\rm Bor}(q)^{D_*}\le C_{n,m,r}q$ for $0\le q\le1$.
* [`bor_rare`](MatrixCompletion/HigherClassification.lean) gives $\frac1{2e} Rq^{1/D_*}\le K_{\rm Bor}(q)\le4096e^{34} Rq^{1/D_*}$ for $r\ge2$ and $-\log q\ge R$. At rank two and $m\ge3$ the denominator of the exponent is $n+m-2$.
* [`pointwise_degree` and `pointwise_two`](MatrixCompletion/BorFixed.lean) give $r^2\le d\le D_*$ and the stronger rank-two bracket. [`codim_first`](MatrixCompletion/BorCodim.lean) gives $d=r^2$ when $n\le r+1$. [`bern_square_full`](MatrixCompletion/BorFull.lean) gives $K_{\rm Bern}=K_{\rm Bor}=Nq^{1/N}$ at square full rank. The general formula for $d$ is open.

[BorPatch](MatrixCompletion/BorPatch.lean) constructs a smooth fixed-score family. [BorCategory](MatrixCompletion/BorCategory.lean), [BorFiber](MatrixCompletion/BorFiber.lean) and [BorLower](MatrixCompletion/BorLower.lean) show that every short record fails on a common target. The upper bound uses [dual bases](MatrixCompletion/BorGauge.lean), [projection tangents](MatrixCompletion/BorDimension.lean), [chart equations](MatrixCompletion/BorEnumSystem.lean), [polynomial counting](MatrixCompletion/BorPoly.lean) and [Borel enumeration](MatrixCompletion/BorEnum.lean). [BorAtlas](MatrixCompletion/BorAtlas.lean) combines them. [HigherUpper](MatrixCompletion/HigherUpper.lean) proves feasibility at $q=e^{-R}$ and [BorRare](MatrixCompletion/BorRare.lean) extends the upper bound to smaller $q$.

## Pointwise rank two and the arithmetic input

[FrRankTwo](MatrixCompletion/FrRankTwo.lean) gives `fr_exponent_real`, `fr_exponent_ratio_real` and `fr_window_real` for Theorem 26 and Corollary 27. For exact scores with $n\ge m\ge2$ and $S=n+m$, the deficit $D_*-d$ is at most a constant times $\min(m,S^{1/3})$. This gives a matching $2nq^{1/D_*}$ order for $2n\le-\log q\le S^2/\min(m,S^{1/3})$.

**Explicit external hypothesis.** [FrUnitReal](MatrixCompletion/FrUnitReal.lean) states `FrUnit.RealTower`, existence of totally real fields of unbounded degree with uniformly bounded root discriminant. This is a hypothesis of the three preceding Lean theorems. Section 13.2 supplies it using [Sawin, Lemmas 11 and 12](https://arxiv.org/pdf/2605.20579#page=11) with no prescribed primes. Lean proves the sextic field construction, bounds the discriminant, counts rotations and possible Gram matrices, and proves the weighted projection estimates from there. No additional axiom is declared. All other sampling results here are independent of the field hypothesis.

[FrProject](MatrixCompletion/FrProject.lean) removes column scales and [FrProjectPad](MatrixCompletion/FrProjectPad.lean) equates the thresholds for $m=r$ and $m=r+1$. [FrProjectRestriction](MatrixCompletion/FrProjectRestriction.lean) proves the obstruction on four-entry masks at the flat profile. The $4\times2$ threshold itself is still either four or five. The restricted-mask obstruction alone cannot decide that question.

The equivalence on the flat profile is [Four.flat_iff_sparse](MatrixCompletion/FrProjectConverse.lean). [FrInteger](MatrixCompletion/FrInteger.lean) bounds the full integer family of height $M$ by $7{,}464{,}960 M^4$ via Gaussian divisors.

## Four observations at rank two

**The threshold for $4\times2$ and $4\times3$ is still open.** It is four for both shapes or five for both. Appendix A treats the unrestricted decoder. Appendix B reports the finite search. These finite results are independent of the field hypothesis.

* [FourBalanced](MatrixCompletion/FourBalanced.lean) proves the reduction in Theorem A.3. On $n\times2$, if any four-entry law gives positive uniform success, so does choosing a uniform pair of rows independently in each column. The two success probabilities may differ.
* [FourCore](MatrixCompletion/FourCore.lean) gives the exact alternative in `Four.four_cores`. Take nonempty finite families of column-normalized targets with a common support and one exact score profile per family. For each of 36 balanced masks, group the targets by the two projective observations, using a separate symbol for an all-zero pair. Five observations are necessary exactly when for every integer $K$ there is a family in which **every nonempty group for every mask** has at least $K$ members. The profile may depend on $K$. To prove four suffice, it is enough to give a single $K$ for which each family has some nonempty group smaller than $K$.
* [FourGlobal](MatrixCompletion/FourGlobal.lean) gives the 38-image criterion for arbitrary profiles. [FourProfile](MatrixCompletion/FourProfile.lean) proves Proposition A.4, which allows at most 16 completed columns and 64 pairs of a column and a column space when the omitted leverage is below one.
* [FourMass](MatrixCompletion/FourMass.lean) proves Proposition A.5. For each identity or double transposition $\sigma$, success $q$ on the flat profile requires at least $q$ mass on balanced masks whose row pairs satisfy $A\ne\sigma(B)$. The theorem also covers masks that always include one specified row in one column when balanced.
* [FourDuplicate](MatrixCompletion/FourDuplicate.lean) and [FourTail](MatrixCompletion/FourTail.lean) prove the bound $q\le\Pr(\mathrm{balanced})/12+\Pr(|\Omega|\ge5)$ for arbitrary flat-profile laws. In particular any four-entry strategy has $q\le1/12$. [FourCoefficient](MatrixCompletion/FourCoefficient.lean) proves $V(b)\le 3b^4/4096+b^5/120$ for independent sampling and the conditional quartic coefficient bound in Proposition A.6.
* [FourLarger](MatrixCompletion/FourLarger.lean) proves that a five-entry obstruction gives $d\ge5$ for all $n\ge4$ and $m\ge2$ at rank two. `Four.four_bern` in [FourCore](MatrixCompletion/FourCore.lean) gives the fixed-shape Bernoulli equivalents in the two cases. It does not assert a dimension-uniform asymptotic.

### Finite experiments

With Python 3.10 or later, run the [rational search](experiments/projections.py) from the project root.

```sh
python3 experiments/projections.py --minimum 2
python3 experiments/projections.py --minimum 3
```

The [first](experiments/depth-2.txt) and [second](experiments/depth-3.txt) logs give counts before and after each round of simultaneous deletion. In the largest search 67,680 of 5,319,064 triples survive at multiplicity two and none at multiplicity three. These computations are separate from the Lean proofs and cover only the stated finite rational families.

## Rank one with imperfect leverage information

Theorems 31 and 32 compare expected and fixed budgets for arbitrary nonadaptive masks. All new declarations are in `MatrixCompletion.Nonadaptive`. Let $n\ge m\ge1$, $\alpha\ge1$, and $q=1-\delta$. The sampler and decoder either know only the incoherence bound, or receive coordinatewise upper bounds on both leverage vectors of total mass at most $\alpha$ per side. Every target must meet the success guarantee.

### Expected size

Theorem 31 gives the formal budgets `blindBudget .joint` and `envelopeBudget .joint`. The expected cost bound must hold for every admissible profile.

Set $b=\lceil m/\alpha\rceil$, $c=m-b+1$ and $\gamma=1-1/\alpha$. For $0<\delta\le1/10$, define $W=1$ at $\alpha=1$, and otherwise
$$W=1+\min\left\{m\gamma,\frac{\log(2/\delta)}{-\log\gamma}\right\}.$$

| Requirement | Lower bound for both | Upper bound for both | Lean theorem |
| --- | --- | --- | --- |
| $0\le q\le9/10$ | $qn\min\{\alpha,m\}/2$ | $256qn\min\{\alpha,m\}$ | [`imp_low`](MatrixCompletion/ImpClassification.lean) |
| $0<\delta\le1/10$ | $nW/18$ | $4nW$ | [`imp_high`](MatrixCompletion/ImpClassification.lean) |
| $\delta=0$ | $nc$ | $8nc$ | [`imp_zero`](MatrixCompletion/ImpClassification.lean) |

For $0<q<1$, the exact budgets are $q(n+m-1)$ at $\alpha=1$ by [`imp_endpoint`](MatrixCompletion/ImpEndpoint.lean), and $qnm$ at $\alpha\ge m$ by [`imp_saturated`](MatrixCompletion/ImpSaturated.lean). Both models have the same order throughout. The theorem does not assert exact equality of their budgets at intermediate $\alpha$.

**Lower bounds.** [ImpFamily](MatrixCompletion/ImpFamily.lean) gives independent signs to all rows on a hidden support of size $b$. [ImpRisk](MatrixCompletion/ImpRisk.lean) varies the common scale to rule out recovery from an all-zero record and proves that expected coverage of the rows on the support is at least $qn$. [ImpLow](MatrixCompletion/ImpLow.lean) proves the sharper bound $qnm/b$. [ImpHyper](MatrixCompletion/ImpHyper.lean) counts the supports missed by each row. [ImpFactor](MatrixCompletion/ImpFactor.lean) and [ImpHigh](MatrixCompletion/ImpHigh.lean) compare this exact probability with the geometric rate under arbitrary mask dependence. [ImpNoError](MatrixCompletion/ImpNoError.lean) gives the zero-error lower bound.

**Upper bounds.** [ImpThin](MatrixCompletion/ImpThin.lean) runs a constant-confidence cross on a fraction of trials. [ImpRandom](MatrixCompletion/ImpRandom.lean) controls failure of a weighted cross by $2\gamma^k$ with $k$ draws per side. [ImpDet](MatrixCompletion/ImpDet.lean) forces a nonzero pivot by retaining high-weight rows and columns. [ImpRate](MatrixCompletion/ImpRate.lean) chooses the cheaper high-confidence plan.

### Fixed-size randomized masks

Theorem 32 gives the common-count classification for all $0\le\delta\le1$. In `blindBudget .fixed` and `envelopeBudget .fixed`, the number of distinct entries is fixed before the experiment. It is the same on every positive-probability trial and for every admissible pair of upper vectors. The record can reveal how the mask was drawn, and the decision rule can use independent randomness. No entry is chosen after seeing a value.

Let $h=n+m-1$, $\beta_d=\min\{\alpha,d\}$, $A=m\beta_n$ and $B=n\beta_m$. Define
$$K=\max\{n,qB,\sqrt{qAB}\}.$$
The [main bounds](MatrixCompletion/FixClassification.lean) compare the two minimax counts in the order $L_0\le K_{\rm inc}\le K_{\rm over}\le U_0$.

| Parameter range | $L_0$ | $U_0$ | Lean declarations |
| --- | --- | --- | --- |
| $\alpha>1$, $0<q\le9/10$ | $\max\{h,K/4\}$ | $18K$ | `fix_low`, [`fix_floor`](MatrixCompletion/FixFloor.lean) |
| $\alpha\ge1$, $0<\delta\le1/10$ | $nW/18$ | $4nW$ | `fix_high` |
| $\alpha\ge1$, $\delta=0$ | $nc$ | $8nc$ | `fix_zero` |

The exact cases include the following.

* At $\alpha>1$ and $0<q\le1/(\beta_n\beta_m)$ both counts equal $h$ by `fix_small`. For $m=1$ the floor $h=n$ and full observation give equality at every $q>0$.
* At $\alpha=1$ and $q>0$ both counts equal $\max\{1,\lceil h+\log_2 q\rceil\}$. [FixEndpoint](MatrixCompletion/FixEndpoint.lean) proves the equivalent least-integer characterization `fix_endpoint` and the feasibility criterion `fix_endpoint_iff` via `bitSuccess`. At $q=0$, `fix_error_one` gives zero for all $\alpha\ge1$.

**The lower bounds.** [FixFamily](MatrixCompletion/FixFamily.lean) constructs admissible rank-one matrices from finite grids of factor values. [FixFloor](MatrixCompletion/FixFloor.lean) anchors a row and bounds the number of different observations on the grid. [FixRisk](MatrixCompletion/FixRisk.lean) forces simultaneous coverage of every active row and column with probability at least $q$ when both supports allow strict score slack. [FixPairs](MatrixCompletion/FixPairs.lean) counts ordered pairs of active observations sharing neither coordinate. [FixHyper](MatrixCompletion/FixHyper.lean) averages over both supports, and [FixAverage](MatrixCompletion/FixAverage.lean) gives equation (38). [FixSizes](MatrixCompletion/FixSizes.lean) and [FixLower](MatrixCompletion/FixLower.lean) prove $\sqrt{qAB}\le4k$ and combine this with the dimension and expected-cost lower bounds.

**The designs.** [FixCross](MatrixCompletion/FixCross.lean) draws rows and columns independently, using the better guaranteed hit probability on each axis. It pads the union to a common count before seeing any data. [FixRate](MatrixCompletion/FixRate.lean) verifies that $\lceil8K/m\rceil$ row draws and $\lceil8K/n\rceil$ column draws suffice for $0<q\le9/10$. [FixHigh](MatrixCompletion/FixHigh.lean) compares geometric failure with the deterministic cap.

**A three-way separation.** At $\alpha=n$ and success $1/n$ on an $n\times n$ matrix, $n\ge2$, the expected budget is exactly $n$, the fixed budget lies between $n^{3/2}/4$ and $18n^{3/2}$, and the deterministic budget is exactly $n^2$. See Corollary 33, Figure 3, [FixSeparation](MatrixCompletion/FixSeparation.lean) and [FixFull](MatrixCompletion/FixFull.lean).

## Arbitrary error with exact scores

Table 2 of the manuscript compares the six models. Write $n\ge m$, $N=nm$, $R=nr$, $h=n+m-1$, $q=1-\delta$, $\lambda=-\log q$ and $0<\delta<1$. The table below lists the main **Lean-verified** extensions. Names are relative to `MatrixCompletion.Nonadaptive`.

| Result | Declaration |
| --- | --- |
| All six costs for $r\ge2$ under exact scores. No auxiliary list or recovery assumption is needed. | [`higher_classification`](MatrixCompletion/HigherClassification.lean) |
| Fixed size at higher ranks. The rate $P=\min(N,R(1+\log^+(r/\lambda)))$ has factors $1/96$ and $8$. | [`higher_fixed_all`](MatrixCompletion/HigherFixed.lean) |
| Deterministic masks at rank two. With $t=1+\lambda$ the rate $\min(N,N/t+n(1+\log^+(n/t)))$ has factors $1/64$ and $2^{14}$. For ranks at least three the cost lies in $[N/16,N]$. | [`det_two_all`](MatrixCompletion/HigherDetUpper.lean), [`higher_det_all`](MatrixCompletion/HigherDet.lean) |
| With $T=R(1+\log^+(R/\lambda))$, i.i.d. draws cost order $T$ and successive draws cost order $\min(N,T)$. The latter rate holds for independent inclusion at $\lambda\le R$. | [`higher_entry_all`](MatrixCompletion/HigherEntry.lean), [`higher_entry_upper`](MatrixCompletion/HigherUpper.lean) |
| Independent inclusion at $\lambda\ge R$ with pointwise decoding. The uniform comparison is $\log(1+R/K_{\rm Bern})\asymp\lambda/R$. | [`bern_rare`](MatrixCompletion/HigherClassification.lean) |
| Arbitrary randomized mask charged in expectation, $r\ge 2$. The rate $q\min(N,R\log(r/\delta))$ has factors $2^{-50}$ and $2^{55}$. | [`joint_all_delta`](MatrixCompletion/DeltaClassification.lean) |
| The same model at rank one costs exactly $qh$, including a singleton. | [`joint_one_exact`](MatrixCompletion/DeltaClassification.lean) |
| At rank two and $q=1/n$, any $n\ge4$ and $2\le m\le n$ give a constant expected budget and a fixed budget of order $n$. | [`reciprocal_separation`](MatrixCompletion/DeltaSeparation.lean) |
| Rank one, deterministic, fixed and successive. The smallest integer $k\ge1$ satisfying $2^{k-h}\ge q$ suffices and is necessary. | [`one_fixed_iff`](MatrixCompletion/DeltaOneClass.lean) |
| Rank one, independent inclusion. The rate $\log(1+2^h q)$ has factors $1/2$ and $2$. | [`one_bern_all`](MatrixCompletion/DeltaOneBernClass.lean) |
| Rank one, i.i.d. draws. For $h>1$ the rate $\max(1,h\log(h\log(2)/\lambda))$ has factors $1/16$ and $2$. A single entry requires exactly one draw. | [`one_iid_all` and `one_iid_singleton`](MatrixCompletion/DeltaIidClass.lean) |
| Any fixed count satisfies $q\le 2^{k-n}$. If $r\ge2$ and the budget $b\le N/32$, also $q\le\exp(-(r/16)\exp(-64b/R))$. | [`fixed_rows_all`](MatrixCompletion/DeltaFixedRows.lean), [`fixed_exp_all`](MatrixCompletion/DeltaFixedExp.lean) |

The [sign argument](MatrixCompletion/DeltaRisk.lean) counts every missing sign and excludes recovery from an empty observation by choosing a common scale. The [permutation bound](MatrixCompletion/DeltaPerm.lean) and [cost comparison](MatrixCompletion/DeltaBound.lean) give the lower bound. The [thinned design](MatrixCompletion/DeltaThin.lean) and [rate comparison](MatrixCompletion/DeltaRate.lean) give the matching upper bound.

The [entropy bound](MatrixCompletion/HigherEntropyStep.lean) and [two-batch rule](MatrixCompletion/HigherEntropyIID.lean) apply to a finite list of candidates with the same scores. In Lean the [second decision](MatrixCompletion/HigherEntropy.lean) uses the finite Hall argument with a uniform prior on each sublist. The manuscript also gives a finite minimax argument. The checked estimates use explicit constants that can differ from those in the exposition.

## Exact leverage scores at high confidence

Let $L$ and $s$ be the longer and shorter dimensions of a real matrix of rank $1\le r\le s$, $N=Ls$, $D=L+s$, $R=rL$, and $0<\delta\le 1/10$. The sampler and decoder receive the labeled row and column leverage scores. All observations are chosen before any values are seen. The error guarantee holds for every fixed target. Write $A=R\log(D/\delta)$ and $J=R\log(r/\delta)$.

| Experiment | Budget | Rank one | Rank at least two |
| --- | --- | --- | --- |
| Independent draws from one law | Count including repeats | $L\log(D/\delta)$ | $A$ |
| Independent Bernoulli inclusions | Expected size | $L$ | $\min(N,A)$ |
| Successive draws from fixed weights | Fixed size | $L$ | $\min(N,A)$ |
| Arbitrary randomized mask | Expected size | $L$ | $\min(N,J)$ |
| Arbitrary randomized mask | Fixed size | $L$ | $\min(N,J)$ |
| Deterministic mask | Maximum size | $L$ | $N$ |

These are minimax orders. In `MatrixCompletion.Nonadaptive.classification` each mask rate is multiplied by $2^{-20}$ for the lower bound and $2^{50}$ for the upper bound. For i.i.d. draws with $N>1$ the factors are $2^{-11}$ and $2^{44}+2$. One draw is necessary and sufficient for a singleton. The constants include rounding and are loose.

The plan may break ties using labels. The successive rule draws proportionally to remaining weights with no repeats. The Bernoulli and successive rules permit zero weights and deterministic masks where appropriate. A fixed count must work across all profiles. An expected budget holds separately at each profile. Randomized decoders may see the full finite sampling record. The hard examples share flat scores and have unit nonzero singular values.

## Original leverage-score guarantees

Corollary 9 records the sharper constants for the earlier i.i.d. result. Write $B_0=rL\log D$. The following statements hold for every positive rank and every shape.

* [`leverage_upper`](MatrixCompletion/LevMinimax.lean) bounds failure by $\min(D^{-3},1/10)$ at $k\ge 2^{43} B_0$ under the product rule and ordinary nuclear-norm minimization. [`product_recovery` and `product_recovery_90`](MatrixCompletion/LevRecovery.lean) establish uniqueness.
* [`leverage_lower`](MatrixCompletion/LevLower.lean) gives error at least $1/6$ at $k\le 2^{-10} B_0$ on some fixed flat-score target for any common draw law chosen from the scores and any randomized decoder.
* [`leverage_minimax`](MatrixCompletion/LevMinimax.lean) places the minimax draw count at error $1/10$ in $[2^{-10}B_0,(2^{43}+2)B_0]$, including integer rounding.

The [uniform recovery theorem](MatrixCompletion/SamplingRecovery.lean) from *Optimal Matrix Completion* supplies the input to the [splitting](MatrixCompletion/LevSplit.lean) and [isometry](MatrixCompletion/LevIsometry.lean) arguments.

## Imperfect information

Theorem 11 compares two experiments. In one, both rules know that the matrix is $\alpha$-incoherent. In the other, both receive arbitrary coordinatewise upper bounds on the two score vectors, each of total mass at most $\alpha r$. For $\alpha\ge 1$ and $r\ge 2$, replace $R$ by $L\min(\alpha r,s)$ in the high-confidence table for both experiments, with the same constants. The i.i.d. statement also holds at rank one for $N>1$. Theorem 30 in the manuscript also handles arbitrary error for deterministic patterns at every rank and for expected arbitrary masks at ranks at least two. Theorems 31 and 32 give the verified rank-one expected and fixed budgets in both experiments.

For Theorem 30, [`higher_imp_joint`](MatrixCompletion/HigherImp.lean) proves the rate $q\min(N,n\min(\alpha r,m)\log(r/\delta))$ in both models at ranks at least two. With strict slack $\alpha>1$, [`higher_imp_det`](MatrixCompletion/HigherImpDet.lean) and [`higher_imp_det_one`](MatrixCompletion/HigherImpDetOne.lean) prove the deterministic lower bound $n(m-\lceil m/(\alpha r)\rceil+1)$ and matching upper bounds, including at zero error. The higher-rank fixed-size and entry bounds below cover every $0<q<1$ under strict slack.

See [the comparison for masks](MatrixCompletion/NAEnvelope.lean), [the two i.i.d. budgets](MatrixCompletion/NAEnvelopeIID.lean) and [the sharper arbitrary-mask bounds](MatrixCompletion/NAHidden.lean). The key reduction evaluates a plan at constant upper bounds. It then has to work for every matrix in the corresponding incoherence class.

## Higher rank with imperfect information

Take $n\ge m\ge r\ge2$, $\alpha>1$, $0<q=1-\delta<1$, $\lambda=-\log q$, $R=nr$, $N=nm$, $A=m\min(\alpha r,n)$, $B=n\min(\alpha r,m)$ and $t=q^{1/r}$. The results apply under an incoherence bound and under coordinatewise overestimates of total mass at most $\alpha r$ on each side.

* [FrFixed](MatrixCompletion/FrFixed.lean) proves Theorem 34. The common fixed mask size has order $\min(N,B(1+\log(r/\lambda)))$ through $\lambda=r$, and $\max(R,tB,\sqrt{tAB})$ thereafter. [FrBlock](MatrixCompletion/FrBlock.lean) gives both incidence lower bounds. [FrFixedUp](MatrixCompletion/FrFixedUp.lean) constructs unequal padded crosses.
* [FrEntry](MatrixCompletion/FrEntry.lean) proves Theorem 35 with the rates in [FrRates](MatrixCompletion/FrRates.lean). Through $\lambda=R$, i.i.d. draws cost order $B(1+\log(R/\lambda))$. Successive draws and Bernoulli sampling have the same rate capped by $N$. For $\lambda\ge R$, put $V=Bq^{1/R}$. Both draw models have order $\max(R,V)$. [FrEntryUpLog](MatrixCompletion/FrEntryUpLog.lean) proves the inclusion estimates, sharp for $V\ge R$ and logarithmically sharp throughout this range. A multiplicative gap can remain below $R$. [FrBand](MatrixCompletion/FrBand.lean) gives both Borel budgets to within absolute factors for bounded $B/R$, with explicit dependence on the bound.
* [FrSparseGeom](MatrixCompletion/FrSparseGeom.lean) proves the common measurable list certificate with sparse column bases and quadratic systems. [FrTreeOrdered](MatrixCompletion/FrTreeOrdered.lean), [FrEntropy](MatrixCompletion/FrEntropy.lean) and [FrTreeRare](MatrixCompletion/FrTreeRare.lean) give both success estimates. The upper theorem `fr_entry_plans` has no extra list hypothesis. [FrEntryLow](MatrixCompletion/FrEntryLow.lean) and [FrDrawLow](MatrixCompletion/FrDrawLow.lean) give the pointwise converses.
* [FrCoverFirst](MatrixCompletion/FrCoverFirst.lean) and [FrCoverBorel](MatrixCompletion/FrCoverBorel.lean) give the first positive Borel count $d_0=r(n+m-r)$ for all three fixed-count laws, the Bernoulli lower bound $d_0!q\le b^{d_0}$ and endpoint results. [FrCoverEndpoint](MatrixCompletion/FrCoverEndpoint.lean) gives the pointwise certainty obstruction.

In [FrEntryUpBase](MatrixCompletion/FrEntryUpBase.lean), `FrIID` and `FrBor` take the success probability as argument, while `BlindFeasible` and `EnvelopeFeasible` use the failure probability. The statements at $\alpha=1$ require care. Overestimates then determine the scores exactly and the incoherence condition alone forces the flat profile.

## Check the project

Use elan and the pinned toolchain in this directory. A fresh checkout needs the Mathlib dependencies and compiled cache. With access to GitHub and the cache, run

```sh
lake exe cache get
bash audit/check.sh
lake env lean audit/Statements.lean
```

The Lake package is `optimal-sampling-for-matrix-completion`. Import `MatrixCompletion` to load the original development and the additional full-range results. The project pins Lean 4.24.0 and Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. For this draft the audit ran in a separate directory extracted from a source archive. It reused the local dependency cache and build products of unchanged modules. The packaged proof sources and audit scripts match the checked copy. The kernel replay checked 5,507 declarations in 481 modules and skipped eight runtime helpers.

- [Statements](audit/Statements.lean) prints the definitions, assumptions, rates and theorem signatures. The check script verifies it silently. Run the final command above to read its output.
- [ProofAudit](audit/ProofAudit.lean) checks every project declaration imported by the root module. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
- [Replay](audit/Replay.lean) starts from Mathlib, replays safe declarations in dependency order with the Lean kernel and checks the designated theorems are present. Unsafe or partial runtime helpers are excluded from replay.

## Guide to the proofs

See the [abstract and introduction guide](audit/Claims.md) for theorem numbers, hypotheses, citations and the distinction between the checked proofs and their applications. The main namespace is `MatrixCompletion.Nonadaptive`. Matrices are oriented with $n=L$ and $m=s$. Transpose a wide input and interchange its two score vectors. The formal development represents rank by a compact SVD. The choice of SVD does not affect the scores, as proved in [LevModel](MatrixCompletion/LevModel.lean).

| Argument | Sources |
| --- | --- |
| Finite record laws, randomized decisions and lower-bound quantifiers | [NAModel](MatrixCompletion/NAModel.lean), [NAProfile](MatrixCompletion/NAProfile.lean), [NAClass](MatrixCompletion/NAClass.lean) |
| Product weights, isometric splitting and confidence amplification | [LevRecovery](MatrixCompletion/LevRecovery.lean), [NAAmplify](MatrixCompletion/NAAmplify.lean), [NAConfidence](MatrixCompletion/NAConfidence.lean) |
| Bernoulli characterization, Poissonization and successive sampling | [NACharacterization](MatrixCompletion/NACharacterization.lean), [NABernoulliTime](MatrixCompletion/NABernoulliTime.lean), [NASuccBase](MatrixCompletion/NASuccBase.lean), [NASuccessive](MatrixCompletion/NASuccessive.lean) |
| Row and column sampling, spanning, uniqueness and fixed-size padding | [NAFrame](MatrixCompletion/NAFrame.lean), [NACUR](MatrixCompletion/NACUR.lean), [NACross](MatrixCompletion/NACross.lean), [NAConstruct](MatrixCompletion/NAConstruct.lean) |
| Localized signs, permutation exposure and the two logarithms | [NAGeometry](MatrixCompletion/NAGeometry.lean), [NAPermutation](MatrixCompletion/NAPermutation.lean), [NAJoint](MatrixCompletion/NAJoint.lean), [NAIndependent](MatrixCompletion/NAIndependent.lean) |
| Final expected-cost reductions and high-confidence exact-score bounds | [NAConverseBase](MatrixCompletion/NAConverseBase.lean), [NAConverse](MatrixCompletion/NAConverse.lean), [NAClassification](MatrixCompletion/NAClassification.lean) |
| Extensions to weaker information | [NAApproxMask](MatrixCompletion/NAApproxMask.lean), [NAIncoherentIndependent](MatrixCompletion/NAIncoherentIndependent.lean), [NAEnvelope](MatrixCompletion/NAEnvelope.lean), [NAEnvelopeIID](MatrixCompletion/NAEnvelopeIID.lean) |

At high confidence the product-based entry bounds use ordinary nuclear-norm minimization. Joint sampling uses a rank-constrained decoder with a uniqueness proof. The formal decision rules use classical choice. These are mathematical recovery guarantees. The package includes no numerical solver, no adaptive-sampling result, and no single-logarithm theorem for the classical additive Bernoulli rule.

## Build the manuscript

From the `paper/` directory in the full archive or the root of the arXiv archive, run

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

The full archive includes `paper/main.tex`, a standalone article with TikZ figures and an embedded bibliography. It uses Latin Modern, AMS packages, microtype, booktabs, natbib, needspace, xurl and hyperref. Section 18 records the verification scope and AI assistance. The arXiv source archive contains `main.tex` and the ancillary file `anc/lean.zip`. Unpack the latter and run the audit and experiments from the directory containing `lean-toolchain`.
