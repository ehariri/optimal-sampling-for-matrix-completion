import MatrixCompletion.FourCoefficient
import MatrixCompletion.FourLarger
import MatrixCompletion.FourMass
import MatrixCompletion.FrBand
import MatrixCompletion.FrFixed
import MatrixCompletion.FrInteger
import MatrixCompletion.FrProjectConverse
import MatrixCompletion.FrRankTwo
import MatrixCompletion.HigherClassification
import MatrixCompletion.HigherEntropyCuts
import MatrixCompletion.CutClassification
import MatrixCompletion.CutIID
import MatrixCompletion.FixSeparation
import MatrixCompletion.FixFull
import MatrixCompletion.ImpClassification
import MatrixCompletion.DeltaSeparation
import MatrixCompletion.DeltaFixedExp
import MatrixCompletion.DeltaClassification
import MatrixCompletion.DeltaOneClass
import MatrixCompletion.DeltaOneBernClass
import MatrixCompletion.DeltaIidClass
import MatrixCompletion.LevMinimax
import MatrixCompletion.NAClassification
import MatrixCompletion.NACharacterization
import MatrixCompletion.NAEnvelope
import MatrixCompletion.NAEnvelopeIID

/-! # Optimal Sampling for Matrix Completion

This project proves sharp minimax bounds for nonadaptive sampling. The
sampling strategy is a design choice. It may use side information, but
all positions are chosen before any matrix values are observed.

* At rank two on n by two matrices, Four.balanced_iff_four reduces
  four-entry positive success to uniform balanced masks. Four.four_cores
  characterizes the remaining 4 by 2 and 4 by 3 alternatives. Theorems
  Four.symmetry_mass, four_tail_bound and Four.four_value_bound
  restrict successful laws. The exact four-versus-five case remains open.
* For imperfect scores with strict slack and rank at least two,
  `fr_fixed_all` gives the fixed-size classification, and `fr_entry_all`
  proves the iid, successive and independent inclusion estimates.
  `fr_sparse_geom` establishes the list certificate via sparse bases.
  `fr_bor_first` gives the exact first positive count for measurable
  decoding. `fr_bern_log` and `fr_bern_sharp` describe the rare regime.
* `projective_padding`, `projective_reduction` and
  `four_entry_restriction` concern arbitrary pointwise decoding.
  `Four.flat_iff_sparse` gives the 38-map test for the flat profile,
  and `fr_integer_box` bounds the size of the integer family.
  `fr_exponent_real`, `fr_exponent_ratio_real` and `fr_window_real`
  assume `FrUnit.RealTower`, the bounded root discriminant field
  existence theorem stated and sourced in the paper. This assumption
  is an explicit argument, confined to the rank-two estimates.
* At every rank and success probability, `masks_iff_cuts` and
  `iid_iff_cuts` eliminate the decoder from feasibility for all six
  models. `bern_threshold` gives the exact Bernoulli budget criterion,
  with one inclusion vector per finite test. `bern_power` proves
  the fixed-dimension power comparison and identifies its exponent
  as the least count allowing any positive fixed-size success.
  The theorem `bern_leading_equiv` gives the sharp leading constant.
* For Borel kernels in the data, `bor_first` identifies the first
  fixed count with positive uniform success, `bor_power` gives the
  fixed-dimensional power law, and `bor_rare` gives dimension-uniform
  bounds at ranks at least two when success is at most exp(-rn).
  The proof uses fixed-score slices and measurable finite lists.
* For exact scores, `higher_classification` compares all six laws for
  ranks at least two and every 0 < δ < 1. With imperfect information,
  `higher_imp_joint` treats expected size at these ranks and
  `higher_imp_det` and `higher_imp_det_one` treat deterministic masks.
* At rank one with imperfect information, `fix_low`, `fix_high` and
  `fix_zero` compare minimax budgets for arbitrary masks with a common
  fixed number of distinct entries. With strict slack, `fix_floor`
  proves the dimension lower bound at every positive success level.
  `fix_small`, `fix_endpoint` and `fix_error_one` give exact regimes.
  `fix_separation` and `fix_full_det` compare fixed, expected and
  deterministic sampling at reciprocal success.
* At rank one with imperfect scores, `imp_low`, `imp_high` and
  `imp_zero` compare the optimal expected size of arbitrary masks
  in both information models. The bounds are uniform in the dimensions,
  incoherence and required success. `imp_endpoint` and `imp_saturated`
  give exact costs at α = 1 and α ≥ m for 0 < δ < 1.
* For all 0 < δ < 1 and exact scores, `joint_all_delta` and
  `joint_one_exact` cover the expected budget of arbitrary masks.
  At rank one, `one_fixed_iff`, `one_bern_all`, `one_iid_all`
  and `one_iid_singleton` cover the other five models.
  At higher ranks, `fixed_rows_all` and `fixed_exp_all` bound the
  success of fixed counts. The theorem `reciprocal_separation` gives a
  constant versus linear gap at rank two and success 1/n.
* For 0 < δ ≤ 1/10, `MatrixCompletion.Nonadaptive.classification` compares iid draws,
  independent inclusions, successive weighted draws, arbitrary randomized
  patterns under expected and fixed budgets, and deterministic patterns.
  With exact scores, at fixed rank at least two and constant error on a
  square matrix, the respective entrywise, joint and deterministic costs
  are of order n log n, n and n².
* `MatrixCompletion.Nonadaptive.envelope_classification` treats masks at
  ranks at least two under score overestimates or an incoherence bound.
  The iid results `hidden_iid_budget_bounds` and `envelope_iid_budget_bounds`
  also cover rank one when there is more than one position.
* This work supersedes *Optimal Matrix Completion with Leverage Scores*.
  The original theorems `leverage_upper`, `leverage_lower` and
  `leverage_minimax` remain in `MatrixCompletion.Leverage`, with their
  sharper constants for error 1/10 and the polynomial failure bound.

*Optimal Matrix Completion* studies the uniform-sampling threshold.
Its uniform recovery bound, `MatrixCompletion.Sampling.recovery_with_replacement`,
is included here as an input to the designed-sampling upper bounds.
-/
