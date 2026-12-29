import MatrixCompletion
import Lean.Util.CollectAxioms

/-! # Optimal Sampling for Matrix Completion

The audit includes the uniform-sampling input, the full earlier leverage-score
results, the nonadaptive classification, the full-range results and
the rank-one fixed and expected costs with imperfect information. It also
checks the finite tests, rare-success bounds and sparse charts.
The arithmetic premise of the three rank-two asymptotic conclusions
is a theorem hypothesis. It is not introduced as an axiom. -/

/-- info: 'MatrixCompletion.Leverage.scores_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.scores_unique

/-- info: 'MatrixCompletion.Leverage.scores_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.scores_flat

/-- info: 'MatrixCompletion.Leverage.productPlan_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.productPlan_prob

/-- info: 'MatrixCompletion.Leverage.error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.error_le

/-- info: 'MatrixCompletion.Leverage.total_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.total_bounds

/-- info: 'MatrixCompletion.Leverage.idx_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.idx_card

/-- info: 'MatrixCompletion.Leverage.split_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.split_gram

/-- info: 'MatrixCompletion.Leverage.split_leverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.split_leverage

/-- info: 'MatrixCompletion.Leverage.nuclearNorm_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.nuclearNorm_isometry

/-- info: 'MatrixCompletion.Leverage.recovery_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.recovery_pullback

/-- info: 'MatrixCompletion.Leverage.iid_pushforward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.iid_pushforward

/-- info: 'MatrixCompletion.Leverage.product_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.product_recovery

/-- info: 'MatrixCompletion.Leverage.product_recovery_90' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.product_recovery_90

/-- info: 'MatrixCompletion.Leverage.iid_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.iid_total

/-- info: 'MatrixCompletion.Leverage.iid_miss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.iid_miss

/-- info: 'MatrixCompletion.Leverage.iid_joint_miss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.iid_joint_miss

/-- info: 'MatrixCompletion.Leverage.iid_miss_neg_corr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.iid_miss_neg_corr

/-- info: 'MatrixCompletion.Leverage.permute_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.permute_family

/-- info: 'MatrixCompletion.Leverage.expected_misses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.expected_misses

/-- info: 'MatrixCompletion.Leverage.hit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.hit_bound

/-- info: 'MatrixCompletion.Leverage.leverage_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.leverage_lower

/-- info: 'MatrixCompletion.Leverage.leverage_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.leverage_upper

/-- info: 'MatrixCompletion.Leverage.leverage_minimax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Leverage.leverage_minimax

/-- info: 'MatrixCompletion.Sampling.recovery_with_replacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Sampling.recovery_with_replacement

/-- info: 'MatrixCompletion.Minimax.rectangular_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Minimax.rectangular_family

/-- info: 'MatrixCompletion.Minimax.rect_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Minimax.rect_records

/-- info: 'MatrixCompletion.Minimax.decision_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Minimax.decision_records

#print axioms MatrixCompletion.Sampling.recovery_bernoulli
#print axioms MatrixCompletion.Sampling.recovery_at_intensity
#print axioms MatrixCompletion.Nonadaptive.poisson_cost
#print axioms MatrixCompletion.Nonadaptive.cross_success
#print axioms MatrixCompletion.Nonadaptive.fixed_to_joint
#print axioms MatrixCompletion.Nonadaptive.independent_iff
#print axioms MatrixCompletion.Nonadaptive.row_family
#print axioms MatrixCompletion.Nonadaptive.row_cost
#print axioms MatrixCompletion.Nonadaptive.iid_confidence
#print axioms MatrixCompletion.Nonadaptive.iid_one_miss
#print axioms MatrixCompletion.Nonadaptive.iid_lower
#print axioms MatrixCompletion.Nonadaptive.iid_upper
#print axioms MatrixCompletion.Nonadaptive.iid_minimax
#print axioms MatrixCompletion.Nonadaptive.iid_singleton
#print axioms MatrixCompletion.Nonadaptive.poissonized_iid
#print axioms MatrixCompletion.Nonadaptive.bern_upper
#print axioms MatrixCompletion.Nonadaptive.iid_le_successive
#print axioms MatrixCompletion.Nonadaptive.successive_comparison
#print axioms MatrixCompletion.Nonadaptive.successive_feasible
#print axioms MatrixCompletion.Nonadaptive.frame_failure
#print axioms MatrixCompletion.Nonadaptive.cross_recovery
#print axioms MatrixCompletion.Nonadaptive.rankDecoder_risk
#print axioms MatrixCompletion.Nonadaptive.joint_upper
#print axioms MatrixCompletion.Nonadaptive.joint_feasible
#print axioms MatrixCompletion.Nonadaptive.one_feasible
#print axioms MatrixCompletion.Nonadaptive.geometry
#print axioms MatrixCompletion.Nonadaptive.joint_hit_bound
#print axioms MatrixCompletion.Nonadaptive.deterministic_miss
#print axioms MatrixCompletion.Nonadaptive.independent_hit
#print axioms MatrixCompletion.Nonadaptive.joint_necessary
#print axioms MatrixCompletion.Nonadaptive.averaged_obstruction
#print axioms MatrixCompletion.Nonadaptive.mask_lower
#print axioms MatrixCompletion.Nonadaptive.mask_upper
#print axioms MatrixCompletion.Nonadaptive.mask_minimax
#print axioms MatrixCompletion.Nonadaptive.classification
#print axioms MatrixCompletion.Nonadaptive.uniform_joint_upper
#print axioms MatrixCompletion.Nonadaptive.hidden_budget_bounds
#print axioms MatrixCompletion.Nonadaptive.approximate_product_recovery
#print axioms MatrixCompletion.Nonadaptive.approximate_iid_confidence
#print axioms MatrixCompletion.Nonadaptive.approximate_bern_upper
#print axioms MatrixCompletion.Nonadaptive.approximate_successive_upper
#print axioms MatrixCompletion.Nonadaptive.approximate_joint_upper
#print axioms MatrixCompletion.Nonadaptive.incoherent_joint_hit_bound
#print axioms MatrixCompletion.Nonadaptive.incoherent_independent_hit
#print axioms MatrixCompletion.Nonadaptive.hidden_independent_lower
#print axioms MatrixCompletion.Nonadaptive.hidden_successive_lower
#print axioms MatrixCompletion.Nonadaptive.envelope_joint_bounds
#print axioms MatrixCompletion.Nonadaptive.blind_lower
#print axioms MatrixCompletion.Nonadaptive.envelope_upper
#print axioms MatrixCompletion.Nonadaptive.envelope_classification
#print axioms MatrixCompletion.Nonadaptive.uniform_iid_confidence
#print axioms MatrixCompletion.Nonadaptive.hidden_iid_lower
#print axioms MatrixCompletion.Nonadaptive.hidden_iid_budget_bounds
#print axioms MatrixCompletion.Nonadaptive.envelope_iid_budget_bounds

#print axioms MatrixCompletion.Nonadaptive.joint_all_delta
#print axioms MatrixCompletion.Nonadaptive.joint_one_exact
#print axioms MatrixCompletion.Nonadaptive.one_fixed_iff
#print axioms MatrixCompletion.Nonadaptive.one_bern_all
#print axioms MatrixCompletion.Nonadaptive.one_iid_all
#print axioms MatrixCompletion.Nonadaptive.one_iid_singleton
#print axioms MatrixCompletion.Nonadaptive.iid_survival
#print axioms MatrixCompletion.Nonadaptive.independent_survival
#print axioms MatrixCompletion.Nonadaptive.Solves.flat_payoff

#print axioms MatrixCompletion.Nonadaptive.fixed_rows_all
#print axioms MatrixCompletion.Nonadaptive.fixed_exp_all
#print axioms MatrixCompletion.Nonadaptive.reciprocal_separation

#print axioms MatrixCompletion.Nonadaptive.imp_low
#print axioms MatrixCompletion.Nonadaptive.imp_high
#print axioms MatrixCompletion.Nonadaptive.imp_zero
#print axioms MatrixCompletion.Nonadaptive.imp_endpoint
#print axioms MatrixCompletion.Nonadaptive.imp_saturated
#print axioms MatrixCompletion.Nonadaptive.imp_risk
#print axioms MatrixCompletion.Nonadaptive.imp_miss_sharp
#print axioms MatrixCompletion.Nonadaptive.imp_low_product
#print axioms MatrixCompletion.Nonadaptive.imp_hyper
#print axioms MatrixCompletion.Nonadaptive.imp_hyper_total
#print axioms MatrixCompletion.Nonadaptive.imp_factor
#print axioms MatrixCompletion.Nonadaptive.imp_short_row
#print axioms MatrixCompletion.Nonadaptive.imp_low_upper
#print axioms MatrixCompletion.Nonadaptive.imp_random
#print axioms MatrixCompletion.Nonadaptive.imp_det
#print axioms MatrixCompletion.Nonadaptive.imp_high_lower
#print axioms MatrixCompletion.Nonadaptive.imp_high_upper
#print axioms MatrixCompletion.Nonadaptive.imp_zero_lower

#print axioms MatrixCompletion.Nonadaptive.fix_low
#print axioms MatrixCompletion.Nonadaptive.fix_small
#print axioms MatrixCompletion.Nonadaptive.fix_high
#print axioms MatrixCompletion.Nonadaptive.fix_zero
#print axioms MatrixCompletion.Nonadaptive.fix_error_one
#print axioms MatrixCompletion.Nonadaptive.fix_endpoint
#print axioms MatrixCompletion.Nonadaptive.fix_endpoint_iff
#print axioms MatrixCompletion.Nonadaptive.fix_low_upper
#print axioms MatrixCompletion.Nonadaptive.fix_high_upper
#print axioms MatrixCompletion.Nonadaptive.fix_zero_upper
#print axioms MatrixCompletion.Nonadaptive.fix_cross
#print axioms MatrixCompletion.Nonadaptive.fix_one_cross
#print axioms MatrixCompletion.Nonadaptive.fix_low_lower
#print axioms MatrixCompletion.Nonadaptive.fix_sqrt_lower
#print axioms MatrixCompletion.Nonadaptive.fix_floor
#print axioms MatrixCompletion.Nonadaptive.fix_family
#print axioms MatrixCompletion.Nonadaptive.fixMatrix_eq_iff
#print axioms MatrixCompletion.Nonadaptive.HiddenSolves.image_bound
#print axioms MatrixCompletion.Nonadaptive.HiddenSolves.covers_active
#print axioms MatrixCompletion.Nonadaptive.activePairs_lower
#print axioms MatrixCompletion.Nonadaptive.activePairs_sum_exact_le
#print axioms MatrixCompletion.Nonadaptive.activePairs_sum_le
#print axioms MatrixCompletion.Nonadaptive.fix_average
#print axioms MatrixCompletion.Nonadaptive.fix_support_size
#print axioms MatrixCompletion.Nonadaptive.fix_cancel
#print axioms MatrixCompletion.Nonadaptive.BlindFeasible.to_joint
#print axioms MatrixCompletion.Nonadaptive.fix_full_det
#print axioms MatrixCompletion.Nonadaptive.fix_separation

#print axioms MatrixCompletion.Nonadaptive.masks_iff_cuts
#print axioms MatrixCompletion.Nonadaptive.iid_plan_iff_cuts
#print axioms MatrixCompletion.Nonadaptive.iid_iff_cuts
#print axioms MatrixCompletion.Nonadaptive.bern_iff_cuts
#print axioms MatrixCompletion.Nonadaptive.bern_threshold
#print axioms MatrixCompletion.Nonadaptive.bern_minimum
#print axioms MatrixCompletion.Nonadaptive.solves_iff_cuts
#print axioms MatrixCompletion.Nonadaptive.cut_mask_solves
#print axioms MatrixCompletion.Nonadaptive.Solves.cut
#print axioms MatrixCompletion.Nonadaptive.cut_hall
#print axioms MatrixCompletion.Nonadaptive.cut_finite
#print axioms MatrixCompletion.Nonadaptive.cut_mask_decoder
#print axioms MatrixCompletion.Nonadaptive.bern_power
#print axioms MatrixCompletion.Nonadaptive.fixed_positive_iff
#print axioms MatrixCompletion.Nonadaptive.projection_of_fixed
#print axioms MatrixCompletion.Nonadaptive.fixed_of_projection
#print axioms MatrixCompletion.Nonadaptive.projection_degree
#print axioms MatrixCompletion.Nonadaptive.bern_power_lower
#print axioms MatrixCompletion.Nonadaptive.bern_power_upper
#print axioms MatrixCompletion.Nonadaptive.bern_power_test
#print axioms MatrixCompletion.Nonadaptive.bern_factorial
#print axioms MatrixCompletion.Nonadaptive.bern_contains

#print axioms MatrixCompletion.Nonadaptive.higher_classification
#print axioms MatrixCompletion.Nonadaptive.bor_rare
#print axioms MatrixCompletion.Nonadaptive.bern_rare
#print axioms MatrixCompletion.Nonadaptive.bor_lower
#print axioms MatrixCompletion.Nonadaptive.bor_fixed_dim
#print axioms MatrixCompletion.Nonadaptive.bor_fixed_lower
#print axioms MatrixCompletion.Nonadaptive.bor_factorial_lower
#print axioms MatrixCompletion.Nonadaptive.bor_first
#print axioms MatrixCompletion.Nonadaptive.bor_power
#print axioms MatrixCompletion.Nonadaptive.bor_atlas
#print axioms MatrixCompletion.Nonadaptive.bor_tangent_lists
#print axioms MatrixCompletion.Nonadaptive.bor_lists
#print axioms MatrixCompletion.Nonadaptive.pointwise_degree
#print axioms MatrixCompletion.Nonadaptive.pointwise_two
#print axioms MatrixCompletion.Nonadaptive.scoreDimension_half
#print axioms MatrixCompletion.Nonadaptive.scoreDimension_le
#print axioms MatrixCompletion.Nonadaptive.bor_gauge
#print axioms MatrixCompletion.Nonadaptive.bor_constant
#print axioms MatrixCompletion.Nonadaptive.bor_patch
#print axioms MatrixCompletion.Nonadaptive.patch_fixed_lower
#print axioms MatrixCompletion.Nonadaptive.bor_poly_card
#print axioms MatrixCompletion.Nonadaptive.bor_poly_regular
#print axioms MatrixCompletion.Nonadaptive.bor_enumerate
#print axioms MatrixCompletion.Nonadaptive.tangent_sample
#print axioms MatrixCompletion.Nonadaptive.bor_list_upper
#print axioms MatrixCompletion.Nonadaptive.bor_boundary
#print axioms MatrixCompletion.Nonadaptive.borel_iid_large
#print axioms MatrixCompletion.Nonadaptive.second_batch_exp
#print axioms MatrixCompletion.Nonadaptive.borel_second_batch
#print axioms MatrixCompletion.Nonadaptive.bor_iid_transfer
#print axioms MatrixCompletion.Nonadaptive.higher_iid_successive
#print axioms MatrixCompletion.Nonadaptive.higher_fixed_all
#print axioms MatrixCompletion.Nonadaptive.higher_fixed_lower
#print axioms MatrixCompletion.Nonadaptive.higher_fixed_upper
#print axioms MatrixCompletion.Nonadaptive.higher_det_all
#print axioms MatrixCompletion.Nonadaptive.det_two_all
#print axioms MatrixCompletion.Nonadaptive.det_two_lower
#print axioms MatrixCompletion.Nonadaptive.det_two_upper
#print axioms MatrixCompletion.Nonadaptive.higher_entry_all
#print axioms MatrixCompletion.Nonadaptive.higher_entry_upper
#print axioms MatrixCompletion.Nonadaptive.higher_successive_transfer
#print axioms MatrixCompletion.Nonadaptive.higher_imp_joint
#print axioms MatrixCompletion.Nonadaptive.higher_imp_det
#print axioms MatrixCompletion.Nonadaptive.higher_imp_det_one
#print axioms MatrixCompletion.Nonadaptive.projection_floor_eight
#print axioms MatrixCompletion.Nonadaptive.fixed_floor_eight
#print axioms MatrixCompletion.Nonadaptive.projection_floor_square
#print axioms MatrixCompletion.Nonadaptive.projection_floor_two
#print axioms MatrixCompletion.Nonadaptive.projection_floor_three
#print axioms MatrixCompletion.Nonadaptive.higher_log_lower
#print axioms MatrixCompletion.Nonadaptive.bern_leading
#print axioms MatrixCompletion.Nonadaptive.bern_leading_equiv
#print axioms MatrixCompletion.Nonadaptive.bern_maximum
#print axioms MatrixCompletion.Nonadaptive.bernValue_iff
#print axioms MatrixCompletion.Nonadaptive.bernValue_inf
#print axioms MatrixCompletion.Nonadaptive.leadAt_inf
#print axioms MatrixCompletion.Nonadaptive.leadEta_inf
#print axioms MatrixCompletion.Nonadaptive.bernLevels_maximum
#print axioms MatrixCompletion.Nonadaptive.leadLevels_maximum
#print axioms MatrixCompletion.Nonadaptive.bernSize_minimum
#print axioms MatrixCompletion.Nonadaptive.bernSize_sup
#print axioms MatrixCompletion.Nonadaptive.square_first_positive
#print axioms MatrixCompletion.Nonadaptive.lead_square
#print axioms MatrixCompletion.Nonadaptive.rank_one_lead
#print axioms MatrixCompletion.Nonadaptive.rank_one_first
#print axioms MatrixCompletion.Nonadaptive.codim_first
#print axioms MatrixCompletion.Nonadaptive.codim_projection
#print axioms MatrixCompletion.Nonadaptive.bern_square_full
#print axioms MatrixCompletion.Nonadaptive.full_rank_forces_full
#print axioms MatrixCompletion.Nonadaptive.BorDimension.directions_exist
#print axioms MatrixCompletion.Nonadaptive.BorCoord.chart_ker
#print axioms MatrixCompletion.Nonadaptive.BorRule.measurable_success
#print axioms MatrixCompletion.Nonadaptive.atomless_fiber_zero
#print axioms MatrixCompletion.Nonadaptive.Entropy.finite_prior
#print axioms MatrixCompletion.Nonadaptive.iid_via_list_tests
#print axioms MatrixCompletion.Nonadaptive.higher_imp_det_lower
#print axioms MatrixCompletion.Nonadaptive.bern_success_limit
#print axioms MatrixCompletion.Nonadaptive.lead_at_limit
#print axioms MatrixCompletion.Nonadaptive.lead_bounds
#print axioms MatrixCompletion.Nonadaptive.higher_entry_plans
#print axioms MatrixCompletion.Nonadaptive.bor_list_degree

#print axioms MatrixCompletion.Nonadaptive.fr_fixed_all
#print axioms MatrixCompletion.Nonadaptive.fr_fixed_lower
#print axioms MatrixCompletion.Nonadaptive.fr_fixed_upper
#print axioms MatrixCompletion.Nonadaptive.fr_cover_floor
#print axioms MatrixCompletion.Nonadaptive.fr_cover_fixed
#print axioms MatrixCompletion.Nonadaptive.fr_cover_half
#print axioms MatrixCompletion.Nonadaptive.fr_cover_full
#print axioms MatrixCompletion.Nonadaptive.fr_cover_zero
#print axioms MatrixCompletion.Nonadaptive.fr_mask_zero
#print axioms MatrixCompletion.Nonadaptive.fr_iid_zero
#print axioms MatrixCompletion.Nonadaptive.fr_block_lower
#print axioms MatrixCompletion.Nonadaptive.fr_fixed_log
#print axioms MatrixCompletion.Nonadaptive.fr_entry_plans
#print axioms MatrixCompletion.Nonadaptive.fr_entry_all
#print axioms MatrixCompletion.Nonadaptive.fr_sparse_geom
#print axioms MatrixCompletion.Nonadaptive.FrTreeGeom.ordered
#print axioms MatrixCompletion.Nonadaptive.FrUpper.rare_of_lists
#print axioms MatrixCompletion.Nonadaptive.FrUpper.OrderedLists.middle
#print axioms MatrixCompletion.Nonadaptive.FrSparse.sparse
#print axioms MatrixCompletion.Nonadaptive.FrSparse.bounds
#print axioms MatrixCompletion.Nonadaptive.FrSparse.enumerate
#print axioms MatrixCompletion.Nonadaptive.fr_bern_low
#print axioms MatrixCompletion.Nonadaptive.fr_succ_low
#print axioms MatrixCompletion.Nonadaptive.fr_iid_lower
#print axioms MatrixCompletion.Nonadaptive.fr_iid_budget_lower
#print axioms MatrixCompletion.Nonadaptive.fr_bor_bern_lower
#print axioms MatrixCompletion.Nonadaptive.fr_bor_bern_factorial
#print axioms MatrixCompletion.Nonadaptive.fr_bor_first
#print axioms MatrixCompletion.Nonadaptive.fr_bor_zero_cost
#print axioms MatrixCompletion.Nonadaptive.fr_bor_iid_no_certainty
#print axioms MatrixCompletion.Nonadaptive.fr_bor_certainty_lower
#print axioms MatrixCompletion.Nonadaptive.fr_bor_nuclear
#print axioms MatrixCompletion.Nonadaptive.projective_padding
#print axioms MatrixCompletion.Nonadaptive.projective_reduction
#print axioms MatrixCompletion.Nonadaptive.projective_zero
#print axioms MatrixCompletion.Nonadaptive.fixed_positive_projective
#print axioms MatrixCompletion.Nonadaptive.Four.sparse_obstruction
#print axioms MatrixCompletion.Nonadaptive.fr_weights
#print axioms MatrixCompletion.Nonadaptive.FrUnit.RealTower.tower
#print axioms MatrixCompletion.Nonadaptive.real_tower_rotations
#print axioms MatrixCompletion.Nonadaptive.fr_exponent_real
#print axioms MatrixCompletion.Nonadaptive.fr_exponent_ratio_real
#print axioms MatrixCompletion.Nonadaptive.fr_window_real
#print axioms MatrixCompletion.Nonadaptive.four_entry_restriction
#print axioms MatrixCompletion.Nonadaptive.four_sparse_degree
#print axioms MatrixCompletion.Nonadaptive.fr_bern_log
#print axioms MatrixCompletion.Nonadaptive.fr_bern_bounds
#print axioms MatrixCompletion.Nonadaptive.fr_bern_sharp
#print axioms MatrixCompletion.Nonadaptive.fr_bor_band
#print axioms MatrixCompletion.Nonadaptive.fr_flat
#print axioms MatrixCompletion.Nonadaptive.fr_integer_box
#print axioms MatrixCompletion.Nonadaptive.fr_integer_bound
#print axioms MatrixCompletion.Nonadaptive.fr_gauss_bound
#print axioms MatrixCompletion.Nonadaptive.Four.flat_iff_sparse

#print axioms MatrixCompletion.Nonadaptive.Four.fourth_candidates
#print axioms MatrixCompletion.Nonadaptive.Four.column_fiber
#print axioms MatrixCompletion.Nonadaptive.Four.scaled_column_fiber
#print axioms MatrixCompletion.Nonadaptive.Four.plane_given_column
#print axioms MatrixCompletion.Nonadaptive.Four.plane_fiber
#print axioms MatrixCompletion.Nonadaptive.Four.scaled_plane_fiber
#print axioms MatrixCompletion.Nonadaptive.four_global_test
#print axioms MatrixCompletion.Nonadaptive.four_global_degree
#print axioms MatrixCompletion.Nonadaptive.four_global_iff
#print axioms MatrixCompletion.Nonadaptive.Four.inflate_pairs
#print axioms MatrixCompletion.Nonadaptive.Four.sparse_symmetry
#print axioms MatrixCompletion.Nonadaptive.four_entry_symmetry
#print axioms MatrixCompletion.Nonadaptive.four_entry_off_diagonal
#print axioms MatrixCompletion.Nonadaptive.Four.outside_mass
#print axioms MatrixCompletion.Nonadaptive.Four.symmetry_mass
#print axioms MatrixCompletion.Nonadaptive.Four.star_mass
#print axioms MatrixCompletion.Nonadaptive.Four.zero_pair
#print axioms MatrixCompletion.Nonadaptive.Four.mix_far
#print axioms MatrixCompletion.Nonadaptive.Four.label_cross
#print axioms MatrixCompletion.Nonadaptive.Four.label_pool
#print axioms MatrixCompletion.Nonadaptive.Four.unbalanced_count
#print axioms MatrixCompletion.Nonadaptive.Four.balanced_count
#print axioms MatrixCompletion.Nonadaptive.Four.paired_change
#print axioms MatrixCompletion.Nonadaptive.Four.balanced_iff_projective
#print axioms MatrixCompletion.Nonadaptive.Four.thick_bound
#print axioms MatrixCompletion.Nonadaptive.Four.balanced_reduction
#print axioms MatrixCompletion.Nonadaptive.Four.balanced_iff_four
#print axioms MatrixCompletion.Nonadaptive.Four.cores_iff
#print axioms MatrixCompletion.Nonadaptive.Four.four_cores
#print axioms MatrixCompletion.Nonadaptive.Four.four_bern
#print axioms MatrixCompletion.Nonadaptive.Four.four_larger
#print axioms MatrixCompletion.Nonadaptive.four_signs
#print axioms MatrixCompletion.Nonadaptive.four_sign_bound
#print axioms MatrixCompletion.Nonadaptive.Four.canonical_signs
#print axioms MatrixCompletion.Nonadaptive.four_duplicate_bound
#print axioms MatrixCompletion.Nonadaptive.four_success_bound
#print axioms MatrixCompletion.Nonadaptive.four_tail_bound
#print axioms MatrixCompletion.Nonadaptive.four_balanced_product
#print axioms MatrixCompletion.Nonadaptive.Four.four_value_bound
#print axioms MatrixCompletion.Nonadaptive.Four.four_lead_bound

open Lean in
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `MatrixCompletion }] {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut state : CollectAxioms.State := {}
  for mod in env.header.modules, data in env.header.moduleData do
    if Name.isPrefixOf `MatrixCompletion mod.module then
      for decl in data.constants do
        let (_, next) := ((CollectAxioms.collect decl.name).run env).run state
        state := next
        let unexpected := state.axioms.filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throw (IO.userError s!"{decl.name} depends on unapproved axioms {unexpected}")
  IO.println "Axiom check passed for all imported MatrixCompletion declarations."
