module

import BinaryPairBound

/-!
Guarded axiom checks for the scalar theorem, probability interfaces, finite KL
coefficients, tensorization, IID bounds, and directionality results.
Only the standard foundational axioms listed below are accepted.
Whitespace-insensitive message matching accommodates Lean's line wrapping;
axiom names and theorem names must match exactly.
-/

/-- info: 'BinaryPairBound.equation_4_1_log_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.equation_4_1_log_ratio

/-- info: 'BinaryPairBound.D_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.D_pos

/-- info: 'BinaryPairBound.D_dataProcessing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.D_dataProcessing

/-- info: 'BinaryPairBound.S_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.S_mem_Icc

/-- info: 'BinaryPairBound.S_le_iff_supporting_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.S_le_iff_supporting_tangent

/-- info: 'BinaryPairBound.J_eq_zero_iff_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.J_eq_zero_iff_independent

/-- info: 'BinaryPairBound.J_eq_log_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.J_eq_log_two_iff

/-- info: 'BinaryPairBound.S_eq_zero_iff_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.S_eq_zero_iff_independent

/-- info: 'BinaryPairBound.S_output_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.S_output_flip

/-- info: 'BinaryPairBound.S_simultaneous_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.S_simultaneous_flip

/-- info: 'BinaryPairBound.deriv2_entropyCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.deriv2_entropyCurve

/-- info: 'BinaryPairBound.rhoSquared_eq_eta_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.rhoSquared_eq_eta_iff

/-- info: 'BinaryPairBound.convexOn_posteriorEntropyCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.convexOn_posteriorEntropyCurve

/-- info: 'BinaryPairBound.phi_increment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.phi_increment_le

/-- info: 'BinaryPairBound.phi_increment_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.phi_increment_eq_iff

/-- info: 'BinaryPairBound.J_le_phi_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.J_le_phi_eta

/-- info: 'BinaryPairBound.merging_eq_iff_dsbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.merging_eq_iff_dsbs

/-- info: 'BinaryPairBound.S_le_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.S_le_eta

/-- info: 'BinaryPairBound.rhoSquared_le_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.rhoSquared_le_S

/-- info: 'BinaryPairBound.S_distinguishedInput_eq_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.S_distinguishedInput_eq_eta

/-- info: 'BinaryPairBound.merging_sharp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.merging_sharp_bound

/-- info: 'BinaryPairBound.merging_sharp_eq_iff_dsbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.merging_sharp_eq_iff_dsbs

/-- info: 'BinaryPairBound.S_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.S_symmetric

/-- info: 'BinaryPairBound.sharp_equality_of_independent_or_dsbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.sharp_equality_of_independent_or_dsbs

/-- info: 'BinaryPairBound.exists_sharp_cap_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.exists_sharp_cap_witness

/-- info: 'BinaryPairBound.exists_cap_maximizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.exists_cap_maximizer

/-- info: 'BinaryPairBound.exists_nontrivial_normalized_maximizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.exists_nontrivial_normalized_maximizer

/-- info: 'BinaryPairBound.hasDerivAt_contactGap_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.hasDerivAt_contactGap_r

/-- info: 'BinaryPairBound.hasDerivAt_contactGap_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.hasDerivAt_contactGap_q

/-- info: 'BinaryPairBound.contactGap_implicit_slope_s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.contactGap_implicit_slope_s

/-- info: 'BinaryPairBound.contactGap_implicit_slope_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.contactGap_implicit_slope_q

/-- info: 'BinaryPairBound.sharpBound_iff_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.sharpBound_iff_normalized

/-- info: 'BinaryPairBound.mainTheorem_of_maximizersMerge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.mainTheorem_of_maximizersMerge

/-- info: 'BinaryPairBound.tendsto_klRatio_nhdsNE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.tendsto_klRatio_nhdsNE

/-- info: 'BinaryPairBound.continuousOn_extendedRatio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.continuousOn_extendedRatio

/-- info: 'BinaryPairBound.exists_extendedRatio_eq_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.exists_extendedRatio_eq_S

/-- info: 'BinaryPairBound.S_eq_eta_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.S_eq_eta_iff

/-- info: 'BinaryPairBound.exists_testInput_eq_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.exists_testInput_eq_S

/-- info: 'BinaryPairBound.rhoSquared_two_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.rhoSquared_two_roots

/-- info: 'BinaryPairBound.rhoSquared_lt_S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.rhoSquared_lt_S

/-- info: 'BinaryPairBound.supporting_contact_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.supporting_contact_coefficients

/-- info: 'BinaryPairBound.supporting_contact_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.supporting_contact_mem_Ioo

/-- info: 'BinaryPairBound.exists_ordered_interior_contacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.exists_ordered_interior_contacts

/-- info: 'BinaryPairBound.klCap_of_outer_bitangent_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.klCap_of_outer_bitangent_local

/-- info: 'BinaryPairBound.outer_bitangent_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.outer_bitangent_unique

/-- info: 'BinaryPairBound.contactJacobianDet_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.contactJacobianDet_neg

/-- info: 'BinaryPairBound.informationCoords_deriv_k_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.informationCoords_deriv_k_pos

/-- info: 'BinaryPairBound.D_reverse_le_of_sum_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.D_reverse_le_of_sum_le_one

/-- info: 'BinaryPairBound.informationCoords_contact_curve_deriv_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.informationCoords_contact_curve_deriv_pos

/-- info: 'BinaryPairBound.hyperbolicA_strictAntiOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.hyperbolicA_strictAntiOn

/-- info: 'BinaryPairBound.contactHyperbolicExpression_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.contactHyperbolicExpression_pos

/-- info: 'BinaryPairBound.logOdds_gap_sq_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.logOdds_gap_sq_lt

/-- info: 'BinaryPairBound.contactQ_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.contactQ_strictMonoOn

/-- info: 'BinaryPairBound.rhoSquared_contactReflection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.rhoSquared_contactReflection

/-- info: 'BinaryPairBound.normalizedOutputLogOdds_sum_ge_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.normalizedOutputLogOdds_sum_ge_one_iff

/-- info: 'BinaryPairBound.informationCoords_contact_output_curve_deriv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.informationCoords_contact_output_curve_deriv_eq

/-- info: 'BinaryPairBound.exists_extendedRatio_eq_rhoSquared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.exists_extendedRatio_eq_rhoSquared

/-- info: 'BinaryPairBound.continuousAt_S_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.continuousAt_S_comp

/-- info: 'BinaryPairBound.interior_cap_maximizer_saturates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.interior_cap_maximizer_saturates

/-- info: 'BinaryPairBound.S_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.S_zero_right

/-- info: 'BinaryPairBound.S_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.S_zero_left

/-- info: 'BinaryPairBound.contactQ_pos_of_reflection_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.contactQ_pos_of_reflection_le

/-- info: 'BinaryPairBound.informationCoords_output_curve_deriv_neg_of_reflection_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.informationCoords_output_curve_deriv_neg_of_reflection_le

/-- info: 'BinaryPairBound.contactReflection_le_of_supporting_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.contactReflection_le_of_supporting_contact

/-- info: 'BinaryPairBound.contactQ_pos_of_supporting_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.contactQ_pos_of_supporting_contact

/-- info: 'BinaryPairBound.informationCoords_supporting_output_curve_deriv_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.informationCoords_supporting_output_curve_deriv_neg

/-- info: 'BinaryPairBound.contactSystem_partial_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.contactSystem_partial_isInvertible

/-- info: 'BinaryPairBound.exists_feasible_contact_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.exists_feasible_contact_family

/-- info: 'BinaryPairBound.coefficientCoords_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.coefficientCoords_strictMonoOn

/-- info: 'BinaryPairBound.existsUnique_boundary_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.existsUnique_boundary_continuation

/-- info: 'BinaryPairBound.tendsto_boundaryContinuationSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.tendsto_boundaryContinuationSlope

/-- info: 'BinaryPairBound.boundaryContinuation_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.boundaryContinuation_eventually

/-- info: 'BinaryPairBound.interior_cap_maximizer_distinguishedInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.interior_cap_maximizer_distinguishedInput

/-- info: 'BinaryPairBound.boundary_improvement_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.boundary_improvement_zero_right

/-- info: 'BinaryPairBound.normalized_cap_maximizer_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.normalized_cap_maximizer_interior

/-- info: 'BinaryPairBound.maximizersMerge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.maximizersMerge

/-- info: 'BinaryPairBound.mainTheorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.mainTheorem

/-- info: 'BinaryPairBound.sharp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.sharp_bound

/-- info: 'BinaryPairBound.sharp_equality_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.sharp_equality_iff

/-- info: 'BinaryPairBound.fixed_cap_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.fixed_cap_optimum

/-- info: 'BinaryPairBound.BinaryLaw.mutualInfo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.BinaryLaw.mutualInfo_eq

/-- info: 'BinaryPairBound.BinaryLaw.independent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.BinaryLaw.independent_iff

/-- info: 'BinaryPairBound.binaryLaw.independent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.binaryLaw.independent_iff

/-- info: 'BinaryPairBound.binary_random_variable_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.binary_random_variable_bound

/-- info: 'BinaryPairBound.binary_random_variable_equality_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.binary_random_variable_equality_iff

/-- info: 'BinaryPairBound.binaryContraction_eq_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.binaryContraction_eq_coefficient

/-- info: 'BinaryPairBound.FiniteInfo.contracts_binary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.contracts_binary_iff

/-- info: 'BinaryPairBound.FiniteInfo.coefficient_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.coefficient_binary

/-- info: 'BinaryPairBound.FiniteInfo.entropy_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.entropy_nonneg

/-- info: 'BinaryPairBound.FiniteInfo.entropy_transfer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.entropy_transfer_le

/-- info: 'BinaryPairBound.FiniteInfo.entropy_mix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.entropy_mix_le

/-- info: 'BinaryPairBound.FiniteInfo.contracts_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.contracts_coefficient

/-- info: 'BinaryPairBound.FiniteInfo.coefficient_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.coefficient_le_iff

/-- info: 'BinaryPairBound.FiniteInfo.coefficient_eq_sup_KL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.coefficient_eq_sup_KL

/-- info: 'BinaryPairBound.FiniteInfo.relativeEntropy_dataProcessing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.relativeEntropy_dataProcessing

/-- info: 'BinaryPairBound.FiniteInfo.joint_conditional_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.joint_conditional_mass

/-- info: 'BinaryPairBound.FiniteInfo.jointCoefficient_default_irrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.jointCoefficient_default_irrel

/-- info: 'BinaryPairBound.FiniteInfo.Contracts.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.Contracts.prod

/-- info: 'BinaryPairBound.FiniteInfo.Contracts.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.Contracts.power

/-- info: 'BinaryPairBound.FiniteInfo.coefficient_power_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.coefficient_power_le

/-- info: 'BinaryPairBound.FiniteInfo.processedLaw_contraction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.processedLaw_contraction_le

/-- info: 'BinaryPairBound.FiniteInfo.processedLaw_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.processedLaw_bound

/-- info: 'BinaryPairBound.FiniteInfo.iid_binary_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.iid_binary_bound

/-- info: 'BinaryPairBound.FiniteInfo.iid_joint_binary_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.iid_joint_binary_bound

/-- info: 'BinaryPairBound.FiniteInfo.iid_dsbs_binary_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.iid_dsbs_binary_bound

/-- info: 'BinaryPairBound.FiniteInfo.iid_dsbs_binary_bound_entropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.iid_dsbs_binary_bound_entropy

/-- info: 'BinaryPairBound.J_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.J_reverse

/-- info: 'BinaryPairBound.bidirectional_strict_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.bidirectional_strict_of_ne

/-- info: 'BinaryPairBound.equal_directed_cap_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.equal_directed_cap_optimum

/-- info: 'BinaryPairBound.binary_random_variable_bidirectional_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.binary_random_variable_bidirectional_bound

/-- info: 'BinaryPairBound.binary_random_variable_bidirectional_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.binary_random_variable_bidirectional_strict

/-- info: 'BinaryPairBound.FiniteInfo.coefficient_power_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.coefficient_power_succ

/-- info: 'BinaryPairBound.FiniteInfo.iid_joint_binary_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.iid_joint_binary_mass

/-- info: 'BinaryPairBound.FiniteInfo.ratios_eq_probabilityRatios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.ratios_eq_probabilityRatios

/-- info: 'BinaryPairBound.binaryMutualInfo_eq_entropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.binaryMutualInfo_eq_entropy

/-- info: 'BinaryPairBound.binaryLaw_mass_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.binaryLaw_mass_eq_sum

/-- info: 'BinaryPairBound.binaryLaw_iid_joint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.binaryLaw_iid_joint_eq

/-- info: 'BinaryPairBound.iid_joint_random_variable_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.iid_joint_random_variable_bound

/-- info: 'BinaryPairBound.iid_joint_random_variable_contraction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.iid_joint_random_variable_contraction_le

/-- info: 'BinaryPairBound.iid_dsbs_random_variable_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.iid_dsbs_random_variable_bound

/-- info: 'BinaryPairBound.iid_dsbs_random_variable_bound_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.iid_dsbs_random_variable_bound_source

-- The standard finite KL coefficient excludes the unchanged input law.
/-- info: 'BinaryPairBound.FiniteInfo.relativeEntropy_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.relativeEntropy_eq_zero_iff

/-- info: 'BinaryPairBound.FiniteInfo.relativeEntropy_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.relativeEntropy_pos_iff

/-- info: 'BinaryPairBound.FiniteInfo.standardKLRatios_eq_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.standardKLRatios_eq_positive

/-- info: 'BinaryPairBound.FiniteInfo.probabilityRatios_eq_insert_standard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.probabilityRatios_eq_insert_standard

/-- info: 'BinaryPairBound.FiniteInfo.coefficient_eq_standardKLCoefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.coefficient_eq_standardKLCoefficient

/-- info: 'BinaryPairBound.FiniteInfo.coefficient_eq_sup_KL_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.coefficient_eq_sup_KL_ne

/-- info: 'BinaryPairBound.FiniteInfo.coefficient_eq_sup_positive_KL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.coefficient_eq_sup_positive_KL

/-- info: 'BinaryPairBound.FiniteInfo.coefficient_eq_zero_of_no_alternative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.coefficient_eq_zero_of_no_alternative

/-- info: 'BinaryPairBound.FiniteInfo.supported_eq_of_pointMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.supported_eq_of_pointMass

/-- info: 'BinaryPairBound.FiniteInfo.coefficient_eq_zero_of_pointMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.coefficient_eq_zero_of_pointMass

/-- info: 'BinaryPairBound.FiniteInfo.standardKLRatios_of_fullSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.standardKLRatios_of_fullSupport

/-- info: 'BinaryPairBound.FiniteInfo.coefficient_eq_sup_KL_ne_of_fullSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.coefficient_eq_sup_KL_ne_of_fullSupport

-- The primary AGKN definition requires full support and directly excludes Q = P.
/-- info: 'BinaryPairBound.FiniteInfo.agkn_denominator_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.agkn_denominator_pos

/-- info: 'BinaryPairBound.FiniteInfo.agknRatios_eq_standardKLRatios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.agknRatios_eq_standardKLRatios

/-- info: 'BinaryPairBound.FiniteInfo.agknCoefficient_eq_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.agknCoefficient_eq_coefficient

/-- info: 'BinaryPairBound.FiniteInfo.agknCoefficient_eq_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.agknCoefficient_eq_sup

/-- info: 'BinaryPairBound.FiniteInfo.agknCoefficient_eq_zero_of_no_alternative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.agknCoefficient_eq_zero_of_no_alternative

/-- info: 'BinaryPairBound.FiniteInfo.agknCoefficient_eq_zero_of_output_pointMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.agknCoefficient_eq_zero_of_output_pointMass

/-- info: 'BinaryPairBound.FiniteInfo.agknCoefficient_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.agknCoefficient_mem

/-- info: 'BinaryPairBound.FiniteInfo.bernoulli_fullSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.bernoulli_fullSupport

/-- info: 'BinaryPairBound.FiniteInfo.agknCoefficient_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.agknCoefficient_binary

/-- info: 'BinaryPairBound.FiniteInfo.iid_binary_bound_agkn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryPairBound.FiniteInfo.iid_binary_bound_agkn

-- The original target now has an unconditional proof.
#check (BinaryPairBound.mainTheorem : BinaryPairBound.MainTheorem)
#check @BinaryPairBound.sharp_bound
#check @BinaryPairBound.sharp_equality_iff
#print axioms BinaryPairBound.mainTheorem

-- Probability-space and Section 10 interfaces, with their complete types.
#check @BinaryPairBound.binary_random_variable_equality_iff
#check @BinaryPairBound.FiniteInfo.iid_joint_binary_bound
#check @BinaryPairBound.FiniteInfo.iid_dsbs_binary_bound_entropy
#check @BinaryPairBound.iid_joint_random_variable_bound
#check @BinaryPairBound.iid_dsbs_random_variable_bound
#check @BinaryPairBound.iid_dsbs_random_variable_bound_source
#check @BinaryPairBound.binary_random_variable_bidirectional_strict

-- Exact standard KL formula and its domain, including zero-mass atoms.
#check @BinaryPairBound.FiniteInfo.coefficient_eq_standardKLCoefficient
#check @BinaryPairBound.FiniteInfo.coefficient_eq_sup_positive_KL
#check @BinaryPairBound.FiniteInfo.coefficient_eq_sup_KL_ne_of_fullSupport

-- Direct AGKN definition: full-support input and distinct test laws.
#check @BinaryPairBound.FiniteInfo.agknCoefficient
#print BinaryPairBound.FiniteInfo.agknRatios
#check @BinaryPairBound.FiniteInfo.agkn_denominator_pos
#check @BinaryPairBound.FiniteInfo.agknCoefficient_eq_coefficient
#check @BinaryPairBound.FiniteInfo.agknCoefficient_binary
#check @BinaryPairBound.FiniteInfo.iid_binary_bound_agkn
