"""Results and supporting assertions for Section 5."""

CONDITIONAL_PROOFS = {"5.3", "5.case"}
PREFIX = "ClassicalFPP.SectionFive."
SUPPORTING = {key: tuple(PREFIX + name for name in names.split()) for key, names in {
    "5.1": "content_ge_half content_projection terminal_content folded_sites lowering_nonnegative_above_one "
           "quaternionicUnitaryLeviDatum quaternionicUnitaryFoldedDatum "
           "quaternionic_unitary_datum_translation quaternionic_unitary_inducing_equiv "
           "quaternionicSymplecticMatrixGroup quaternionicSymplecticMatrixGroup_mem "
           "quaternionic_symplecticLevi_mem_iff quaternionicUnitaryLeviHom "
           "quaternionicUnitaryLeviHom_injective quaternionicSiegelLevi quaternionicSiegelLeviHom "
           "quaternionicSiegelLeviHom_bijective quaternionicSiegelLeviEquiv quaternionicSiegelLeviEquiv_matrix "
           "siegelMixedSymmetric siegelMixedSymmetric_injective siegelMixedSymmetric_range "
           "siegelMixedAction siegelMixedCongruence siegelMixedSymmetric_lie "
           "siegelMixedSymmetric_congruence siegelMixedCongruence_det siegelMixedAction_trace "
           "siegelNoncompactRadical siegelNoncompactRadical_mem siegelNoncompactRadicalEquiv "
           "siegelNoncompactRadical_lie siegelNoncompactAdjoint siegelNoncompactAdjoint_trace "
           "siegelNoncompactCongruence siegelNoncompactCongruence_matrix siegelNoncompactCongruence_det "
           "siegel_folded_determinant_character symplecticSiegelParabolic symplecticSiegelParabolic_mem "
           "positive_diagonal_nonnegative_eigen_mem_siegel "
           "quaternionicSignatureForm_complex quaternionicSignatureForm_star quaternionicSignatureForm_square "
           "quaternionicSymplecticRealLie quaternionicSymplecticRealLie_mem "
           "quaternionicSymplecticConjugation_mem quaternionicRealUnitaryIncl "
           "quaternionicRealUnitaryIncl_injective quaternionicSymplecticRealPart "
           "quaternionicSymplecticImagPart quaternionicSymplectic_parts "
           "quaternionicSymplecticComplexificationMap quaternionicSymplecticComplexificationMap_tmul "
           "quaternionicSymplecticComplexificationMap_bijective quaternionicSymplecticComplexification "
           "quaternionicSymplecticComplexification_conjugation quaternionicSymplecticReal_neg_star "
           "quaternionicSymplecticCartan quaternionicSymplecticCartan_matrix "
           "quaternionicSymplecticCartan_involutive quaternionicSymplecticRealLie_finite "
           "quaternionicSymplecticRealLie_center quaternionicSymplecticRealLie_isKilling "
           "quaternionicSymplecticCartan_isCartan quaternionicSymplecticComplexification_theta "
           "quaternionicCompactExtraForm "
           "quaternionicCompactHopfIdeal "
           "quaternionicCompactCoordinateAlgebra "
           "quaternionicCompactRestriction "
           "quaternionicCompactRestriction_surjective "
           "quaternionicCompactGenericFullMatrix "
           "quaternionicCompactGenericMatrix "
           "quaternionicCompactGenericFullMatrix_restriction "
           "quaternionicCompactGenericMatrix_blocks "
           "quaternionicCompactGenericMatrix_symplectic "
           "quaternionicCompactGenericMatrix_orthogonal "
           "quaternionicCompactGenericFullMatrix_extra "
           "quaternionicCompactCoordinate_ext "
           "scalarSymplecticCayley_quaternionic_form "
           "unitary_upper_preserves_quaternionic_form "
           "quaternionicCompactComplexRestriction "
           "quaternionicCompactUniversal "
           "quaternionicCompactComplexMatrix "
           "quaternionicCompactComplexMatrix_extra "
           "quaternionicCompactComplexMatrix_inverse "
           "quaternionicCompactUniversal_symplectic "
           "quaternionicCompactGeneralLinearRestriction "
           "quaternionicCompactGeneralLinearRestriction_matrix "
           "quaternionicCompactDefiningRepresentation "
           "quaternionicCompactDefiningRepresentation_coefficients "
           "quaternionicCompactDefiningRepresentation_point "
           "quaternionicCompactExtraForm_blocks "
           "unitary_inverse_preserves_quaternionic_form "
           "symplectic_inverse_compact_extra "
           "quaternionicCompactEval "
           "quaternionicCompactEval_full "
           "quaternionicCompactEval_matrix "
           "quaternionicCompactSymplecticRestriction "
           "quaternionicCompactSymplecticRestriction_matrix "
           "quaternionicSymplecticUniversal "
           "quaternionicSymplecticUniversal_mem "
           "quaternionicCompactReverseRealHom "
           "quaternionicCompactReverseHom "
           "quaternionicCompactReverseHom_matrix "
           "quaternionicCompactReverseHom_upper "
           "quaternionicCompactComplexCoordinate_ext "
           "quaternionicCompactReverse_comp_forward "
           "quaternionicCompactForward_comp_reverse "
           "quaternionicCompactSymplecticHopfEquiv "
           "unitary_scalarCompactInverse_realification "
           "unitary_realification_compact "
           "unitary_symplectic_realification_extra "
           "quaternionicCompactRealPointMatrix "
           "quaternionicCompactRealPointMatrix_realification "
           "quaternionicCompactRealPointMatrix_unitary "
           "quaternionicCompactRealPointMatrix_symplectic "
           "quaternionicCompactRealPointMatrix_image "
           "quaternionicCompactRealPointMatrix_injective "
           "quaternionicCompactRealSymplecticHom "
           "quaternionicCompactRealSymplecticHom_injective "
           "quaternionicCompactRealSymplecticHom_range "
           "quaternionicCompactOriginalRealPointsEquiv "
           "quaternionicCompactOriginalRealPointsEquiv_matrix "
           "quaternionicCompactOriginalRealPointsEquiv_action "
           "quaternionicCompactUpperCoordinate_ext "
           "quaternionicCompactDefiningMatrixLieHom "
           "quaternionicCompactDefiningMatrixLieHom_apply "
           "quaternionicCompactDefiningMatrixLieHom_mem "
           "quaternionicCompactDefiningSymplecticLieHom "
           "quaternionicCompactDefiningSymplecticLieHom_injective "
           "quaternionicCompactSymplecticTangentPoint "
           "quaternionicCompactSymplecticTangentPoint_matrix "
           "quaternionicCompactSymplecticTangentPoint_fst "
           "quaternionicCompactSymplecticTangent "
           "quaternionicCompactSymplecticTangent_differential "
           "quaternionicCompactDefiningSymplecticLieHom_surjective "
           "quaternionicCompactDefiningLieEquiv "
           "quaternionicCompactBlockCoordinates "
           "quaternionicCompactBlockCoordinates_J "
           "quaternionicCompactBlockCoordinates_signature "
           "quaternionicCompactBlock_mem_iff "
           "quaternionicCompactBlockLieHom "
           "quaternionicCompactBlockLieHom_injective "
           "quaternionicCompactBlockLieHom_range_iff "
           "quaternionicCompactProductCoordinateAlgebra "
           "quaternionicCompactProductDefiningLieEquiv "
           "quaternionicCompactOriginalTangentInclusion "
           "quaternionicCompactOriginalTangentInclusion_matrix "
           "quaternionicCompactOriginalTangentInclusion_injective "
           "quaternionicCompactOriginalTangentInclusion_range "
           "symplecticCoordinateAlgebra_isReduced "
           "symplecticCoordinateAlgebraicPointsSeparate "
           "quaternionicCompactAlgebraicPointsSeparate "
           "quaternionicCompactProductAlgebraicPointsSeparate "
           "quaternionicCompactProductMatrix "
           "quaternionicCompactProductDefining "
           "quaternionicCompactProductDefining_coefficients "
           "quaternionicCompactProductMatrix_blocks "
           "quaternionicCompactProductMatrix_symplectic "
           "quaternionicCompactProductPoints "
           "quaternionicCompactProductPoints_matrix "
           "quaternionicCompactOriginalAdjoint "
           "quaternionicCompactOriginalAdjointInclusion "
           "quaternionicCompactOriginalAdjointInclusion_linear "
           "quaternionicCompactOriginalAdjoint_atPoint "
           "quaternionicCompactProductDefining_differential "
           "quaternionicCompactOriginalAdjoint_differential "
           "quaternionicCompactOriginalAdjoint_lie "
           "quaternionicCompactOriginalBracketHom "
           "originalQuaternionicSymplecticCartanPair "
           "symplecticDiagonalParameter "
           "symplecticDiagonalParameter_eigenvalue_real "
           "positive_diagonal_root_parabolic_le_siegel "
           "quaternionicDiagonalGrading "
           "quaternionicDiagonalGrading_matrix "
           "quaternionicDiagonalGrading_theta "
           "quaternionicGradedParabolic "
           "quaternionicGradedParabolic_le_siegel "
           "quaternionicContentCoordinates "
           "quaternionicContentCoordinates_ge_half "
           "quaternionicContentCoordinates_pos "
           "quaternionicContentGrading "
           "quaternionicContentGrading_matrix "
           "quaternionicContentGrading_theta "
           "quaternionicContentParabolic "
           "quaternionicContentParabolic_le_siegel "
           "quaternionicDiagonalGrading_conjugation "
           "quaternionicDiagonalGrading_imaginary_compact "
           "quaternionicContentGrading_imaginary_compact "
           "quaternionicGradedParabolic_theta "
           "quaternionicGradedParabolic_proper "
           "quaternionicContentParabolic_theta "
           "quaternionicContentParabolic_proper "
           "quaternionicSiegelConjugation "
           "quaternionicSiegelLie_mem_iff "
           "quaternionicUnitarySiegelLieHom "
           "quaternionicUnitarySiegelLieHom_injective "
           "quaternionicUnitarySiegelLieHom_range "
           "quaternionicSiegelRealLie "
           "quaternionicSiegelRealLieEquiv "
           "quaternionicSiegelComplexification "
           "quaternionicSiegelComplexification_tmul "
           "quaternionicSiegelComplexification_matrix "
           "quaternionicSiegelComplexification_conjugation "
           "quaternionicSiegelMatrixCoordinates "
           "originalQuaternionicSiegelPair "
           "quaternionicSiegelDefiningGKModule "
           "quaternionicSiegelDefiningGKModule_finite "
           "quaternionicSiegelDefiningGKModule_action "
           "quaternionicSiegelDefiningGKModule_compact "
           "quaternionicSiegelDeterminantCharacter "
           "quaternionicSiegelDeterminantCharacter_differential "
           "quaternionicSiegelDeterminantCharacter_point "
           "exists_quaternionicSiegel_full_coefficients "
           "minuscule_basis_weight minuscule_simple_root_powers_iff "
           "minuscule_positive_quotient_map_iff lowering_minuscule_quotient_map_above_one "
           "exists_cyclic_quotient_surjection "
           "minusculeDefiningLieHom_injective minusculePositiveAlgebra_cartan "
           "minuscule_positive_presentation_cyclic tensorDualHomLieEquiv "
           "exists_tensor_highestWeight_of_cyclic_dual_map "
           "minusculePositive_isScalarTower minusculePositive_ι_smul "
           "exists_minuscule_tensor_highest_of_dual_presentation "
           "lieDualAnnihilator lieDualCoannihilator lieDualAnnihilatorEquiv dual_lie_irreducible "
           "equiv_dual_of_surjective lowest_positive_cyclic coefficient_dual_positive_cyclic "
           "lowest_root_power_zero "
           "minusculeComplexIsKilling minusculeCartan_isCartan minusculeCartan_mem_iff "
           "minusculeOpposite minusculeOpposite_cartan minusculeOpposite_rootSpace "
           "minusculeOpposite_map_positive "
           "minusculeOppositePositive "
           "exists_verma_highest_coefficient verma_quotient_center_evaluation "
           "highest_vector_center_evaluation highest_vector_centralCharacter "
           "highest_weights_same_shifted_orbit "
           "minuscule_reflection_difference_coordinates minuscule_reflection_long_coordinates "
           "minusculeWeightSquares_weyl minuscule_dominant_weyl_eq minusculeRho_eq_row "
           "minuscule_dominant_shifted_weyl_eq highest_weight_coroot_nat highest_weight_is_dominant_row "
           "dominant_highest_weights_eq_of_centralCharacter "
           "exists_lieModuleEquiv_of_same_root_highestWeight "
           "exists_enveloping_induced_equiv "
           "enveloping_highest_weight_coroot_nat isSimpleModule_of_cyclic_highest_line "
           "isSimpleModule_verma_quotient_of_comparison symplectic_highest_weight_eq "
           "isSimpleModule_finite_symplectic_verma_quotient "
           "highest_line_borel_stable simpleRoot_power_borel_stable "
           "pbw_relation_span exists_pbw_relation_quotient_equiv "
           "exists_pbw_relation_quotient_equiv_of_image "
           "induced_generator_action induced_simpleRoot_power_borel_stable "
           "exists_induced_power_quotient_equiv exists_verma_root_power_quotient_equiv "
           "enveloping_map_preserves_ker borel_span_le_ker "
           "exists_verma_quotient_lowest_coefficient exists_verma_dual_positive_generator "
           "span_range_smul_ne_zero algEquiv_left_span exists_scaled_relation_quotient_equiv "
           "rootSpace_nonzero_smul exists_root_power_quotient_equiv "
           "exists_opposite_simple_power_quotient_equiv "
           "minusculeSimpleIndex minusculeIndexedRoot_eq minuscule_simple_exponent "
           "minuscule_indexed_relations exists_opposite_row_quotient_equiv "
           "exists_minuscule_lowest_quotient_map "
           "nonempty_minuscule_linear_presentation exists_minuscule_dual_presentation "
           "exists_minuscule_verma_tensor_highest "
           "isIrreducible_of_cyclic_symplectic_highest isIrreducible_lieSpan_symplectic_highest "
           "tensor_highestWeight_of_lieEquiv exists_minuscule_tensor_highest "
           "exists_minuscule_tensor_constituent lowering_minuscule_constituent_above_one "
           "subrepresentation_irreducible_iff_isAtom finiteDifferentialSubrepresentationEquiv "
           "finiteDifferential_isIrreducible_iff "
           "exists_group_subrepresentation_of_differentiated_irreducible "
           "complexified_tensor_differential_tmul exists_minuscule_group_tensor_constituent "
           "quaternionComplexCoordinates quaternionComplexCoordinates_fst quaternionComplexCoordinates_snd "
           "quaternionComplexCoordinates_star_mul endQuaternionCoordinates "
           "endQuaternionCoordinates_inl endQuaternionCoordinates_inr endQuaternionCoordinates_hermitian "
           "endQuaternionMatrix endQuaternionMatrix_mulVec endQuaternionMatrix_preserves_forms "
           "endQuaternionMatrix_mem_unitary endQuaternionMatrix_mem_symplectic endQuaternionSymplecticHom "
           "endQuaternionMatrix_injective unitary_symplectic_preserves_forms exists_endQuaternionMatrix_iff "
           "mem_endQuaternionSymplectic_range_iff endQuaternionCompactMatrixEquiv "
           "compactSymplecticRealLieAlgebra symplectic_conjTranspose_mem compactSymplecticAdjoint "
           "compactSymplecticRealForm compactSymplecticRealForm_mem compactSymplecticRealPart "
           "compactSymplecticImagPart compactSymplectic_parts compactSymplecticComplexificationMap "
           "compactSymplecticComplexificationMap_tmul compactSymplecticComplexificationMap_bijective "
           "compactSymplecticComplexification compactSymplecticComplexification_tmul "
           "compactSymplectic_exp_mem compactSymplectic_curve_tangent exists_compactSymplectic_curve_iff "
           "lowered_row_first_level_of_theorem23 "
           "quaternionicContentCentralizerIdeal_le_sectionFourProductEval_ker "
           "quaternionicCompactProductCoordinate_ext "
           "quaternionicContentSectionFourForward_comp_reverse "
           "quaternionicContentSectionFourReverse_injective "
           "quaternionicContentCompactLeviCoordinate_isDomain "
           "quaternionicContentCompactLeviCoordinate_connected "
           "quaternionicContentBottomLayerCartan quaternionicFullRootHalfSum_transport "
           "quaternionicFullRootHalfSum_ordered originalQuaternionicFullWeightBasis_parameter "
           "quaternionicSite_nonnegative_implies_content_nonnegative "
           "originalQuaternionicCompactParameter_dominant "
           "quaternionicContentCompatiblePositiveCartan_sites "
           "originalQuaternionicCoordinateForm_full_evaluation originalQuaternionicContentWeight "
           "quaternionicContentBottomCartan_contains "
           "minusculeStandardPositiveElement_halfSum originalQuaternionicCompactWeightData_rho "
           "originalQuaternionicCompactCartanBasis_repr_imaginary_real "
           "originalQuaternionicCoordinateWeight_real originalQuaternionicCoordinateWeight_factors "
           "originalQuaternionicRowWeight_add_two_rho "
           "quaternionicContentBottomCartan_parameter_dominant "
           "quaternionicContentBottomCartan_content_dominant "
           "quaternionicContentBottomCartan_shifted_dominant "
           "quaternionicContentCompatiblePositiveCartan_ordered_halfSum "
           "quaternionicContentCompatiblePositiveCartan_order "
           "originalQuaternionicCompactWeight_exists_real_coordinates "
           "originalQuaternionicCoordinateForm_sq_dist originalQuaternionicCoordinateWeight_full_sum "
           "quaternionicContentBottomCartan_isLambdaA originalQuaternionicRowWeight_real "
           "quaternionicContentBottomCartan_compactDominant quaternionicContentBottomLayerInput "
           "quaternionicLieCentralizerRestriction_surjective quaternionicLieCentralizerRestriction_kernel "
           "quaternionicLieCentralizer_stabilizerIdeal quaternionicLieCentralizerAmbientPair_fixes "
           "quaternionicSiegelGrading quaternionicSiegelCompactLeviCoordinateAlgebra "
           "quaternionicSiegelCompactLeviRestriction_kernel "
           "quaternionicSiegelCompactLeviAmbientPair_fixes_grading "
           "quaternionicContentCompatiblePositiveCartan_siegel_adapted "
           "quaternionicContentParabolic_le_siegelGrading "
           "quaternionicSiegelCompactLevi_inclusion_mem_levi quaternionicSiegelGradedLeviPair "
           "quaternionicSiegelGradedParabolicPair quaternionicSiegelProperParabolic "
           "quaternionicSiegelGrading_matrix quaternionicSiegelLieInclusion_injective "
           "quaternionicSiegelProperParabolic_mem_levi_iff quaternionicSiegelLieInclusion_range "
           "quaternionicSiegelLeviLieEquiv quaternionicSiegelLeviLieEquiv_inclusion "
           "quaternionicCompactProductLeviEval quaternionicCompactProductLeviEval_matrix "
           "quaternionicSiegelLeviUniversalMatrix_block_diagonal "
           "quaternionicSiegelLeviUniversalUpper_isUnit "
           "quaternionicSiegelLeviUniversalLower_eq_inverse_transpose "
           "quaternionicSiegelCompactForward_comp_reverse quaternionicSiegelCompactReverse_comp_forward "
           "quaternionicSiegelCompactCoordinateEquiv quaternionicSiegelCompactCoordinate_isDomain "
           "quaternionicSiegelCompactCoordinate_connected quaternionicSiegelCompactCoordinate_points "
           "quaternionicSiegelCompactForward_counit quaternionicSiegelCompactForward_comul "
           "quaternionicSiegelCompactHopfEquiv quaternionicSiegelCompactHopfEquiv_toAlgEquiv "
           "quaternionicSiegelCompactTangent_matrix compactUnitaryMatrixPair_inclusion_entry "
           "quaternionicSiegelCompactHopfEquiv_upper quaternionicSiegelLeviLieEquiv_inverse_matrix "
           "quaternionicSiegelPairComparison_inclusion quaternionicSiegelComplexLie "
           "compactUnitaryMatrixPair_adjoint_differential quaternionicSiegelPair_adjoint_differential "
           "quaternionicSiegelPairComparison_adjoint quaternionicSiegelUnitaryModule "
           "quaternionicSiegelUnitaryModule_irreducible quaternionicSiegelLeviLieEquiv_conjugation "
           "quaternionicSiegelBottomLayerCartan quaternionicSiegelBottomCartan_isLambdaA "
           "quaternionicSiegelBottomCartan_contains quaternionicSiegelBottomLayerInput "
           "quaternionicSiegelUnitaryConjugation quaternionicSiegelUnitaryConjugation_lie "
           "exists_quaternionicSiegelUnitaryForm quaternionicSelectedSiegelModule "
           "quaternionicSelectedSiegelModule_irreducible quaternionicSelectedSiegel_lowestWeight "
           "quaternionicCompactCartan_matrix quaternionicSiegelNoncompactRadicalEquiv "
           "quaternionicSiegel_noncompactShift quaternionicSelectedSiegel_lowestWeight_coordinates "
           "quaternionicSiegelRadicalEquiv quaternionicSiegel_determinantWeight "
           "quaternionicSiegel_compact_positive quaternionicSiegel_highestWeights_grading_eq "
           "quaternionicSiegel_determinant_cross quaternionicSiegel_twist_lowest_iff "
           "quaternionicSelectedTwistedSiegelModule quaternionicSelectedTwistedSiegelModule_irreducible "
           "exists_quaternionicSelectedTwistedSiegel_form quaternionicSelectedSiegel_twisted_lowest "
           "quaternionicSiegelLeviType quaternionicSiegelLeviType_differential "
           "quaternionicSiegelLeviType_occurs quaternionicSiegelLeviType_isotypic "
           "quaternionicSiegel_tangent_topEntry quaternionicSiegel_tangent_bottomEntry "
           "quaternionicSiegelLeviType_highest originalQuaternionic_productType_highest_factors "
           "originalQuaternionic_signed_highest_neighbor "
           "quaternionicUnitaryWeight quaternionicUnitaryWeight_dominant "
           "quaternionicUnitaryWeight_shift_antitone quaternionicUnitaryWeight_shift_admissible "
           "quaternionicSiegel_directional_witness_types "
           "originalQuaternionic_signed_shifted_first_level_indefinite "
           "quaternionicUnitaryCoordinateWeight originalQuaternionicSignedWeight_coordinates "
           "quaternionicUnitaryCoordinateWeight_shift originalQuaternionicSignedWeight_real "
           "minusculeRowWeight_positive_coroot_nonneg originalQuaternionicRowWeight_coroot_nonneg "
           "originalQuaternionicRowWeight_compactDominant quaternionicSiegel_twisted_signed_shifted_indefinite "
           "quaternionicUnitaryWeight_shiftedSites originalQuaternionicRowWeight_cost_sites "
           "originalQuaternionicRowWeight_cost_unitary originalQuaternionicRowWeight_cost_eq_of_sites "
           "originalQuaternionicIntegerWeight_compactDominant originalQuaternionicSignedWeight_compactDominant "
           "quaternionicUnitaryWeight_rows_of_shiftedSites originalCompactType_highest_weight_unique "
           "originalQuaternionicCompact_highest_weight_unique originalQuaternionic_lowest_cost_le "
           "quaternionicSiegel_determinant_differential quaternionicSiegel_determinant_twist_iso "
           "quaternionicSiegel_twisted_weight_coordinates quaternionicSiegel_unitary_directional_transfer "
           "quaternionicSiegel_lowest_of_preserved_sites QuaternionicLemma51Transfer "
           "quaternionicLemma51Transfer_of_empty_row original_lemma51_positive_ranks "
           "original_lemma51 original_lemma51_all_ranks",
    "5.2": "retainedRank_bounds tailWeight_site retained_weight_bound positive_site_parameters "
           "positive_coordinate_bounds original_residual_sites original_exterior_lower original_residual_contents "
           "original_near_boundary original_exterior_gap paired_zero_content original_exterior_content_gt_one "
           "original_retained_content_lt complete_content_blocks content_le_one_retained "
           "position_bounds lineWeight_bounds residual_pair_contents "
           "residual_unmatched_enumeration residual_exterior_gap discrete_minimum residual_norm_minimum "
           "quaternionic_noncompactShift_coordinate_zero quaternionic_noncompactShift_zero_of_support "
           "quaternionicResidualGradingCoordinates quaternionicResidualCartanSpan "
           "quaternionic_original_residual_shift_zero compactRowExcess compactRowExcess_nonneg "
           "residual_full_norm_excess_minimum originalQuaternionicRowWeight_cost_excess "
           "originalQuaternionic_residual_cost_minimum originalQuaternionic_residual_cost_minimum_of_le "
           "original_retained_cost_minimum minusculePrefixElement minuscule_prefix_spectral_bounds "
           "minuscule_weight_prefix_bound prefixSum_castLE diagonal_weight_prefix_bounds "
           "diagonal_weight_cost_minimum diagonal_quotient_prefix_bounds diagonal_quotient_cost_minimum "
           "quaternionicResidualCompactEmbedding quaternionicResidualCompactEmbedding_injective "
           "quaternionicLineInducing quaternionicLineInducing_tprod_of_norm_one "
           "quaternionicLineInducing_positive_real quaternionicLineCoefficientCoordinates_intertwines "
           "quaternionicLineComplexInducing_eq quaternionicLineComplexHighest_ne_zero "
           "quaternionicLineComplexHighest_torus quaternionicCompactLineEquiv quaternionicCompactLineUnits "
           "quaternionicResidualParabolic quaternionicResidualParabolic_theta "
           "quaternionicResidualParabolic_proper quaternionicResidualParabolic_levi_sup_radical "
           "quaternionicResidualLeviProjection_kernel quaternionicResidualInducingCoefficient "
           "quaternionicResidualCompactCoefficient quaternionicResidualCompactCoefficient_apply "
           "quaternionicResidualCompactCoefficient_independent quaternionicResidualCoefficientHighest_ne_zero "
           "quaternionicResidualCoefficientHighest_torus quaternionicUnitSymmetricPower_cyclic "
           "quaternionicUnitSymmetricPower_extremal_eigenline "
           "quaternionicUnitSymmetricPower_continuous_coefficients "
           "quaternionicUnitSymmetricPower_semisimple quaternionicUnitSymmetricPower_irreducible "
           "quaternionicCompactLineCoefficient_irreducible quaternionicLineComplexInducing_compact "
           "quaternionicLineComplexInducing_irreducible quaternionicLineInducing_irreducible "
           "quaternionicResidualGradingCoordinates_dominant quaternionicResidualCompatiblePositiveCartan "
           "quaternionicResidualCompatiblePositiveCartan_adapted "
           "quaternionicResidualCompatiblePositiveCartan_compact_positive "
           "quaternionicResidualCompactToLevi quaternionicResidualInducingCoefficient_compact "
           "quaternionicResidualCompactCoefficient_irreducible "
           "quaternionicResidualInducingCoefficient_irreducible "
           "quaternionicResidualCompactCoefficient_surjective "
           "quaternionicResidualCompactCoefficient_cyclic "
           "quaternionicResidualCompactLeviCoordinateAlgebra quaternionicResidualGradedLeviPair "
           "quaternionicResidualGradedParabolicPair quaternionicResidualProperParabolic "
           "quaternionicResidualProperParabolic_q quaternionicResidualProperParabolic_l "
           "exists_quaternionicResidualCartanTangent quaternionicResidualCartanTangent "
           "quaternionicResidualCartanTangent_eq "
           "quaternionicCompactComplexEval "
           "quaternionicCompactComplexEval_matrix "
           "quaternionicCompactProductComplexEval "
           "quaternionicCompactProductComplexEval_blocks "
           "quaternionicCompactProductCoordinate_isDomain "
           "quaternionicCutoffParameterAlgebra_isDomain "
           "quaternionicCutoffParameterEval_constants "
           "quaternionicCutoffParameterEval_left "
           "quaternionicCutoffParameterEval_right "
           "quaternionicCutoffParameterAmbientEval "
           "quaternionicCutoffParameterAmbientEval_specialize "
           "quaternionicLieCentralizerEval "
           "quaternionicLieCentralizerEval_comp "
           "quaternionicLieCentralizerUniversal_commutes "
           "quaternionicCutoffCentralizerParameterMap "
           "quaternionicCutoffCentralizerParameterMap_injective "
           "quaternionicCutoffCentralizerCoordinate_isDomain "
           "quaternionicZeroOneCentralizerCoordinate_isDomain "
           "quaternionicResidualCompactLeviCoordinate_isDomain "
           "quaternionicResidualCompactLeviCoordinate_connected "
           "quaternionicResidualCompactLeviCoordinate_points "
           "quaternionicResidualBottomLayerCartan "
           "quaternionicResidualBottomLayerCartan_shift_zero "
           "quaternionicResidualFullGrading_eq_zero "
           "quaternionicResidualParabolic_eq_top "
           "quaternionicResidualRadical_eq_bot "
           "quaternionicResidualLevi_eq_top "
           "quaternionicResidualParabolic_eq_top_iff "
           "quaternionicCrossSplitElement quaternionicCrossSplitElement_theta "
           "quaternionicResidualSplitElement quaternionicResidualSplitElement_entry "
           "quaternionicResidualSplitElement_theta quaternionicResidualSplitElement_ne_zero "
           "quaternionicResidualOrdinaryParabolic "
           "quaternionicResidualSplit_real_eigenspaces_eq_top "
           "quaternionicResidualOrdinaryParabolic_compact_sum "
           "quaternionicResidualOrdinaryCompactCoordinates "
           "quaternionicResidualOrdinaryParabolic_compact_iff "
           "quaternionicResidualOrdinaryCompact_inclusion_commutes "
           "quaternionicResidualOrdinaryParabolicPair "
           "quaternionicResidualOrdinaryParabolicPair_inclusion "
           "quaternionicResidualOrdinaryParabolicPair_adjoint "
           "quaternionicResidualOrdinaryCompactTangent_lift "
           "quaternionicResidualOrdinaryCompactTangent_range "
           "quaternionicResidualOrdinaryLevi "
           "quaternionicResidualOrdinaryRadical "
           "quaternionicResidualOrdinaryLeviProjection "
           "quaternionicResidualOrdinaryLeviProjection_left "
           "quaternionicResidualOrdinaryLeviProjection_kernel "
           "quaternionicResidualOrdinaryLeviSubcomodule "
           "quaternionicResidualOrdinaryLeviPair "
           "quaternionicResidualOrdinaryLeviPair_inclusion "
           "quaternionicResidualOrdinaryLeviPair_adjoint "
           "quaternionicResidualOrdinaryRadical_eigenspaces "
           "quaternionicResidualOrdinaryRadical_le_parabolic "
           "quaternionicResidualOrdinary_exists_split "
           "quaternionicResidualOrdinaryRadicalSubcomodule "
           "quaternionicResidualOrdinaryLeviProjection_adjoint "
           "quaternionicResidualOrdinaryLeviProjection_inclusion "
           "quaternionicResidualOrdinaryAmbient_preservesBracket "
           "quaternionicResidualOrdinaryRelativeData "
           "quaternionicResidualOrdinaryRelativeData_radical_range "
           "quaternionicResidualOrdinaryRadical_conjugation "
           "quaternionicResidualOrdinaryNormalizedData "
           "originalQuaternionicDefiningAction "
           "originalQuaternionicDefiningGKModule "
           "originalQuaternionicDefiningGKModule_action "
           "quaternionicResidualOrdinaryLeviDefiningModule "
           "quaternionicResidualOrdinaryLeviSplitElement "
           "quaternionicResidualOrdinaryLeviSplitElement_central "
           "quaternionicResidualOrdinaryLeviSplitElement_fixed "
           "quaternionicResidualOrdinaryFibreDefiningModule "
           "quaternionicResidualSplitVector "
           "quaternionicResidualSplitVector_injective "
           "quaternionicResidualSplitVector_eigen "
           "quaternionicResidualSplitMatrix_upper_positive "
           "quaternionicResidualSplitMatrix_upper_negative "
           "quaternionicResidualSplitMatrix_lower_positive "
           "quaternionicResidualSplitMatrix_lower_negative "
           "quaternionicResidualSplitMatrix_upper_tail "
           "quaternionicResidualSplitMatrix_lower_tail "
           "quaternionicResidualSplit_eigenvector_eq "
           "quaternionicResidualSplitEigenspaceEquiv "
           "quaternionicResidualOrdinaryFibreSpace "
           "quaternionicResidualOrdinaryFibreSpace_eq "
           "quaternionicResidualOrdinaryFibreEigenspaceEquiv "
           "quaternionicResidualOrdinaryFibreCoordinates "
           "quaternionicResidualOrdinaryFibre_finrank "
           "quaternionicResidualRegularParameters "
           "quaternionicResidualRegularParameters_positive "
           "quaternionicResidualRegularParameters_square_injective "
           "quaternionicResidualRegularFibreCoordinates "
           "quaternionicResidualRegularFibre_finrank "
           "quaternionicResidualOrdinaryFibreCoordinates_symm_val "
           "quaternionicResidualOrdinaryFibreCoordinates_apply "
           "quaternionicResidualRegularFibreMatrixCoordinates "
           "quaternionicResidualRegularFibreLieHom "
           "quaternionicResidualRegularFibreLieHom_action "
           "quaternionicResidualRegularFibreTrace "
           "quaternionicResidualRegularFibreTrace_matrix "
           "quaternionicResidualRegularFibreTrace_adjoint "
           "quaternionicResidualRegularFibreTrace_entries "
           "quaternionicResidualRegularFibreTrace_compact_zero "
           "quaternionicResidualOrdinaryLineParameter "
           "quaternionicResidualOrdinaryLineParameter_value "
           "quaternionicResidualOrdinaryLineParameter_differential "
           "quaternionicResidualOrdinaryParabolicLineParameter "
           "quaternionicResidualOrdinaryParabolicLineParameter_differential "
           "quaternionicResidualOrdinaryParameters "
           "quaternionicResidualOrdinaryParameters_value "
           "quaternionicResidualOrdinaryParameters_differential "
           "quaternionicResidualOrdinaryParabolic_tangent_intersection",
    "5.3": "exchange_constants exchangeSymplecticForm_invariant exchangeModification_equivariant "
           "exchangeVector_mem exchangeVector_modified exchangeFiniteTransition_ne_zero "
           "exchangeVector_cartan exchangeVector_positive exchangeCompactCasimir_highest "
           "exchangeVector_Casimir exchangeSymmetricPower_Casimir "
           "exchangeCompactCasimir_euler exchangeCompactCasimir_homogeneous "
           "exchangeCasimir_tensor_decomposition exchangeCompactCasimir_defining "
           "exchangeCrossCasimir_coordinates exchangeCrossCasimir_on_hook "
           "exchangeCompactCasimir_hook exchangeModification_Casimir_difference "
           "exchangeInvariantTensor_lie exchangeBivector_equivariant exchangeBivector_symmetrization "
           "exchangeInvariantInsertion_contraction_homogeneous exchangeHookProjection_contraction "
           "exchangeHookProjection_idempotent exchangeZeroTransition_ne_zero "
           "exchangeCompactCasimir_degree exchangeCompactCasimir_degreeHook "
           "exchangeZeroTransition_Casimir_difference "
           "quaternionicNormSq_rpow quaternionicWeightOneMultiplier_hasDerivAt "
           "quaternionicSphericalMultiplier_hasDerivAt "
           "endSphereEquiv_measurePreserving endSphere_second_moment "
           "endQuaternion_product_moment endQuaternion_conjugate_moment endQuaternion_normSq_moment "
           "endQuaternion_projection endQuaternion_projection_conjugate endQuaternion_projected_multiplier "
           "endQuaternionCoefficient_inner endQuaternionCoefficient_ne_zero "
           "endQuaternion_projected_multiplier_ne_zero "
           "endQuaternionInsertion_injective endQuaternionTypeEquiv endQuaternionType_finrank "
           "endQuaternionSphereRight_preserving endQuaternionCompactRepresentation "
           "endQuaternionCompactAction_const endQuaternionCompactAction_conjugate "
           "endQuaternionLpCompactAction_toLp endQuaternionLpCompactRepresentation "
           "endQuaternionLpCompactAction_norm endQuaternionLpCompactAction_fixed "
           "endQuaternionHermitian_invariant endQuaternionHermitian_move "
           "endQuaternionLargeRepresentation endQuaternionDefiningRepresentation "
           "endQuaternionLargeAction_coefficient endQuaternionTypeEuclideanEquiv "
           "endQuaternionLargeLpRepresentation endQuaternionLargeLpAction_norm "
           "endQuaternionLargeLpAction_coefficient endQuaternionLargeTypeEquiv "
           "endQuaternionProductRepresentation endQuaternionProductRepresentation_ae "
           "endQuaternionProductRepresentation_norm endQuaternionProductRepresentation_coefficient "
           "endQuaternionProductRepresentation_const endQuaternionProductTypeEquiv "
           "endQuaternionComplex_smul endQuaternionComplexInner endQuaternionComplex_finrank "
           "endQuaternionComplexProductAction_restrict endQuaternionComplexProductRepresentation "
           "endQuaternionComplexProduct_inner endQuaternionComplexFiberRepresentation "
           "endQuaternionConstantIsometry endQuaternionConstant_covariant "
           "endQuaternionConstantTypeEquiv endQuaternionConstantType_finrank "
           "endQuaternionComplexDefiningRepresentation endQuaternionComplexDefiningIsometry "
           "endQuaternionComplexInsertion_injective endQuaternionComplexInsertion_covariant "
           "endQuaternionComplexTypeEquiv endQuaternionComplexType_restrict "
           "endQuaternionComplexType_finrank "
           "endQuaternionComplexProjection_real endQuaternionComplex_projected_multiplier "
           "endQuaternionComplex_projected_multiplier_ne_zero "
           "endQuaternionComplexProjection_covariant "
           "endQuaternionComplexFiber_irreducible endQuaternionConstantType_irreducible "
           "endQuaternionComplexDefining_irreducible endQuaternionComplexType_irreducible "
           "endQuaternionTangentRepresentation endQuaternionEndTransition_formula "
           "endQuaternionEndTransition_single endQuaternionEndTransition_injective "
           "endQuaternionEndTransition_ne_zero endQuaternionEndTransition_covariant "
           "endQuaternion_complex_left_projection endQuaternionEndVariation_projection "
           "endQuaternionEndVariation_projection_ne_zero endQuaternionEndVariation_hasDerivAt "
           "endQuaternionCompactEmbedding endQuaternionDenominator_ne_zero "
           "endQuaternionIndefiniteHermitian_invariant "
           "endQuaternionBoundaryValue_norm endQuaternionDenominator_mul "
           "endQuaternionBoundary_mul endQuaternionBoundaryHomeomorph "
           "endQuaternionInducingWeight_mul endQuaternionInducedRepresentation "
           "endQuaternionInducedRepresentation_multiplier endQuaternionInducedEquiv "
           "endQuaternionInducedRepresentation_compact endQuaternionInducedRepresentation_compact_toLp "
           "endQuaternionBoost_add endQuaternionBoost_neg endQuaternionDenominator_boost "
           "quaternionicWeightOneMultiplier_curve continuousMap_comp_constant_hasDerivAt "
           "endQuaternionEndVariation_average endQuaternionComplexCoefficient_covariant "
           "endQuaternionBoost_constant_hasDerivAt endQuaternionBoost_constant_Lp_hasDerivAt "
           "endQuaternionBoost_projected_hasDerivAt endQuaternionIntertwiner_coefficient_scalar "
           "endQuaternionIntertwiner_coefficient_injective endQuaternionIntertwiner_constant_positive "
           "endQuaternionIntertwiner_coefficient_negative "
           "endQuaternionSphericalRepresentation endQuaternionSphericalWeight_formula "
           "endQuaternionSphericalRepresentation_compact endQuaternionSpherical_constant_hasDerivAt "
           "endQuaternionSphericalIntertwiner_firstSpace_scalar "
           "endQuaternionSphericalIntertwiner_firstSpace_injective "
           "endQuaternionSphericalIntertwiner_constant_pairing "
           "endQuaternionSphericalIntertwiner_firstSpace_negative "
           "weight_zero_exchange_types weight_one_exchange_types end_types "
           "moving_weight_zero_bounds moving_weight_one_bounds moving_sums end_scalar",
    "5.case": "exists_lowest_rows selected_absolute_gap fine_coordinates parameter_stages selected_segments "
              "no_separated_segment siegel_normalization CartanData.Describes.boundary siegel_boundary "
              "CartanData.Spectrum.small_crossing TailOrder.exists_order retained_lines CartanData.moving_lines "
              "TailOrder.axes_range TailOrder.base TailOrder.change ZeroFactor.positions retained_parameters "
              "original_proposition52 quaternionicResidualSelectedFamily retained_first_level "
              "quaternionic_proposition53_first_level",
}.items()}

SUPPORTING["5.case"] += ("ClassicalFPP.UnitarySignatureContext.two_sided_boundary",)

SUPPORTING["5.2"] += (
    "ClassicalFPP.CartanPair.split_adjoint_real_eigenspaces_eq_top",
    "ClassicalFPP.nonnegativeAdjoint_sup_fixed_eq_top",
    "ClassicalFPP.nonnegativeAdjoint_fixed_iff_commutes",
    "ClassicalFPP.exists_rationalStabilizer_tangent_lift",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.GKModule.symmetricAlgebra",
    "ClassicalFPP.GKModule.symmetricAlgebra_action_ι",
    "ClassicalFPP.GKModule.symmetricEuler",
    "ClassicalFPP.GKModule.symmetricHomogeneous",
    "ClassicalFPP.GKModule.mem_symmetricHomogeneousSubmodule",
    "ClassicalFPP.GKModule.symmetricHomogeneous_finite",
    "ClassicalFPP.GKModule.symmetricEuler_coordinates",
    "ClassicalFPP.PolynomialEuler.euler_eq_smul_iff",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricLine",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricCoefficient",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricCoefficient_finite",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricParameters_differential",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryParameterEvaluation_bijective",
    "ClassicalFPP.SymmetricPowerAlgebra.inclusion_injective",
    "ClassicalFPP.GKModule.symmetricPowerHomogeneousEquiv",
    "ClassicalFPP.GKModule.symmetricPowerHomogeneousMap_atPoint",
    "ClassicalFPP.GKModule.symmetricHomogeneousCoordinatesEquiv_atPoint",
    "ClassicalFPP.GKModule.symmetricHomogeneous_twist_action_scalar",
    "ClassicalFPP.GKModule.centralActionEigenspace_self_action",
    "ClassicalFPP.OrdinaryInduction.NormalizedData.parameterEvaluation_finrank",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryFibre_split_action",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedSymmetricLine_split_action",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricLineCoordinates",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricLineCoordinates_tprod",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricLineCoordinates_symm_tprod",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricLineHighest_ne_zero",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricLineCoordinates_atPoint",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedSymmetricLine_atPoint",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedSymmetricLineCoordinates_atPoint",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.symplecticLineProduct",
    "ClassicalFPP.symplecticLineProduct_injective",
    "ClassicalFPP.symplecticSignConjugation",
    "ClassicalFPP.symplecticSignConjugation_blocks",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCompactPositiveHom",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCompactProductHom",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCompactProductHom_injective",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCompactProductHom_negative_matrix",
    "ClassicalFPP.pairedCompactBlock_commutes_split",
    "ClassicalFPP.symplecticLineProduct_commutes_weight",
    "ClassicalFPP.symplecticLineProduct_centralizes_pairedSplit",
    "ClassicalFPP.SectionFive.quaternionicResidualSplitElement_paired_blocks",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCompactProductMatrix_coordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCompactProductMatrix_commutes_split",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCompactProductEval",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCompactProductEval_matrix",
    "ClassicalFPP.SectionFive.quaternionicResidualRegularFibreCoordinates_atProductPoint",
    "ClassicalFPP.SectionFive.symplecticLinePairAction_endQuaternionMatrix",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryOriginalCompactEval",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedSymmetricLineCoordinates_atOriginalCompact",
    "ClassicalFPP.pairTensorFoldCoordinates",
    "ClassicalFPP.pairTensorFoldCoordinates_atPoint",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricCoefficientCoordinates",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricCoefficientCoordinates_atOriginalCompact",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricCoefficient_cyclic",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandardParameters",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandardModule",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandardModule_finrank",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricCoefficient_subcomodule_simple",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricCoefficient_hom_surjective",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricLineCoordinates_atSymplecticProduct",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricCoefficientCoordinates_atSymplecticProduct",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryDiagonalPoint",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHighest_diagonal",
    "ClassicalFPP.tensor_eigenline_of_eigenspace",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryAxisPoint",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricLine_axis_eigenline",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricLine_axis_tensor",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHighestSpace",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHighestSpace_finrank",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryDiagonalValues",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryDiagonalMatrix",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCompactProductMatrix_diagonal",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryDiagonalPoint_matrix",
    "ClassicalFPP.SectionFive.quaternionicCompactDiagonalCoordinate",
    "ClassicalFPP.SectionFive.quaternionicCompactDiagonalCoordinate_matrix",
    "ClassicalFPP.SectionFive.quaternionicCompactDiagonalCoordinate_tangent",
    "ClassicalFPP.SectionFive.quaternionicCompactMatrixAction",
    "ClassicalFPP.SectionFive.quaternionicCompactDiagonalWeight_coact",
    "ClassicalFPP.SectionFive.quaternionicCompactDiagonalPoint",
    "ClassicalFPP.SectionFive.quaternionicCompactDiagonalWeight_atPoint",
    "ClassicalFPP.SectionFive.quaternionicCompactDiagonalWeight_of_atPoint",
    "ClassicalFPP.SectionFive.quaternionicCompactDiagonalPoint_matrix",
    "ClassicalFPP.SectionFive.quaternionicCompactDiagonalPoint_eq_eval",
    "ClassicalFPP.SectionFive.quaternionicCompactPoint_eq_diagonal",
    "ClassicalFPP.SectionFive.quaternionicCompactDiagonalWeightSpace",
    "ClassicalFPP.SectionFive.mem_quaternionicCompactDiagonalWeightSpace",
    "ClassicalFPP.SectionFive.originalCompactType_highest_torusSpace_eq_span",
    "ClassicalFPP.exists_linearEquiv_of_highestWeight_zero",
    "ClassicalFPP.tensor_trivial_factor_equiv",
    "ClassicalFPP.rationalProductCompactType_trivial_left",
    "ClassicalFPP.SectionFive.originalCompactType_zero_highest_trivial",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryDiagonalPoint_right",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryDiagonalPoint_left",
    "ClassicalFPP.SectionFive.originalQuaternionic_zero_left_factor",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySourceWeightSpace",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySourceWeightSpace_mem_iff",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySourceWeightSpace_finrank",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySourceHighestSpace_finrank",
    "ClassicalFPP.CartanPair.compactType_zero_highest_trivial",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySourceHighestSpace_finrank_all_ranks",
    "ClassicalFPP.pairedSymplecticSplitSquareWeights",
    "ClassicalFPP.pairedSymplecticSplit_square",
    "ClassicalFPP.pairedSymplecticSplit_centralizer_support",
    "ClassicalFPP.pairedSymplecticCompactCentralizer_decomposition",
    "ClassicalFPP.symplecticLineProduct_surjective_of_support",
    "ClassicalFPP.symplecticPairedCompactCentralizer_range",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCompactProductHom_range",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryCompactPoint_exhaustion",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCompactProductScalarMap",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCompactProductMatrix_map",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCompactFactorRank",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCompactFactorAlgebras",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryPrescribedProductCoordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryPrescribedResidualCoordinate",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryPrescribedLineCoordinate",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryPrescribedUniversal",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryPrescribedProductCoordinates_pointSeparation",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryPrescribedProductEval",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryPrescribedProductEval_line",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryPrescribedProductEval_residual",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryPrescribedProductEval_universal",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCompactProductComplexEval_matrix",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryCompactProductRestriction",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryCompactProductRestriction_matrix",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryCompactProductRetraction",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryCompactProductRetraction_comp_restriction",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryCompactProductRestriction_injective",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryCompactAlgebraicPointsSeparate",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryCompactProductEval_surjective",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryCompact_colinear_iff_product",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandardModule_multiplicity_le_one",
    "ClassicalFPP.hasInvariantOutsideIrreducible_finiteDirectSum",
    "ClassicalFPP.exists_isCompl_finite_sl2",
    "ClassicalFPP.lieIrreducible_of_cyclic_joint_weight_line",
    "ClassicalFPP.lieSpan_irreducible_of_joint_weight_line",
    "ClassicalFPP.SectionFive.minusculeLineLieHom",
    "ClassicalFPP.SectionFive.minusculeLineLieHom_basis",
    "ClassicalFPP.SectionFive.minusculeLineLieHom_commute",
    "ClassicalFPP.SectionFive.minusculeIndependentLinesLieHom",
    "ClassicalFPP.SectionFive.minusculeIndependentLinesLieHom_of",
    "ClassicalFPP.SectionFive.quaternionicIndependentCompactLieAction",
    "ClassicalFPP.SectionFive.originalCompactType_independentLines_constituent",
    "ClassicalFPP.finiteSl2Generator",
    "ClassicalFPP.exists_finite_sl2_equiv_of_same_highest",
    "ClassicalFPP.SectionFive.minusculeLongRoot_mem_positive",
    "ClassicalFPP.SectionFive.minuscule_highest_longRoot_annihilates",
    "ClassicalFPP.SectionFive.quaternionicIndependentCompactLieAction_cartan",
    "ClassicalFPP.SectionFive.quaternionicIndependentCompactLieAction_raising_zero",
    "ClassicalFPP.SectionFive.originalCompactType_independentLines_primitive_constituent",
    "ClassicalFPP.RationalComodule.symmetricPower_inclusion_atPoint",
    "ClassicalFPP.RationalComodule.symmetricPowerComodule",
    "ClassicalFPP.RationalComodule.symmetricPowerComodule_inclusion",
    "ClassicalFPP.RationalComodule.symmetricPowerComodule_atPoint",
    "ClassicalFPP.RationalComodule.symmetricAlgebra_differential",
    "ClassicalFPP.RationalComodule.symmetricPower_differential_pure",
    "ClassicalFPP.SectionFive.quaternionicCompactLinePairCoordinates",
    "ClassicalFPP.SectionFive.quaternionicCompactLineDefining",
    "ClassicalFPP.SectionFive.quaternionicCompactLineDefining_atPoint",
    "ClassicalFPP.SectionFive.quaternionicCompactLineSymmetric",
    "ClassicalFPP.SectionFive.quaternionicCompactLineSymmetric_atPoint",
    "ClassicalFPP.SectionFive.quaternionicCompactLineSymmetric_atOriginalCompact",
    "ClassicalFPP.SectionFive.quaternionicCompactLineSymmetric_simple",
    "ClassicalFPP.SectionFive.minusculeLineLieHom_rank_one_surjective",
    "ClassicalFPP.SectionFive.quaternionicCompactLineTangentHom",
    "ClassicalFPP.SectionFive.quaternionicCompactLineTangentHom_surjective",
    "ClassicalFPP.SectionFive.quaternionicCompactLineDefining_differential",
    "ClassicalFPP.SectionFive.quaternionicCompactLineSymmetricLieAction",
    "ClassicalFPP.SectionFive.quaternionicCompactLineSymmetric_primitive",
    "ClassicalFPP.SectionFive.quaternionicCompactLineSymmetric_lieIrreducible",
    "ClassicalFPP.RationalComodule.piTensorFactorComodule",
    "ClassicalFPP.RationalComodule.piTensorFactorComodule_atPoint_tprod",
    "ClassicalFPP.RationalComodule.piTensorFactorComodule_differential_tprod",
    "ClassicalFPP.SectionFive.quaternionicSymmetricTensorFactorComodule",
    "ClassicalFPP.SectionFive.quaternionicSymmetricTensorFactorLieAction",
    "ClassicalFPP.SectionFive.quaternionicSymmetricTensorFactorLieAction_tprod",
    "ClassicalFPP.SectionFive.quaternionicSymmetricTensorFactorLieAction_commute",
    "ClassicalFPP.SectionFive.quaternionicSymmetricTensorLieAction",
    "ClassicalFPP.SectionFive.quaternionicSymmetricTensorLieAction_of",
    "ClassicalFPP.SectionFive.quaternionicSymmetricTensor_primitive",
    "ClassicalFPP.SectionFive.quaternionicSymmetricTensorFactor_atOriginalCompact",
    "ClassicalFPP.SectionFive.quaternionicSymmetricTensor_lieIrreducible",
    "ClassicalFPP.SectionFive.originalCompactType_independentLines_symmetric_hom",
    "ClassicalFPP.RationalComodule.bialgHomOfPointHom",
    "ClassicalFPP.SectionFive.quaternionicCompactSymplecticPointHom",
    "ClassicalFPP.SectionFive.quaternionicCompactSymplecticPointHom_matrix",
    "ClassicalFPP.SectionFive.quaternionicCompactSymplecticPointHom_injective",
    "ClassicalFPP.SectionFive.quaternionicCompactSymplecticPointHom_eval",
    "ClassicalFPP.SectionFive.quaternionicCompactSymplecticPointEquiv",
    "ClassicalFPP.SectionFive.quaternionicCompactSymplecticPointEquiv_symm",
    "ClassicalFPP.symplecticLineInclusion",
    "ClassicalFPP.symplecticLineInclusion_map",
    "ClassicalFPP.SectionFive.quaternionicCompactLineCoordinate",
    "ClassicalFPP.SectionFive.quaternionicCompactLineCoordinate_matrix",
    "ClassicalFPP.SectionFive.quaternionicCompactLineCoordinate_point",
    "ClassicalFPP.SectionFive.quaternionicCompactLineRestriction",
    "ClassicalFPP.SectionFive.quaternionicCompactLineRestriction_toAlgHom",
    "ClassicalFPP.SectionFive.quaternionicCompactLineRestriction_tangent",
    "ClassicalFPP.SectionFive.originalCompactType_independentLines_rational_hom",
    "ClassicalFPP.SectionFive.quaternionicCompactSymplecticRepresentation",
    "ClassicalFPP.SectionFive.quaternionicCompactSymplecticRepresentation_apply",
    "ClassicalFPP.SectionFive.originalCompactType_independentProduct_hom",
    "ClassicalFPP.symplecticSignConjugatingElement",
    "ClassicalFPP.symplecticSignConjugatingElement_mul",
    "ClassicalFPP.SectionFive.originalCompactType_prescribedProduct_hom",
    "ClassicalFPP.SectionFive.originalQuaternionic_zero_right_trivial",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHom_nonzero",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHom_finrank_eq_one",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandardModule_multiplicity_one",
    "ClassicalFPP.SectionFive.originalCompactType_highest_dominant_row",
    "ClassicalFPP.productCoordinateTensorBialgEquiv",
    "ClassicalFPP.productCoordinateTensorBialgEquiv_apply",
    "ClassicalFPP.productCoordinateLift",
    "ClassicalFPP.productCoordinateLift_tmul",
    "ClassicalFPP.diagonalLaurentFrontRestriction",
    "ClassicalFPP.diagonalLaurentFrontRestriction_evaluation",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySharedDiagonalCoordinate",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySharedDiagonalCoordinate_point",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHom_lift_highest_character",
    "ClassicalFPP.diagonalLaurentFrontRestriction_tangent",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySharedDiagonal_tangent_left",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySharedDiagonal_tangent_right",
    "ClassicalFPP.SectionFive.quaternionicSharedTensor_coordinate_action",
    "ClassicalFPP.SectionFive.quaternionicSharedTensor_character_coordinate",
    "ClassicalFPP.SectionFive.minusculePrefixElement_sum_coordinates",
    "ClassicalFPP.SectionFive.minusculePrefixElement_sum_front_coordinates",
    "ClassicalFPP.SectionFive.quaternionicSharedTensor_character_prefix",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHom_prefix_vector",
    "ClassicalFPP.SectionFive.originalQuaternionic_compactType_product_decomposition_all_ranks",
    "ClassicalFPP.SectionFive.originalQuaternionic_tensor_prefix_cost_minimum",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHom_cost_minimum",
    "ClassicalFPP.SectionFive.OriginalCompactFactorHighest",
    "ClassicalFPP.SectionFive.originalQuaternionic_productType_highest_equations_all_ranks",
    "ClassicalFPP.SectionFive.originalCompactFactorHighest_dominant_row",
    "ClassicalFPP.SectionFive.originalQuaternionicCompact_highest_rows_all_ranks",
    "ClassicalFPP.OrdinaryInduction.NormalizedData.parameterEvaluation_compactHom_finite",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHom_cost_minimum_of_highest",
    "ClassicalFPP.RationalComodule.hom_finrank_pos_iff",
    "ClassicalFPP.CompactType.occurs_iff_finrank_pos",
    "ClassicalFPP.OrdinaryInduction.NormalizedData.parameterEvaluation_nonzero_iff",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedData_compact_coordinate",
    "ClassicalFPP.GKModule.actionTrace_sub_half",
    "ClassicalFPP.GKModule.symmetricHomogeneous_twist_action_trace_compensation",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryFibre_tracefree",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedSymmetricLine_action",
    "ClassicalFPP.pairedSplitEigenCoordinates",
    "ClassicalFPP.pairedSplitEigenCoordinates_action",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryDefiningBlockCoordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryDefiningBlockCoordinates_apply",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryLineSign",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryLineSign_involutive",
    "ClassicalFPP.SectionFive.quaternionicOrdinarySplitWeight",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryDefiningBlockCoordinates_split_action",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryEigenCoordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryEigenCoordinates_split_action",
    "ClassicalFPP.pairedSplitEigenCoordinates_form",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryDefiningBlockCoordinates_form",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryLineSign_form",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryEigenCoordinates_form",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryEigenFunctionCoordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryEigenMatrixCoordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryEigenMatrixCoordinates_action",
    "ClassicalFPP.SectionFive.quaternionicOrdinarySplitEigenvalues",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryEigenMatrixCoordinates_split",
    "ClassicalFPP.SectionFive.quaternionicOrdinarySplitCentralizer_support",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHom_finrank_le_one",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHom_detects_highest",
    "ClassicalFPP.diagonalLaurent_lift_character",
    "ClassicalFPP.diagonalLaurentPointRepresentation_semisimple",
    "ClassicalFPP.diagonalLaurentEvaluation_separating",
    "ClassicalFPP.diagonalLaurentPointHom_apply",
    "ClassicalFPP.diagonalLaurentPointHom",
)

PROOFS = {
    "5.3": {
        "modules": ["ClassicalFPP.SectionFiveQuaternionicProposition53",
                    "ClassicalFPP.SectionFiveQuaternionicProposition53Transfer"],
        "declarations": ["ClassicalFPP.SectionFive.quaternionic_proposition53_deformation",
                         "ClassicalFPP.SectionFive.quaternionic_proposition53_first_level"],
    },
    "5.case": {
        "modules": ["ClassicalFPP.SectionFiveOriginalConclusion"],
        "declarations": ["ClassicalFPP.SectionFive.original_sectionFiveConclusion"],
    },
    "5.1": {
        "modules": ["ClassicalFPP.SectionFiveQuaternionicLemma51"],
        "declarations": ["ClassicalFPP.SectionFive.original_lemma51_all_ranks"],
    },
}

SUPPORTING["5.2"] += (
    "ClassicalFPP.RationalComodule.hom_finite",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryLeviEigenMatrix",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryLevi_eigen_support",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalTupleCoordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalTupleCoordinates_form",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalEigenCoordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalEigenCoordinates_form",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalSplitWeights",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalSplitEigenvalues",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalEigenCoordinates_split_action",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalPositiveIndices",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalPositiveIndices_weights",
    "ClassicalFPP.RationalComodule.homSpace",
    "ClassicalFPP.RationalComodule.homModule",
    "ClassicalFPP.skewAdjointMatrixEndEquiv",
    "ClassicalFPP.skewAdjointMatrixFrameEquiv",
    "ClassicalFPP.OrdinaryInduction.SRV.elementCentralizerEquiv",
    "ClassicalFPP.OrdinaryInduction.SRV.elementCentralizerEquiv_apply",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalLieEquiv",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalLieEquiv_action",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalLieEquiv_split",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalSplitLieElement",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryLeviCanonicalEquiv",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryLeviCanonicalEquiv_action",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryLeviCanonicalEquiv_commutes",
    "ClassicalFPP.matrixFrameAlgEquiv",
    "ClassicalFPP.matrixFrameAlgEquiv_action",
    "ClassicalFPP.matrixFrameAlgEquiv_mem_symplectic_iff",
    "ClassicalFPP.symplecticMatrixFrameEquiv",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryComplexGroupCoordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryComplexMatrixCoordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryComplexMatrixCoordinates_split",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryComplexLeviGroup",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryComplexLeviGroup_mem_iff",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryComplexLeviProductEquiv",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryEigenCoordinates_hermitian",
    "ClassicalFPP.SectionFive.quaternionicLineLeftMatrix",
    "ClassicalFPP.SectionFive.quaternionicLineLeftMatrix_range_iff",
    "ClassicalFPP.SectionFive.quaternionicLineLeftMatrix_det",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalSignatureForm",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalEigenCoordinates_hermitian",
    "ClassicalFPP.matrix_preserves_hermitian_iff",
    "ClassicalFPP.matrixFrameAlgEquiv_preserves_hermitian_iff",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryProductBlockCoordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryProductSignatureForm",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryProductSignatureForm_coordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryComplexLeviProductEquiv_matrix",
    "ClassicalFPP.SectionFive.quaternionicLineLeftMatrixHom",
    "ClassicalFPP.SectionFive.quaternionicLineLeftMatrix_injective",
    "ClassicalFPP.SectionFive.quaternionicLineGeneralLinear",
    "ClassicalFPP.SectionFive.quaternionicLineGeneralLinear_injective",
    "ClassicalFPP.SectionFive.quaternionicLineGeneralLinear_range_iff",
    "ClassicalFPP.SectionFive.quaternionicLineRealGeneralLinear",
    "ClassicalFPP.SectionFive.quaternionicLineRealGeneralLinear_mem_iff",
    "ClassicalFPP.SectionFive.quaternionicLineRealGeneralLinearEquiv",
    "ClassicalFPP.quaternionicLinePair_preserves_iff",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryProductBlockCoordinates_real_iff",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryProductMatrix_preserves_iff",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryComplexLeviProductEquiv_real_iff",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryRealLeviGroup",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryRealLeviGroup_mem_iff",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryRealLeviHom",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryRealLeviProductEquiv",
    "ClassicalFPP.SectionFive.quaternionicLineComplexLeft",
    "ClassicalFPP.SectionFive.quaternionicLineComplexNormalized_eq",
    "ClassicalFPP.SectionFive.quaternionicReducedNormPower_degree_compensation",
    "ClassicalFPP.SectionFive.quaternionicLineComplexInducing_tprod_degree_compensation",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryRealLeviProductEquiv_matrix",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualSplitVector_canonical",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryFibreCoordinates_canonical_vector",
    "ClassicalFPP.SectionFive.quaternionicResidualRegularFibreCoordinates_canonical_vector",
    "ClassicalFPP.SectionFive.quaternionicResidualRegularFibreCoordinates_canonical",
    "ClassicalFPP.symmetricPowerDerivation",
    "ClassicalFPP.symmetricPowerDerivation_tprod",
    "ClassicalFPP.symmetricPowerDerivation_inclusion",
    "ClassicalFPP.symmetricPowerDerivation_natural",
    "ClassicalFPP.GKModule.symmetricPowerHomogeneousMap_action",
    "ClassicalFPP.GKModule.symmetricHomogeneousCoordinatesEquiv_action",
    "ClassicalFPP.SectionFive.quaternionicResidualRegularFibreCoordinates_levi_action",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryPositiveLineMatrix",
    "ClassicalFPP.SectionFive.quaternionicResidualRegularFibreLieHom_canonical",
    "ClassicalFPP.SectionFive.quaternionicResidualRegularFibreTrace_canonical",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandardModule_occurs_iff",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandardModule_isLowest",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandardModule_lowest_multiplicity_one",
    "ClassicalFPP.SectionFive.quaternionicRetainedOrdinaryStandardModule_lowest_multiplicity_one",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.GKModule.symmetricHomogeneousCoordinatesEquiv_twist_action",
    "ClassicalFPP.SectionFive.quaternionicResidualRegularFibre_conj_action",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedSymmetricLineCoordinates_action",
    "ClassicalFPP.SectionFive.quaternionicLineComplexInducing_degree_compensation",
    "ClassicalFPP.SectionFive.quaternionicResidualInducingCoefficient_degree_compensation",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.piTensorHeadTail_differential",
    "ClassicalFPP.pairTensorFoldEquivariantCoordinates",
    "ClassicalFPP.OrdinaryInduction.NormalizedData.parameterInductionTwistIso",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedSymmetricLine_highest_character",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryRawLineDifferential",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryRawLineDifferential_apply",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryFullCoefficientCoordinates",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryLeviParameters",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryLeviParameters_differential",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedCoefficient",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricCoefficientCoordinates_action",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedCoefficientCoordinates_action",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedCoefficientCoordinates_atOriginalCompact",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.symmetricPowerDiagonalFunctional",
    "ClassicalFPP.symmetricPowerDiagonalFunctional_tprod",
    "ClassicalFPP.symmetricPowerDiagonalFunctional_derivation",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicLineLeftMatrixAlgHom",
    "ClassicalFPP.SectionFive.quaternionicLineComplexLeft_matrix",
    "ClassicalFPP.SectionFive.quaternionicLineGeneralLinear_smooth_differential",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicLineComplexLeft_smooth",
    "ClassicalFPP.SectionFive.quaternionicLineComplexLeft_differential",
    "ClassicalFPP.SectionFive.quaternionicLineRawSymmetricPower",
    "ClassicalFPP.SectionFive.quaternionicLineRawSymmetricPower_eq",
    "ClassicalFPP.SectionFive.quaternionicLineRawSymmetricPower_smooth",
    "ClassicalFPP.SectionFive.quaternionicLineRawSymmetricPower_differential",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicLineFirstCoefficient",
    "ClassicalFPP.SectionFive.quaternionicLineFirstCoefficient_highest",
    "ClassicalFPP.SectionFive.quaternionicLineFirstCoefficient_derivation",
    "ClassicalFPP.SectionFive.quaternionicResidualFirstCoefficient",
    "ClassicalFPP.SectionFive.quaternionicResidualFirstCoefficient_highest",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryFirstCoefficient",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryFirstCoefficient_ne_zero",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryFirstCoefficient_action",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicReducedNormPower_smooth",
    "ClassicalFPP.SectionFive.quaternionicReducedNormPower_differential",
    "ClassicalFPP.SectionFive.quaternionicReducedNormPower_differential_trace",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicLineComplexInducing_eq_rawTwist",
    "ClassicalFPP.SectionFive.quaternionicLineComplexInducing_smooth",
    "ClassicalFPP.SectionFive.quaternionicLineComplexInducing_differential",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinaryFullCartan",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryFullCartan_map",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryFullCartanEquiv",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryFullCartanParameter",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryFullCartanParameter_regular",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryPositiveCartan",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinaryChamberMagnitudes",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryChamberMagnitudes_positive",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryChamberMagnitudes_injective",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryChamberCoordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryChamberCoordinates_signed_injective",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryPositiveCartan",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinaryChamber_refines_split",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCartanCoordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCartan_matrix",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCartanCoordinates_parameter",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCartanParameter_matrix",
    "ClassicalFPP.SectionFive.quaternionicOrdinarySplitElement_matrix",
    "ClassicalFPP.SectionFive.quaternionicOrdinarySplitCartanElement",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryFullCartan_le_parabolic",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryPositiveBorel_le_parabolic",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalChamberBasis",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalChamberElement",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalChamber_rho",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCartanRootEquiv",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCartanRootEquiv_weight",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCartanRootEquiv_eval",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryRho_transport",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryRho_apply",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinaryLineLift",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryLineLift_positiveLineMatrix",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicCompactLineDefiningMatrix",
    "ClassicalFPP.SectionFive.quaternionicCompactLineSymmetricLieAction_derivation",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryLineLift_rawLineDifferential",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.positiveRootSubalgebra_eq_adjointGradingRadical",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryRadical_eq_positiveRootSubalgebra",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCartanLift",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryRadical_trace_cartan",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryHalfDensity_cartan",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCoefficientCoordinates_lineLift",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryNormalizedCoefficientCoordinates_lineLift",
)

SUPPORTING["5.2"] += (
    ".quaternionicOrdinaryFirstCoefficient_separates",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCartanAxis",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCartanAxis_coordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCartanAxis_image",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryResidualAxis_commutator",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryLineAxisDifference_commutator",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryRoot_signedCoordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCartanCoordinates_split",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryLineCenterCoordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryLineCenter",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryZeroRoot_lineCenter",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryPositiveRoot_split_nonnegative",
    "ClassicalFPP.SectionFive.quaternionicOrdinarySplitPositiveRoot_positive",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinaryHalfDensity_lineCenter_eq_rho",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryRho_lineCenter",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryHalfDensity_lineCenter",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinaryFullCartan_le_levi",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryLeviCartanLift",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryLeviCanonicalEquiv_val",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryLeviCartanLift_positiveLineMatrix",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryProjection_cartan",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryPairedCoordinateSum",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryHalfDensityWeight",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryHalfDensityWeight_residual",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryHalfDensityWeight_line",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryHalfDensityWeight_apply",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.originalQuaternionic_envelopingCenter_fixed",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandardParameters_eq_levi_pullback",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandardModule_coefficientIso",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCartanWeight",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCartanWeight_apply",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCoefficientCartanCoordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryInfinitesimalCoordinates",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryInfinitesimalParameter",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCoefficient_density_rho_shift",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.ordinaryInflatedEnvelopingAction",
    "ClassicalFPP.ordinaryInflatedCoefficientSeparatesAt",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryProjection_surjective",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryInflatedFirstCoefficient_separates",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.ordinaryInflationCoefficientFunctional",
    "ClassicalFPP.SectionFive.ordinaryInflationFunctional_apply",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryPositiveBorel_le_normalizedParabolic",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryNormalizedFirstCoefficient_root",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinaryPositiveParabolicLift",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryInflatedLieCoefficient",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryNormalizedFirstCoefficient_positive",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.trivialRationalCompactType",
    "ClassicalFPP.SectionFive.exists_originalCompactType_highest_row",
    "ClassicalFPP.SectionFive.originalQuaternionic_trivialCompactType_highest_zero",
    "ClassicalFPP.SectionFive.exists_originalQuaternionic_zero_left_highest_row",
)

SUPPORTING["5.2"] += (
    "ClassicalFPP.SectionFive.original_proposition52",
)

PROOFS["5.2"] = {'modules': ['ClassicalFPP.SectionFiveQuaternionicProposition52'], 'declarations': ['ClassicalFPP.SectionFive.original_proposition52']}

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.exponentsAt",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.exponentsAt_moving",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.exponentsAt_fixed",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.cutoff_nonnegative",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.exponentsAt_nonnegative",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.fixed_abs_bound",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.moving_gt_cutoff",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.moving_above_fixed",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.moving_difference_constant",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.zero_line_walls",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.one_line_walls",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.zero_line_end_wall",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.one_line_end_wall",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.zero_moving_sum",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.one_moving_sum",
    "ClassicalFPP.independentSignedTensorSum",
    "ClassicalFPP.positiveTensorCoordinate",
    "ClassicalFPP.independentSignedTensorSum_coordinate",
    "ClassicalFPP.independentSignedTensorSum_ne_zero",
    "ClassicalFPP.independentSignedTensorSum_map",
    "ClassicalFPP.independentSignedTensorSum_projection_ne_zero",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionic_raise_first_zero_admissible",
    "ClassicalFPP.SectionFive.quaternionic_lower_last_one_admissible",
    "ClassicalFPP.SectionFive.quaternionic_exists_first_zero",
    "ClassicalFPP.SectionFive.quaternionic_exists_last_one",
    "ClassicalFPP.SectionFive.tensorDualHom_symm_highestWeight",
    "ClassicalFPP.SectionFive.cyclic_covariant_map_weight",
    "ClassicalFPP.SectionFive.exists_tensor_highestWeight_with_coefficient",
    "ClassicalFPP.SectionFive.exists_minuscule_tensor_highest_with_coefficient",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.movingCharacter",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.movingCharacter_value",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.movingCharacter_differential",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.parametersAt_differential",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.movingCharacter_compact_zero",
    "ClassicalFPP.tensorDualHom_inner",
    "ClassicalFPP.tensor_projection_ne_zero_of_coefficient",
    "ClassicalFPP.independentSignedTensorSum_projection_ne_zero_of_coefficient",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicMovingLineParameters",
    "ClassicalFPP.SectionFive.quaternionicMovingBlockLevi",
    "ClassicalFPP.SectionFive.quaternionicMovingBlockLevi_contains_original",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.symplectic_positive_diagonal_sum_eq_half_trace",
    "ClassicalFPP.matrix_trace_mul_eq_zero_of_involution",
    "ClassicalFPP.centralizerTraceCharacter",
    "ClassicalFPP.lieCharacter_zero_on_derived",
    "ClassicalFPP.SectionFive.quaternionicMovingBlockProjection",
    "ClassicalFPP.SectionFive.quaternionicMovingBlockTrace",
    "ClassicalFPP.SectionFive.quaternionicMovingBlockTrace_original",
    "ClassicalFPP.SectionFive.quaternionicMovingBlockTrace_bracket",
    "ClassicalFPP.SectionFive.quaternionicMovingBlockTrace_zero_on_derived",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalMatrixEquiv",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalMatrixEquiv_lie",
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCanonicalLieEquiv_trace_pair",
    "ClassicalFPP.SectionFive.quaternionicSplitTraceDirection",
    "ClassicalFPP.SectionFive.quaternionicSplitTraceDirection_apply",
    "ClassicalFPP.SectionFive.quaternionicSplitTraceDirection_compact_zero",
    "ClassicalFPP.SectionFive.quaternionicMovingBlockTrace_eq_splitTrace",
    "ClassicalFPP.SectionFive.quaternionicMovingBlockTrace_compact_zero",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.matrix_diagonal_zero_of_nonzero_adjoint_weight",
    "ClassicalFPP.matrix_diagonal_trace_zero_of_nonzero_adjoint_weight",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicMovingBlockTrace_zero_of_adjoint_weight",
    "ClassicalFPP.SectionFive.quaternionicMovingBlockTrace_radical_zero",
    "ClassicalFPP.SectionFive.quaternionicMovingBlockTrace_parabolic",
    "ClassicalFPP.SectionFive.quaternionicMovingBlockTrace_normalizedProjection",
    "ClassicalFPP.SectionFive.quaternionicNormalizedParabolic_compact_sum",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.leviParametersAt_differential",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.normalizedCoefficient_action_sub",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.compactSpace_quaternionicCompactRealPoints",
    "ClassicalFPP.SectionFive.quaternionicCompact_exists_positive_invariant_form",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exists_minuscule_tensor_normalized_coefficient",
    "ClassicalFPP.RationalComodule.sesquilinear_differential_of_invariant",
    "ClassicalFPP.SectionFive.quaternionicCompactRealCoordinate_smooth",
    "ClassicalFPP.SectionFive.quaternionicCompactRealCoordinate_isDomain",
    "ClassicalFPP.SectionFive.quaternionicCompactRealPoint_separating",
    "ClassicalFPP.SectionFive.quaternionicCompactRealPoints_separating",
    "ClassicalFPP.SectionFive.quaternionicCompact_exists_positive_algebraic_form",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicCompactUniversal_conjugation",
    "ClassicalFPP.SectionFive.quaternionicCompactDefiningLieEquiv_conjugation",
    "ClassicalFPP.tensor_projection_ne_zero_of_scaled_coefficient",
    "ClassicalFPP.independentSignedTensorSum_projection_ne_zero_of_scaled_coefficient",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicCompact_exists_positive_adjoint_form",
    "ClassicalFPP.SectionFive.exists_minuscule_tensor_hermitian_coefficient",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.tensor_lie_adjoint",
    "ClassicalFPP.invariant_submodule_starProjection_commutes",
    "ClassicalFPP.lieSubmodule_starProjection_lie",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.exists_equivariant_tensor_projection_of_coefficient",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.originalCompactType_exists_hermitian_highest_tensors",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.originalDefiningBlock_exists_positive_adjoint_form",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.originalCompactType_exists_detecting_highest_projection",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.minuscule_positive_coefficient_nonzero_of_le",
    "ClassicalFPP.SectionFive.minuscule_negative_coefficient_nonzero_of_le",
    "ClassicalFPP.SectionFive.originalCompactType_exists_zero_row_detector",
    "ClassicalFPP.SectionFive.originalCompactType_exists_one_row_detector",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.negativeTensorCoordinate",
    "ClassicalFPP.independentSignedTensorSum_negative_coordinate",
    "ClassicalFPP.independentSignedTensorSum_projection_ne_zero_of_negative",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.independentSignedTensorSum_projection_ne_zero_iff",
    "ClassicalFPP.independentSignedTensorSum_projection_ne_zero_scale_negative_iff",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.originalCompactType_exists_moving_tensor_projection",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.linearMap_detects_adjoint_image_of_functional",
    "ClassicalFPP.linearMap_detects_adjoint_image",
    "ClassicalFPP.linearMap_adjoint_lie",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.originalCompactTensor_rationalEndomorphism_of_block",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.exists_functional_of_detected_highest_line",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.tensorFunctionalEvaluation",
    "ClassicalFPP.tensorFunctionalEvaluation_coefficient",
    "ClassicalFPP.tensorFunctionalEvaluation_detects_adjoint_image",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualSplitTensor",
    "ClassicalFPP.SectionFive.quaternionicResidualSplitTensor_original",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.originalCompactType_highest_coefficient_descends",
    "ClassicalFPP.SectionFive.quaternionicCompact_cartan_kernel_stable",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.originalCompactType_exists_original_split_tensor_projection",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.finiteCoordinateHermitianForm",
    "ClassicalFPP.finiteCoordinateHermitianForm_apply",
    "ClassicalFPP.finiteCoordinateHermitianForm_symm",
    "ClassicalFPP.finiteCoordinateHermitianForm_positive",
    "ClassicalFPP.finiteCoordinateHermitianForm_mulVec",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualSplitElement_compact_blocks",
    "ClassicalFPP.SectionFive.quaternionicSplitTraceDirection_tensor_tmul",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.highestWeightVector_adjoint_of_fixed",
    "ClassicalFPP.adjoint_mem_lieSpan_of_mem",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.tensorEvaluation_nonzero_on_adjoint_highest_constituent",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicSplitTraceDirection_tensor_inner",
    "ClassicalFPP.SectionFive.quaternionicMovingBlockTrace_tensor_inner",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.tensorMiddleSwap",
    "ClassicalFPP.tensorMiddleSwap_insert",
    "ClassicalFPP.tensorReorderedEvaluation",
    "ClassicalFPP.tensorReorderedEvaluation_tmul",
    "ClassicalFPP.tensorReorderedEvaluation_coefficient",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicMovingTensorEvaluation",
    "ClassicalFPP.SectionFive.quaternionicMovingTensorEvaluation_tmul",
    "ClassicalFPP.SectionFive.quaternionicMovingTensorEvaluation_eq_reordered",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHom_highest_coefficient",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.originalCompactType_exists_nonzero_moving_evaluation",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.QuaternionicShiftedMovingDetected",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHom_detects_shifted_highest",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.originalCompactBlockTensor_symplecticAction",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.originalCompactBlockHighest_exists_embedding",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.minusculeDifferenceRoot_basis_inl",
    "ClassicalFPP.SectionFive.minusculeNegativeLongRoot_basis_inl",
    "ClassicalFPP.SectionFive.minusculeDefining_lieSpan_basis_eq_top",
    "ClassicalFPP.SectionFive.minusculeDefining_first_highest",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.tensorEvaluation_nonzero_of_range",
    "ClassicalFPP.SectionFive.originalCompactBlockHighest_nonzero_evaluation",
    "ClassicalFPP.SectionFive.quaternionicShiftedMovingDetected_exists_rational_type",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.originalQuaternionic_zero_left_factor_of_pos",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHom_exists_detecting_factor",
    "ClassicalFPP.SectionFive.quaternionicCompactBlockDefining_symplecticAction",
    "ClassicalFPP.SectionFive.quaternionicCompactBlockDefining_exists_compactType",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.QuaternionicRationalMovingDetected",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHom_exists_rational_moving_type",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicMovingTensorSourceEquiv",
    "ClassicalFPP.SectionFive.quaternionicMovingTensorSourceEquiv_tmul",
    "ClassicalFPP.SectionFive.quaternionicOriginalMovingEvaluation",
    "ClassicalFPP.SectionFive.quaternionicOriginalMovingEvaluation_tmul",
    "ClassicalFPP.SectionFive.quaternionicOriginalMovingEvaluation_comp_source",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.CompactWeightData.isNeighbor_of_noncompactAdjoint_occurs",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.originalQuaternionic_exists_product_type",
    "ClassicalFPP.SectionFive.originalQuaternionic_exists_product_detecting_type",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.originalQuaternionic_exists_highest_product_detection",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.QuaternionicProductMovingDetected",
    "ClassicalFPP.SectionFive.quaternionicRationalMovingDetected_exists_product_type",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHom_exists_product_moving_type",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionic_tail_first_zero",
    "ClassicalFPP.SectionFive.quaternionic_tail_last_one",
    "ClassicalFPP.SectionFive.quaternionic_tail_detecting_shift_admissible",
    "ClassicalFPP.SectionFive.quaternionic_zero_tail_first_box_admissible",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicMovingTensorSourceEquiv_atPoint",
    "ClassicalFPP.SectionFive.quaternionicMovingTensorSourceHom",
    "ClassicalFPP.SectionFive.quaternionicMovingTensorSourceHom_bijective",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionic_retained_ambient_detecting_neighbor",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicMovingTensorSource_constructs_neighbor",
    "ClassicalFPP.SectionFive.exchangeSymmetric_fibre_highest_degree",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.QuaternionicOriginalMovingDetected",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHom_exists_detecting_neighbor",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeIndependentLines_generator",
    "ClassicalFPP.SectionFive.exchangeIndependentPolynomialDegreeAction",
    "ClassicalFPP.SectionFive.exchangeSymmetric_fibre_hom_eq_zero",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.OrdinaryInduction.NormalizedData.parameterCompactHomEquiv_of_fixed_fibre",
    "ClassicalFPP.OrdinaryInduction.NormalizedData.parameterCompactHomEquiv_of_fixed_fibre_apply",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangePartialMultiplication",
    "ClassicalFPP.SectionFive.exchangePartialMultiplication_tmul",
    "ClassicalFPP.SectionFive.exchangeDoubleCoordinate",
    "ClassicalFPP.SectionFive.exchangeDoubleCoordinate_tmul",
    "ClassicalFPP.SectionFive.exchangeSecondYoungVector",
    "ClassicalFPP.SectionFive.exchangeSecondYoungVector_ne_zero",
    "ClassicalFPP.SectionFive.exchangeSecondYoungVector_partialMultiplication",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeSecondYoungVector_tensor_expression",
    "ClassicalFPP.SectionFive.exchangeSecondYoungVector_triangular",
    "ClassicalFPP.SectionFive.exchangeSecondYoungVector_cartan",
    "ClassicalFPP.SectionFive.exchangeSecondYoungVector_positive",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeDoubleCoordinate_ext",
    "ClassicalFPP.SectionFive.exchangeDoubleCoordinate_matrixUnit",
    "ClassicalFPP.SectionFive.exchangePolynomial_coeff_euler",
    "ClassicalFPP.SectionFive.exchangeDoubleMonomialWeight",
    "ClassicalFPP.SectionFive.exchangeDoubleCoordinate_diagonal_coeff",
    "ClassicalFPP.SectionFive.exchangeDoubleCoordinate_diagonal_weight",
    "ClassicalFPP.SectionFive.exchangeDoubleCoordinate_joint_weight_support",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeSecondYoungVector_Casimir",
    "ClassicalFPP.SectionFive.exchangeDoubleAxis",
    "ClassicalFPP.SectionFive.exchangeSecondYoungFibreCombination",
    "ClassicalFPP.SectionFive.exchangeSecondYoungFibre_span",
    "ClassicalFPP.SectionFive.exchangeSecondYoungFibreCombination_eq_zero",
    "ClassicalFPP.SectionFive.exchangeSecondYoung_symmetric_highest_kernel_eq_zero",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeAuxiliarySwap",
    "ClassicalFPP.SectionFive.exchangeAuxiliarySwap_coordinate",
    "ClassicalFPP.SectionFive.exchangeDoubleDegreeInclusion",
    "ClassicalFPP.SectionFive.exchangeDoubleDegreeInclusion_homogeneous",
    "ClassicalFPP.SectionFive.exchangeSecondYoungKernel",
    "ClassicalFPP.SectionFive.exchangeSecondYoungKernel_properties",
    "ClassicalFPP.SectionFive.exchangeSecondYoungKernel_highest_eq_zero",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangePlaneSwap",
    "ClassicalFPP.SectionFive.exchangePlaneSwapMatrixEquiv",
    "ClassicalFPP.SectionFive.exchangePlaneSwapMatrixEquiv_transpose",
    "ClassicalFPP.SectionFive.exchangePlaneSwapMatrixEquiv_J",
    "ClassicalFPP.SectionFive.exchangePlaneSwapLieEquiv",
    "ClassicalFPP.SectionFive.exchangePlaneSwapLieEquiv_diagonal",
    "ClassicalFPP.SectionFive.exchangePlaneSwapLieEquiv_simple",
    "ClassicalFPP.SectionFive.exchangeHighest_isHighestWeightVector",
    "ClassicalFPP.SectionFive.exchangeHighest_ordered_lieSpan_irreducible",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeSecondYoungVector_mem_kernel",
    "ClassicalFPP.SectionFive.exchangeSecondYoungCyclic",
    "ClassicalFPP.SectionFive.exchangeSecondYoungCyclic_le_kernel",
    "ClassicalFPP.SectionFive.exchangeSecondYoungCyclic_ne_bot",
    "ClassicalFPP.SectionFive.exchangeIndependentSecondYoungKernelAction",
    "ClassicalFPP.SectionFive.exchangeSecondYoungKernel_fibre_hom_eq_zero",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeIndependentModuleAction",
    "ClassicalFPP.SectionFive.exchangeIndependentHom",
    "ClassicalFPP.SectionFive.exists_injective_lieHom_of_same_exchange_highest",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeHighest_twoRow_fibre_hom_eq_zero",
    "ClassicalFPP.SectionFive.exchangeHighest_symmetric_fibre_hom_eq_zero",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeHighest_independent_weight_bounds",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeIndependent_fibre_hom_injective",
    "ClassicalFPP.SectionFive.exchangeHighest_independent_fibre_bounds",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeHighest_weight_zero_fibre_types",
    "ClassicalFPP.SectionFive.exchangeHighest_weight_one_fibre_types",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.eigenspaces_coset_eq_top_of_irreducible",
    "ClassicalFPP.eigenvalue_mem_coset_of_irreducible",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.minuscule_ad_total_even_spectrum",
    "ClassicalFPP.SectionFive.minuscule_total_weight_parity",
    "ClassicalFPP.SectionFive.minuscule_product_ad_total_even_spectrum",
    "ClassicalFPP.SectionFive.minuscule_product_integral_weight_parity",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeIndependent_fibre_highest_total_weight",
    "ClassicalFPP.SectionFive.exchangeHighest_independent_fibre_parity",
    "ClassicalFPP.SectionFive.exchangeHighest_weight_zero_fibre_types_of_occurrence",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.symplecticCoordinateLieEquiv",
    "ClassicalFPP.SectionFive.symplecticCoordinateLieEquiv_val",
    "ClassicalFPP.SectionFive.symplecticCoordinateLieEquiv_diagonal",
    "ClassicalFPP.SectionFive.ExchangePlaneComplement",
    "ClassicalFPP.SectionFive.exchangePlaneIndexEquiv",
    "ClassicalFPP.SectionFive.exchangePlaneIndexEquiv_left",
    "ClassicalFPP.SectionFive.exchangePlaneIndexEquiv_right",
    "ClassicalFPP.SectionFive.exchangePlaneLeviLieHom",
    "ClassicalFPP.SectionFive.exchangePlaneLeviLieHom_injective",
    "ClassicalFPP.SectionFive.exchangePlaneLeviLieHom_diagonal",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangePlaneLocalTotal",
    "ClassicalFPP.SectionFive.exchangePlaneComplementTotal",
    "ClassicalFPP.SectionFive.exchangePlaneLocalTotal_add_complement",
    "ClassicalFPP.SectionFive.exchangeTensorCompactAction",
    "ClassicalFPP.SectionFive.exchangePlane_tensor_joint_weight_bound",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.minusculeShiftDegree",
    "ClassicalFPP.SectionFive.minusculeShift_sum",
    "ClassicalFPP.SectionFive.exchangePlane_row_sum",
    "ClassicalFPP.SectionFive.exchangePlane_tensor_signed_shift_degree_bound",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.nonzero_lieModuleHom_to_irreducible_surjective",
    "ClassicalFPP.exists_lieModuleHom_rightInverse_of_surjective",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeIndependent_frobenius_section",
    "ClassicalFPP.SectionFive.exchangeHighest_weight_zero_frobenius_types",
    "ClassicalFPP.SectionFive.exchangeHighest_weight_one_frobenius_types",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeTensorCompactLieAction",
    "ClassicalFPP.SectionFive.exchangeTensorCompactLieAction_toLinearMap",
    "ClassicalFPP.SectionFive.exchangePlanePairedLieHom",
    "ClassicalFPP.SectionFive.exchangePlanePairedLieHom_injective",
    "ClassicalFPP.SectionFive.exchangePlaneLocalLie",
    "ClassicalFPP.SectionFive.exchangePlaneLocalLieEquiv",
    "ClassicalFPP.SectionFive.exchangePlane_complement_commutes",
    "ClassicalFPP.SectionFive.exchangePlaneComplementEnd",
    "ClassicalFPP.SectionFive.exchangePlaneComplementWeightSpace",
    "ClassicalFPP.SectionFive.mem_exchangePlaneComplementWeightSpace",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangePlane_submodule_signed_degree_bound",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangePlane_submodule_small_frobenius_types",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.exists_joint_eigenvector_lift_of_selfAdjoint_quotient",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.diagonalLaurent_lift_restricted_character",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryFullDiagonalCoordinate",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryFullDiagonalCoordinate_point",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHom_lift_full_highest_character",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicFullSharedTensor_residual_action",
    "ClassicalFPP.SectionFive.quaternionicFullSharedTensor_character_residual",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangePlane_complement_weight_of_full_coordinate_weights",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.hermitianLieSubmodule_exists_isCompl",
    "ClassicalFPP.exists_irreducible_lieSubmodule_detected_of_adjoint",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.symplecticCoordinateLieEquiv_adjoint",
    "ClassicalFPP.SectionFive.quaternionicCompactBlockLieHom_adjoint",
    "ClassicalFPP.SectionFive.exchangePlaneLeviLieHom_adjoint",
    "ClassicalFPP.SectionFive.exchangePlanePairedLieHom_adjoint",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangePlaneLocalAdjoint",
    "ClassicalFPP.SectionFive.exchangeTensorCompactLieAction_adjoint",
    "ClassicalFPP.SectionFive.exchangePlaneComplement_exists_irreducible_detected",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exists_symplectic_dominant_highest_vector",
    "ClassicalFPP.SectionFive.exists_exchange_dominant_highest_vector",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicCompactMatrixLieHom",
    "ClassicalFPP.SectionFive.quaternionicCompactMatrixLieHom_apply",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCompactProductEval_comp_restriction",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHom_at_symplectic_product",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicTensor_at_symplectic_point",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryUntwistedTensorMap",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryUntwistedTensorMap_surjective",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryUntwistedTensorMap_product",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicFullSharedTensor_weights_of_inducing_character",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicUntwistedTensorMap_lift_highest_character",
    "ClassicalFPP.SectionFive.quaternionicUntwistedTensorMap_lift_full_weights",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicPairedLineCoordinate",
    "ClassicalFPP.SectionFive.quaternionicPairedLineCoordinate_left",
    "ClassicalFPP.SectionFive.quaternionicPairedLineCoordinate_right",
    "ClassicalFPP.SectionFive.quaternionicPairedLineCoordinate_point",
    "ClassicalFPP.SectionFive.quaternionicPairedLineCoordinate_tangent_left",
    "ClassicalFPP.SectionFive.quaternionicPairedLineCoordinate_tangent_right",
    "ClassicalFPP.SectionFive.quaternionicPairedLineTensor_differential",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinaryCompactPositiveHom_line",
    "ClassicalFPP.SectionFive.exchangePlaneLeviLieHom_line",
    "ClassicalFPP.SectionFive.exchangeCoefficientPairProjection",
    "ClassicalFPP.SectionFive.exchangeCoefficientPairProjection_tprod",
    "ClassicalFPP.SectionFive.exchangeCoefficientPairProjection_highest",
    "ClassicalFPP.SectionFive.exchangeCoefficientPairProjection_comp_ne_zero",
    "ClassicalFPP.SectionFive.exchangeCoefficientPairProjection_factor_action",
    "ClassicalFPP.SectionFive.quaternionicSymmetricTensorFactor_at_symplectic_point",
    "ClassicalFPP.SectionFive.quaternionicUntwistedTensorMap_line_colinear",
    "ClassicalFPP.SectionFive.quaternionicUntwistedTensorMap_line_differential",
    "ClassicalFPP.SectionFive.exchangePlane_exists_independent_frobenius_restriction",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.ExchangePlaneFrobeniusRestriction",
    "ClassicalFPP.SectionFive.originalQuaternionicTensor_exists_detected_local_constituent",
    "ClassicalFPP.SectionFive.originalQuaternionicTensor_exists_detected_local_frobenius",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.ExchangePlaneSubmoduleHighestRow",
    "ClassicalFPP.SectionFive.originalQuaternionicTensor_exists_detected_small_local_type",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicUntwistedTensorMap_lift_complement_weight",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeFirstPlaneTrace",
    "ClassicalFPP.SectionFive.exchangeTraceGradient",
    "ClassicalFPP.SectionFive.exchangeTraceGradient_matrix",
    "ClassicalFPP.SectionFive.exchangeFirstPlaneTrace_casimir",
    "ClassicalFPP.SectionFive.exchangeTraceCoefficient",
    "ClassicalFPP.SectionFive.exchangeTraceCoefficient_tmul",
    "ClassicalFPP.SectionFive.exchangeTraceCoefficient_casimir_difference",
    "ClassicalFPP.SectionFive.exchangeTraceCoefficient_transition",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.symplecticSelfAdjoint_finOne_eq_scalar",
    "ClassicalFPP.SectionFive.symplectic_upper_compact_decomposition",
    "ClassicalFPP.SectionFive.symplecticSelfAdjoint_upper_compact_decomposition",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangePlane",
    "ClassicalFPP.SectionFive.exchangePlaneIndex",
    "ClassicalFPP.SectionFive.exchangePlaneMatrix",
    "ClassicalFPP.SectionFive.exchangeUpperParabolic",
    "ClassicalFPP.SectionFive.exchangeUpperNilradical",
    "ClassicalFPP.SectionFive.exchangeUpperNilradical_le",
    "ClassicalFPP.SectionFive.exchangeUpperSplit",
    "ClassicalFPP.SectionFive.exchangePlaneMatrix_selfAdjoint",
    "ClassicalFPP.SectionFive.exchangePlaneMatrix_noncompact_scalar",
    "ClassicalFPP.SectionFive.exchangeUpperCompactPart",
    "ClassicalFPP.SectionFive.exchangeUpperParabolicPart",
    "ClassicalFPP.SectionFive.exchangeUpperParabolicPart_add_compact",
    "ClassicalFPP.SectionFive.exchangeUpperNilpotentPart",
    "ClassicalFPP.SectionFive.exchangeUpperParabolicPart_eq_split_add_nilpotent",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeParabolicPart_coefficient_action",
    "ClassicalFPP.SectionFive.exchangeCoinducedEvaluatedAction",
    "ClassicalFPP.SectionFive.exchangeCoinducedEvaluatedAction_tmul",
    "ClassicalFPP.SectionFive.exchangeCoinducedEvaluatedAction_formula",
    "ClassicalFPP.SectionFive.exchangeCoinducedEvaluatedAction_transition",
    "ClassicalFPP.SectionFive.exchangeCoinduced_zero_row",
    "ClassicalFPP.SectionFive.exchangeCoinduced_one_row",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeCompactCasimir_of_injective",
    "ClassicalFPP.SectionFive.exchangeHighest_exists_symmetric_injection",
    "ClassicalFPP.SectionFive.exchangeCompactCasimir_symmetric_highest",
    "ClassicalFPP.SectionFive.exchangeHighest_exists_hook_injection",
    "ClassicalFPP.SectionFive.exchangeCompactCasimir_hook_highest",
    "ClassicalFPP.SectionFive.exchangeCompactCasimir_small_highest",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangePlaneSubmoduleHighestRow_casimir",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeOriginalPositiveIndices",
    "ClassicalFPP.SectionFive.exchangeOriginalPositiveMatrices",
    "ClassicalFPP.SectionFive.exchangeOriginalLieHom",
    "ClassicalFPP.SectionFive.exchangeOriginalLieHom_coordinates",
    "ClassicalFPP.SectionFive.exchangeOriginalLieHom_injective",
    "ClassicalFPP.SectionFive.exchangeOriginalSplitParameters",
    "ClassicalFPP.SectionFive.exchangeOriginalLieHom_split",
    "ClassicalFPP.SectionFive.exchangeOriginalLieHom_diagonal",
    "ClassicalFPP.SectionFive.exchangeOriginalLieHom_one",
    "ClassicalFPP.SectionFive.exchangeOriginalLieHom_bracket_split",
    "ClassicalFPP.SectionFive.exchangeOriginalLieHom_common_split_lie_eq_zero",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeOriginalLieHom_mem_common_levi",
    "ClassicalFPP.SectionFive.exchangeOriginalCommonLeviHom",
    "ClassicalFPP.SectionFive.exchangeOriginalLieHom_single_weight",
    "ClassicalFPP.SectionFive.exchangeOriginalLieHom_single_mem_parabolic",
    "ClassicalFPP.SectionFive.exchangeOriginalLieHom_upper_mem_parabolic",
    "ClassicalFPP.SectionFive.exchangeOriginalLieHom_single_mem_radical",
    "ClassicalFPP.SectionFive.exchangeOriginalLieHom_nil_mem_radical",
    "ClassicalFPP.SectionFive.exchangeOriginalUpperParabolicHom",
    "ClassicalFPP.SectionFive.exchangeOriginalUpperParabolicHom_nil_projection",
    "ClassicalFPP.SectionFive.exchangeUpperNilradical_split_lie",
    "ClassicalFPP.SectionFive.exchangeOriginalUpperParabolicHom_nil_character",
    "ClassicalFPP.SectionFive.exchangeOriginalUpperParabolicHom_nil_coefficient",
    "ClassicalFPP.SectionFive.exchangeOriginalRegularOrder_strictAnti",
    "ClassicalFPP.SectionFive.exchangeOriginalLieHom_upper_mem_regular_parabolic",
    "ClassicalFPP.SectionFive.exchangeOriginalRegularParabolicHom",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicDeformation_minus_neighbor",
    "ClassicalFPP.SectionFive.quaternionicDeformation_plus_neighbor",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicCompactLineDefiningLieAction",
    "ClassicalFPP.SectionFive.quaternionicCompactLineDefiningLieAction_cartan",
    "ClassicalFPP.SectionFive.quaternionicCompactLineDefiningLieAction_raising",
    "ClassicalFPP.SectionFive.quaternionicCompactLineEnd_frobenius_types",
    "ClassicalFPP.SectionFive.quaternionicCompactLineEnd_additional_types",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangePlane_submodule_zero_negative_shift_type",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySplitLeviElement",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySplitLeviElement_coordinates",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryFibre_arbitrary_split_action",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricLine_arbitrary_split_action",
    "ClassicalFPP.SectionFive.quaternionicResidualRegularFibreTrace_arbitrary_split",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedSymmetricLine_arbitrary_split_action",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySymmetricCoefficient_arbitrary_split_action",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryLeviParameters_arbitrary_split",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedCoefficient_arbitrary_split_action",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeSignLieEquiv",
    "ClassicalFPP.SectionFive.exchangeSignLieEquiv_val",
    "ClassicalFPP.SectionFive.exchangeSignLieEquiv_mulVec",
    "ClassicalFPP.SectionFive.quaternionicCompactLineEigen_action",
    "ClassicalFPP.SectionFive.exchangeCompactDualRotation_mulVec",
    "ClassicalFPP.SectionFive.quaternionicCompactLineCanonical_action",
    "ClassicalFPP.SectionFive.quaternionicCompactLinePositiveHom",
    "ClassicalFPP.SectionFive.quaternionicCompactBlocks_diagonal",
    "ClassicalFPP.SectionFive.quaternionicCompactLineBlocks_action",
    "ClassicalFPP.SectionFive.quaternionicCompactLine_canonical",
    "ClassicalFPP.SectionFive.quaternionicCompactLineTangent",
    "ClassicalFPP.SectionFive.quaternionicCompactLineTangent_canonical",
    "ClassicalFPP.SectionFive.quaternionicOriginalSplit_canonical",
    "ClassicalFPP.SectionFive.exchangeOriginalCompactTangent",
    "ClassicalFPP.SectionFive.exchangeOriginalCompactTangent_inclusion",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeOriginalCompactAction",
    "ClassicalFPP.SectionFive.exchangeOriginalCompactMap_intertwines",
    "ClassicalFPP.SectionFive.exchangeOriginalCompactMap_comp_intertwines",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinarySplitCartanParameter_val",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySplitParabolicElement",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySplitParabolicElement_val",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySplitParabolicElement_projection",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHalfDensity_arbitrary_split",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandardParameters_arbitrary_split",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinarySplitFibre_action",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandardEvaluation_split",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHalfDensity_exchange",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeOriginalUnsignedCompactTangent",
    "ClassicalFPP.SectionFive.exchangeOriginalQuarterTurnPoint",
    "ClassicalFPP.SectionFive.exchangeOriginalQuarterTurn_conjugate_tangent",
    "ClassicalFPP.SectionFive.exchangeOriginalUnsignedCompactAction",
    "ClassicalFPP.SectionFive.exchangeOriginalQuarterTurn",
    "ClassicalFPP.SectionFive.exchangeOriginalQuarterTurn_action",
    "ClassicalFPP.SectionFive.exchangeOriginalCompactMap_untwisted",
    "ClassicalFPP.SectionFive.exchangeOriginalQuarterTurn_tensor",
    "ClassicalFPP.SectionFive.exchangeOriginalUnsignedCompactTangent_tensor_tmul",
    "ClassicalFPP.SectionFive.exchangeOriginalQuarterTurn_tensor_action",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedFibre_adjacent_split",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedFibre_first_end",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandardMap_exists_detecting_neighbor",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicEndOriginalHalfDensity_split",
    "ClassicalFPP.SectionFive.quaternionicEndOriginalNormalizedFibre_split",
    "ClassicalFPP.SectionFive.quaternionicEndOriginalStandardEvaluation_split",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryCharacter_radical_zero",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedProjection_radical_zero",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedFibre_radical_zero",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryNormalizedEvaluation_radical_zero",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeOriginalParabolicNormalizationEquiv",
    "ClassicalFPP.SectionFive.exchangeOriginalNormalizedParabolicHom",
    "ClassicalFPP.SectionFive.exchangeOriginalNormalizedParabolicHom_val",
    "ClassicalFPP.SectionFive.exchangeOriginalNormalizedParabolicHom_split",
    "ClassicalFPP.SectionFive.exchangeOriginalNormalizedInducingAction",
    "ClassicalFPP.SectionFive.exchangeOriginalNormalizedInducingAction_split",
    "ClassicalFPP.SectionFive.exchangeOriginalNormalizedInducingAction_nil",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeOriginalRestrictedStandardAction",
    "ClassicalFPP.SectionFive.exchangeOriginalRestrictedStandardAction_compact",
    "ClassicalFPP.SectionFive.exchangeOriginalEvaluation_parabolic",
    "ClassicalFPP.SectionFive.exchangeOriginalToLocalCoinduction",
    "ClassicalFPP.SectionFive.exchangeOriginalToLocalCoinduction_evaluation",
    "ClassicalFPP.SectionFive.exchangeOriginalToLocalCoinduction_evaluation_comp",
    "ClassicalFPP.SectionFive.exchangeOriginalToLocalCoinduction_action",
    "ClassicalFPP.SectionFive.exchangeOriginalEvaluatedAction",
    "ClassicalFPP.SectionFive.exchangeOriginalToLocalCoinduction_evaluated_action",
    "ClassicalFPP.SectionFive.exchangeOriginalToLocalCoinduction_compact",
    "ClassicalFPP.SectionFive.exchangeOriginalEvaluatedAction_transition",
    "ClassicalFPP.SectionFive.exchangeOriginalEvaluatedAction_zero_highest",
    "ClassicalFPP.SectionFive.exchangeOriginalEvaluatedAction_one_highest",
    "ClassicalFPP.SectionFive.exchangeOriginalEvaluatedAction_zero_row",
    "ClassicalFPP.SectionFive.exchangeOriginalEvaluatedAction_one_row",
    "ClassicalFPP.SectionFive.exchangeOriginalCompactConstituent_transition",
    "ClassicalFPP.SectionFive.exchangeOriginalCompactConstituent_zero_row",
    "ClassicalFPP.SectionFive.exchangeOriginalCompactConstituent_one_row",
    "ClassicalFPP.SectionFive.exchangeOriginalUntwistedConstituent_compact",
    "ClassicalFPP.SectionFive.exchangeOriginalUntwistedConstituent_transition",
    "ClassicalFPP.SectionFive.exchangeOriginalUntwistedFrobenius_evaluation",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandardModule_exists_compactEquiv",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.normalizedStandardParametersAt_differential",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.normalizedStandardEvaluation_action_sub",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeAmbientPositiveEmbedding",
    "ClassicalFPP.SectionFive.ExchangeAmbientComplement",
    "ClassicalFPP.SectionFive.exchangeAmbientPositiveEquiv",
    "ClassicalFPP.SectionFive.exchangeAmbientBlocks",
    "ClassicalFPP.SectionFive.exchangeAmbientRankTwoHom",
    "ClassicalFPP.SectionFive.exchangeAmbientRankTwoHom_coordinates",
    "ClassicalFPP.SectionFive.exchangeAmbientRankTwoHom_injective",
    "ClassicalFPP.SectionFive.exchangeAmbientRankTwoHom_bracket_split",
    "ClassicalFPP.SectionFive.exchangeAmbientRankTwoHom_split",
    "ClassicalFPP.SectionFive.exchangeAmbientRankTwoHom_parabolic",
    "ClassicalFPP.SectionFive.exchangeAmbientRankTwoHom_radical",
    "ClassicalFPP.SectionFive.exchangeAmbientLieHom",
    "ClassicalFPP.SectionFive.exchangeAmbientCompactTangent",
    "ClassicalFPP.SectionFive.exchangeAmbientCompactTangent_inclusion",
    "ClassicalFPP.SectionFive.exchangeAmbientCompactAction",
    "ClassicalFPP.SectionFive.exchangeAmbientCompactMap_intertwines",
    "ClassicalFPP.SectionFive.exchangeAmbientSplitParameters",
    "ClassicalFPP.SectionFive.exchangeAmbientSplitParameters_apply",
    "ClassicalFPP.SectionFive.exchangeAmbientSplitParameters_outside",
    "ClassicalFPP.SectionFive.exchangeAmbientLieHom_split",
    "ClassicalFPP.SectionFive.exchangeAmbientLieHom_upper_mem_parabolic",
    "ClassicalFPP.SectionFive.exchangeAmbientLieHom_nil_mem_radical",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicFirstEndIndices",
    "ClassicalFPP.SectionFive.quaternionicFirstEndBlocks",
    "ClassicalFPP.SectionFive.quaternionicFirstEndLieHom",
    "ClassicalFPP.SectionFive.quaternionicFirstEndLieHom_coordinates",
    "ClassicalFPP.SectionFive.quaternionicFirstEndLieHom_injective",
    "ClassicalFPP.SectionFive.quaternionicFirstEndLieHom_bracket_split",
    "ClassicalFPP.SectionFive.quaternionicFirstEndLieHom_parabolic",
    "ClassicalFPP.SectionFive.quaternionicFirstEndLieHom_radical",
    "ClassicalFPP.SectionFive.quaternionicFirstEndLieHom_split",
    "ClassicalFPP.SectionFive.quaternionicFirstEndNegativeIndices",
    "ClassicalFPP.SectionFive.quaternionicFirstEndPositiveIndices",
    "ClassicalFPP.SectionFive.quaternionicFirstEndPositiveIndices_residual",
    "ClassicalFPP.SectionFive.quaternionicFirstEndNegativeIndices_first",
    "ClassicalFPP.SectionFive.quaternionicFirstEndPositiveIndices_first",
    "ClassicalFPP.SectionFive.quaternionicFirstEndPositiveIndices_complement",
    "ClassicalFPP.SectionFive.quaternionicFirstEndNegativeIndices_complement",
    "ClassicalFPP.SectionFive.quaternionicFirstEndOriginalIndices",
    "ClassicalFPP.SectionFive.quaternionicFirstEndCanonicalFrame_extension",
    "ClassicalFPP.SectionFive.quaternionicFirstEndCanonicalFrame_restriction",
    "ClassicalFPP.SectionFive.quaternionicFirstEndPositiveCompactHom",
    "ClassicalFPP.SectionFive.quaternionicFirstEndNegativeCompactHom",
    "ClassicalFPP.SectionFive.quaternionicFirstEndCompactTangent",
    "ClassicalFPP.SectionFive.quaternionicFirstEndCompactTangent_matrix",
    "ClassicalFPP.SectionFive.quaternionicFirstEndCompactTangent_inclusion",
    "ClassicalFPP.SectionFive.quaternionicFirstEndCompactMap_intertwines",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryHom_full_weight_vector",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.originalQuaternionicTotalCartan",
    "ClassicalFPP.SectionFive.originalQuaternionicRowWeight_total",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.originalQuaternionicCompactType_total_weight_parity",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.exists_normalizedStandardAffineCompactFamily",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.QuaternionicOrdinaryChamber",
    "ClassicalFPP.SectionFive.quaternionicIdentityChamber",
    "ClassicalFPP.SectionFive.quaternionicChamberDegrees",
    "ClassicalFPP.SectionFive.quaternionicChamberExponents",
    "ClassicalFPP.SectionFive.quaternionicChamberGrading",
    "ClassicalFPP.SectionFive.quaternionicChamberStandardModule",
    "ClassicalFPP.SectionFive.quaternionicChamberFibreCoordinates",
    "ClassicalFPP.SectionFive.quaternionicChamberEvaluation",
    "ClassicalFPP.SectionFive.quaternionicChamberStandardFamily",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicExchangeChamber",
    "ClassicalFPP.SectionFive.quaternionicFirstEndChamber",
    "ClassicalFPP.SectionFive.quaternionicFirstEndInclusion",
    "ClassicalFPP.SectionFive.quaternionicChamberCoefficientRestriction",
    "ClassicalFPP.SectionFive.quaternionicChamberRestrictionOperator",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.symplecticCoordinateLieReindex",
    "ClassicalFPP.symplecticCoordinateLieReindex_apply",
    "ClassicalFPP.symplecticCoordinateLieReindex_diagonal",
    "ClassicalFPP.symplecticCoordinateLieReindex_axisCoroot",
    "ClassicalFPP.killingForm_symplecticDiagonal_finite",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeNormalizedSymmetricCoefficient",
    "ClassicalFPP.SectionFive.exchangeNormalizedSymmetricCoefficient_split_action",
    "ClassicalFPP.SectionFive.exchangeNormalizedSymmetricCoefficient_nilpotent_action",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.OrdinaryKnappSteinOppositePairing",
    "ClassicalFPP.SectionFive.OrdinaryKnappSteinCoarseStage",
    "ClassicalFPP.SectionFive.quaternionicOppositeChamber",
    "ClassicalFPP.SectionFive.QuaternionicOrdinaryCoarseStage",
    "ClassicalFPP.SectionFive.quaternionicCoarseZeroInduction",
    "ClassicalFPP.SectionFive.QuaternionicOrdinaryOppositePairing",
    "ClassicalFPP.SectionFive.QuaternionicPositiveLanglandsInput",
    "ClassicalFPP.SectionFive.QuaternionicAssociatedOrdinaryInput",
    "ClassicalFPP.SectionFive.QuaternionicKnappSteinRankOneLocality",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicEndPairedLineCorrection",
    "ClassicalFPP.SectionFive.quaternionicEndDefiningLowering",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangePlanePerm_cases",
    "ClassicalFPP.SectionFive.exchangePlaneReorder",
    "ClassicalFPP.SectionFive.exchangePlaneReorder_lie",
    "ClassicalFPP.SectionFive.exchangePlaneReorder_trace",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeReverseHighest",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeJointLowestLine",
    "ClassicalFPP.SectionFive.exchangeFrobeniusScalar",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeReverseFibre",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeCasimirOfAction",
    "ClassicalFPP.SectionFive.exchangeCasimir_reorder",
    "ClassicalFPP.SectionFive.exchangeReorderTensor",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeAmbientNormalizedParabolicHom",
    "ClassicalFPP.SectionFive.exchangeAmbientNormalizedParabolicHom_val",
    "ClassicalFPP.SectionFive.exchangeAmbientNormalizedParabolicHom_split",
    "ClassicalFPP.SectionFive.exchangeAmbientNormalizedInducingAction",
    "ClassicalFPP.SectionFive.exchangeAmbientNormalizedInducingAction_adjacent_split",
    "ClassicalFPP.SectionFive.exchangeAmbientNormalizedInducingAction_nil",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicFirstEndNormalizedParabolicHom",
    "ClassicalFPP.SectionFive.quaternionicFirstEndNormalizedParabolicHom_val",
    "ClassicalFPP.SectionFive.quaternionicFirstEndNormalizedParabolicHom_split",
    "ClassicalFPP.SectionFive.quaternionicFirstEndNormalizedInducingAction",
    "ClassicalFPP.SectionFive.quaternionicFirstEndNormalizedInducingAction_split",
    "ClassicalFPP.SectionFive.quaternionicFirstEndNormalizedInducingAction_radical",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.selectedQuotient_rationalSigns",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicCompactPair_real_points",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.preservesCompactCoaction",
    "ClassicalFPP.SectionFive.SelectedCompactFamily",
    "ClassicalFPP.SectionFive.quaternionicSelectedDeformation_signs",
    "ClassicalFPP.SectionFive.QuaternionicSelectedFamily",
    "ClassicalFPP.SectionFive.QuaternionicSelectedDeformation",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicSelectedFamily_rationalSigns",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exists_compactEvaluationHaarForm",
    "ClassicalFPP.SectionFive.quaternionicMovingBlockTrace_star_real",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandardParameters_differential",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.standardMovingDifferential",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.standardMovingDifferential_apply",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.standardParametersAt_differential",
    "ClassicalFPP.SectionFive.QuaternionicDeformationParameters.standardEvaluation_action_sub",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandardModule_compactHom_finite",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeAmbientRestrictedStandardAction",
    "ClassicalFPP.SectionFive.exchangeAmbientEvaluation_parabolic",
    "ClassicalFPP.SectionFive.exchangeAmbientToLocalCoinduction",
    "ClassicalFPP.SectionFive.exchangeAmbientToLocalCoinduction_evaluation",
    "ClassicalFPP.SectionFive.exchangeAmbientToLocalCoinduction_action",
    "ClassicalFPP.SectionFive.exchangeAmbientEvaluatedAction",
    "ClassicalFPP.SectionFive.exchangeAmbientToLocalCoinduction_evaluated_action",
    "ClassicalFPP.SectionFive.exchangeAmbientEvaluatedAction_transition",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicFirstEndCompactBracket_exists",
    "ClassicalFPP.SectionFive.quaternionicFirstEndSplit_eigenvalue_polynomial",
    "ClassicalFPP.SectionFive.quaternionicFirstEndSplit_squared_eigenvalue",
    "ClassicalFPP.SectionFive.quaternionicFirstEndSplit_squared_eigenspaces",
    "ClassicalFPP.SectionFive.quaternionicFirstEndSplit_adjoint_polynomial",
    "ClassicalFPP.SectionFive.quaternionicFirstEndSplit_real_noncompact_components",
    "ClassicalFPP.SectionFive.quaternionicFirstEnd_real_noncompact_decomposition",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicFirstEndRestrictedStandardAction",
    "ClassicalFPP.SectionFive.quaternionicFirstEndEvaluation_parabolic",
    "ClassicalFPP.SectionFive.quaternionicFirstEndToCoinduction",
    "ClassicalFPP.SectionFive.quaternionicFirstEndToCoinduction_evaluation",
    "ClassicalFPP.SectionFive.quaternionicFirstEndToCoinduction_action",
    "ClassicalFPP.SectionFive.quaternionicFirstEndEvaluation_spectral_relation",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeAmbientOriginalMap_transition",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryEvaluatedNoncompactAction",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryEvaluatedNoncompactAction_sub",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandardMap_exists_action_detection",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicFirstEndToCoinduction_compact",
    "ClassicalFPP.SectionFive.quaternionicFirstEndEvaluation_compact_correction",
    "ClassicalFPP.SectionFive.quaternionicFirstEndEvaluation_exists_real_compact_correction",
    "ClassicalFPP.SectionFive.quaternionicFirstEndEvaluation_real_noncompact_decomposition",
    "ClassicalFPP.SectionFive.quaternionicEndOriginalNormalizedFibre_radical",
    "ClassicalFPP.SectionFive.quaternionicEndOriginalStandardEvaluation_radical",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryMovingActionTensor",
    "ClassicalFPP.SectionFive.movingActionTensor_evaluation",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryMovingAction_exists_detecting_neighbor",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandard_exists_compactReference",
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandard_exists_symmetricCompactFamily",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandard_exists_real_detecting_coefficient",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualOrdinaryStandard_exists_detecting_symmetric_family",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.identity_colinear_of_coaction_eq",
    "ClassicalFPP.SectionFive.parameterIso_of_coefficientShift",
    "ClassicalFPP.SectionFive.compactImageDimension",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.coinduced_intertwiner_eq_of_counit",
    "ClassicalFPP.SectionFive.dominantRow_eq_zero_or_single_of_sum",
    "ClassicalFPP.SectionFive.symplecticRankOne_symmetricPowerEquiv",
    "ClassicalFPP.SectionFive.lineIntertwiner_nonzero_on_first_vector",
    "ClassicalFPP.SectionFive.quaternionicEnd_scalar_smul_eq_zero",
    "ClassicalFPP.SectionFive.quaternionicEnd_residual_difference",
    "ClassicalFPP.SectionFive.quaternionicEnd_first_difference",
    "ClassicalFPP.SectionFive.surjective_of_stable_range_of_irreducible",
    "ClassicalFPP.SectionFive.tensorEvaluation_map_left",
    "ClassicalFPP.SectionFive.tensorEvaluation_map_right",
    "ClassicalFPP.SectionFive.symplecticDefiningHom_evaluation_left",
    "ClassicalFPP.SectionFive.symplecticDefiningHom_evaluation_right",
    "ClassicalFPP.SectionFive.splitAdjointEigenvector_entry_eq_zero",
    "ClassicalFPP.SectionFive.nonnegativeAdjoint_mem_iff_splitParabolicMatrix",
    "ClassicalFPP.SectionFive.hom_inv_id_of_restriction",
    "ClassicalFPP.SectionFive.coordinateLieRestriction_map_injective",
    "ClassicalFPP.SectionFive.normalizedEvaluation_reciprocity",
    "ClassicalFPP.SectionFive.trace_eq_of_linearEquiv_intertwines",
    "ClassicalFPP.SectionFive.normalizedFibre_action_eq",
    "ClassicalFPP.SectionFive.corestricted_evaluation_colinear",
    "ClassicalFPP.SectionFive.normalizedEvaluation_lift_after_restriction",
    "ClassicalFPP.SectionFive.normalizedInduction_endomorphism_eq_id",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinary_exists_coarse_character",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.rationalMultiplicity_injective_of_regular_gallery",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinary_exists_inner_induction",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicOrdinary_exists_relative_stage",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicChamber_positive_induction_in_stages",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.inverseCoordinateRestrictionIso",
    "ClassicalFPP.SectionFive.coordinateRestriction_lift_iso",
    "ClassicalFPP.SectionFive.coordinateRestriction_irreducible",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.add_cartan_degrees",
    "ClassicalFPP.SectionFive.minuscule_total_spectral_bounds",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.tensorEquivariance_comp_congr",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.normalizedCoordinateRestriction_iso",
    "ClassicalFPP.SectionFive.coarseStage_zero_iso",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeTraceCoefficient_eigen",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeLowestCoefficient_lift",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.exchangeReturnCoefficient",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.CoarseZeroTransport",
    "ClassicalFPP.SectionFive.coarseStage_zero_transport",
    "ClassicalFPP.SectionFive.quaternionicCoarseZeroTransport",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.coordinateTransportLinear",
    "ClassicalFPP.SectionFive.coordinateTransportLinear_colinear",
    "ClassicalFPP.SectionFive.coordinateTransportLinear_projector",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.coarseZeroTransport_composite",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.normalizedEvaluation_compact_injective",
    "ClassicalFPP.SectionFive.stagedEvaluation_colinear",
    "ClassicalFPP.SectionFive.stagedEvaluation_projector",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicChamber_transport_composite",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicCoarseZeroTransport_evaluation",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.CompactEvaluationDetermines",
    "ClassicalFPP.SectionFive.quaternionicCoarseZeroEvaluation_determines",
    "ClassicalFPP.SectionFive.quaternionicChamberEvaluation_determines",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.compactEvaluation_intertwines_projectors",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicChamber_positive_summands",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualSelectedFamily_of_chamberInjectivity",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicChamber_detecting_injective",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionicResidualSelectedFamily",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionic_proposition53_first_level",
)

SUPPORTING["5.3"] += (
    "ClassicalFPP.SectionFive.quaternionic_proposition53_deformation",
)
