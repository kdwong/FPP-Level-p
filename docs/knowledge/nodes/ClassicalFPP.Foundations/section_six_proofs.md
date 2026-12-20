---
id: classical_fpp.section_six_proofs
title: Orthogonal contents, residual compact rows and exterior operations in Section 6
kind: theorem
status: proved
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.symplectic_spectral_gap
- classical_fpp.section_five_proofs
- classical_fpp.lorentz_root_space
source:
  spans:
  - artifact: classical-fpp-revised
    locator: Section 6, supporting content, compact-row, exterior and numerical deformation assertions
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionSixOriginalLeviRepresentation
  - ClassicalFPP.SectionSixOriginalLeviProduct
  - ClassicalFPP.SectionSixOriginalLeviComplexification
  - ClassicalFPP.SectionSixUnitaryDefiningPair
  - ClassicalFPP.SectionSixUnitaryDefiningComodule
  - ClassicalFPP.SectionSixCanonicalInducingCoefficient
  - ClassicalFPP.SectionSixBorelCharacterCovariance
  - ClassicalFPP.SectionSixBorelCharacterTangent
  - ClassicalFPP.SectionSixBorelCompactWeights
  - ClassicalFPP.SectionSixBorelCompactCharacter
  - ClassicalFPP.SectionSixNormalizedBorelCharacter
  - ClassicalFPP.SectionSixInducingCompactExponents
  - ClassicalFPP.SectionSixGenuineInducingDescent
  - ClassicalFPP.SectionSixOriginalUnitarySpinCover
  - ClassicalFPP.SectionSixRealSpinLift
  - ClassicalFPP.SectionSixUnitaryCliffordReality
  - ClassicalFPP.SectionSixSpinVacuumTopDuality
  - ClassicalFPP.SectionSixSpinLiftCoordinates
  - ClassicalFPP.SectionSixPolarizedRealStructure
  - ClassicalFPP.SectionSixCliffordRealDescent
  - ClassicalFPP.SectionSixCliffordRealStructure
  - ClassicalFPP.SectionSixComplexSpinLift
  - ClassicalFPP.SectionSixCliffordLiftNorm
  - ClassicalFPP.SectionSixCliffordUnitaryLift
  - ClassicalFPP.SectionSixSpinCompactCharacter
  - ClassicalFPP.SectionSixSpinSplitCharacter
  - ClassicalFPP.SectionSixSpinHalfDeterminant
  - ClassicalFPP.SectionSixSpinChevalleyPairing
  - ClassicalFPP.SectionSixSpinUnitaryExterior
  - ClassicalFPP.SectionSixSpinUnitaryPullback
  - ClassicalFPP.SectionSixRealSpinPolarization
  - ClassicalFPP.SectionSixSpinVacuum
  - ClassicalFPP.SectionSixOriginalCoefficientApplication
  - ClassicalFPP.SectionSixOriginalCoefficientCharacters
  - ClassicalFPP.SectionSix
  - ClassicalFPP.SectionSixContents
  - ClassicalFPP.SectionSixLattice
  - ClassicalFPP.SectionSixProjection
  - ClassicalFPP.SectionSixTransfer
  - ClassicalFPP.SectionSixRootGeometry
  - ClassicalFPP.SectionSixMatrixWeights
  - ClassicalFPP.SectionSixCompactCoordinates
  - ClassicalFPP.SectionSixCompactRoots
  - ClassicalFPP.SectionSixCompactRho
  - ClassicalFPP.SectionSixCompactRootCoordinates
  - ClassicalFPP.SectionSixCompactDiagonals
  - ClassicalFPP.SectionSixStandardCompactCartan
  - ClassicalFPP.SectionSixStandardCompactCoordinates
  - ClassicalFPP.SectionSixStandardCompactRoots
  - ClassicalFPP.SectionSixComplexRootSums
  - ClassicalFPP.SectionSixComplexPositiveRows
  - ClassicalFPP.SectionSixOriginalCompactRho
  - ClassicalFPP.SectionSixStandardCompactPositive
  - ClassicalFPP.SectionSixOriginalCompactSites
  - ClassicalFPP.SectionSixCompactCentralizerSupport
  - ClassicalFPP.SectionSixCompactCentralizerAbelian
  - ClassicalFPP.SectionSixOriginalFullCartan
  - ClassicalFPP.SectionSixFullCartanMatrixCoordinates
  - ClassicalFPP.SectionSixOriginalFullCoordinates
  - ClassicalFPP.SectionSixOriginalFullBasis
  - ClassicalFPP.SectionSixOriginalRootRestriction
  - ClassicalFPP.SectionSixFullRootDifferences
  - ClassicalFPP.SectionSixNonOddFullRoots
  - ClassicalFPP.SectionSixOddPairing
  - ClassicalFPP.SectionSixOddFullRoots
  - ClassicalFPP.SectionSixOriginalFullRoots
  - ClassicalFPP.SectionSixNonnegativePositiveRows
  - ClassicalFPP.SectionSixSignedRootCoordinates
  - ClassicalFPP.SectionSixOriginalFullRho
  - ClassicalFPP.SectionSixRealCompactCartan
  - ClassicalFPP.SectionSixRealWeightCoordinates
  - ClassicalFPP.SectionSixOriginalWeightComparison
  - ClassicalFPP.SectionSixComplexReflections
  - ClassicalFPP.SectionSixComplexCoroots
  - ClassicalFPP.SectionSixComplexInvariantGram
  - ClassicalFPP.SectionSixOriginalInvariantGram
  - ClassicalFPP.SectionSixOriginalCoordinateMetric
  - ClassicalFPP.SectionSixOriginalRootCoordinates
  - ClassicalFPP.SectionSixCoordinateProjectionTransfer
  - ClassicalFPP.SectionSixOriginalPositiveRoots
  - ClassicalFPP.SectionSixRestrictedRootSets
  - ClassicalFPP.SectionSixRestrictedPositiveRoots
  - ClassicalFPP.SectionSixSignedCoordinateProjection
  - ClassicalFPP.SectionSixCompactOrderRho
  - ClassicalFPP.SectionSixOriginalCompactOrderRho
  - ClassicalFPP.SectionSixSignedWeightCoordinates
  - ClassicalFPP.SectionSixOriginalCoordinateRho
  - ClassicalFPP.SectionSixSignedSiteProjection
  - ClassicalFPP.SectionSixOriginalShortLongContents
  - ClassicalFPP.SectionSixTypeDLastSign
  - ClassicalFPP.SectionSixLongMetricComparison
  - ClassicalFPP.SectionSixTypeDSiteProjection
  - ClassicalFPP.SectionSixOriginalEvenEvenContents
  - ClassicalFPP.SectionSixOriginalContentFormula
  - ClassicalFPP.SectionSixNoncompactRectangle
  - ClassicalFPP.SectionSixRectangleTrace
  - ClassicalFPP.SectionSixBottomLayerTrace
  - ClassicalFPP.SectionSixOriginalNilradicalTrace
  - ClassicalFPP.SectionSixPlaneShiftCounts
  - ClassicalFPP.SectionSixOriginalPositiveIntervalShift
  - ClassicalFPP.SectionSixUnitaryNilradicalTrace
  - ClassicalFPP.SectionSixUnitaryPlaneShifts
  - ClassicalFPP.SectionSixUnitaryNilradical
  - ClassicalFPP.SectionSixOriginalUnitaryInducingComparison
  - ClassicalFPP.SectionSixOriginalInducingCoordinates
  - ClassicalFPP.SectionSixSplitRho
  - ClassicalFPP.SectionSixUnitarySplitTorus
  - ClassicalFPP.SectionSixSplitCharacters
  - ClassicalFPP.SectionSixOriginalSplitLevi
  - ClassicalFPP.SectionSixOriginalUnitarySplitLevi
  - ClassicalFPP.SectionSixUnitaryGroupTopology
  - ClassicalFPP.SectionSixBlockGroupTopology
  - ClassicalFPP.SectionSixSignatureGroupTopology
  - ClassicalFPP.SectionSixCompactUnitaryPaths
  - ClassicalFPP.SectionSixUnitaryPolar
  - ClassicalFPP.SectionSixPositiveUnitaryPaths
  - ClassicalFPP.SectionSixIndefiniteUnitaryPaths
  - ClassicalFPP.SectionSixSignatureUnitaryConnected
  - ClassicalFPP.SectionSixUnitaryRealForm
  - ClassicalFPP.SectionSixUnitaryComplexification
  - ClassicalFPP.SectionSixOriginalUnitaryAction
  - ClassicalFPP.SectionSixOriginalUnitaryRealAction
  - ClassicalFPP.SectionSixCompactUnitaryCoordinates
  - ClassicalFPP.SectionSixCompactUnitaryDefining
  - ClassicalFPP.SectionSixCompactUnitaryRealPoints
  - ClassicalFPP.SectionSixCompactUnitaryPair
  - ClassicalFPP.SectionSixCompactUnitaryPointImage
  - ClassicalFPP.SectionSixCoordinateReflections
  - ClassicalFPP.SectionSixCoordinateCoroots
  - ClassicalFPP.SectionSixInvariantMetric
  - ClassicalFPP.SectionSixMetricProjection
  - ClassicalFPP.SectionSixRankTwoMetric
  - ClassicalFPP.SectionSixInvariantCartanProjection
  - ClassicalFPP.SectionSixActualMetricProjection
  - ClassicalFPP.SectionSixInvariantContents
  - ClassicalFPP.SectionSixRootChambers
  - ClassicalFPP.SectionSixMatrixRho
  - ClassicalFPP.SectionSixRootProjection
  - ClassicalFPP.SectionSixUnitaryCentralizer
  - ClassicalFPP.SectionSixWeightedUnitary
  - ClassicalFPP.SectionSixUnitaryBlocks
  - ClassicalFPP.SectionSixUnitaryGroups
  - ClassicalFPP.SectionSixUnitaryGroupBlocks
  - ClassicalFPP.SectionSixRealificationDeterminant
  - ClassicalFPP.SectionSixZeroRotation
  - ClassicalFPP.SectionSixZeroCentralizer
  - ClassicalFPP.SectionSixFullCentralizer
  - ClassicalFPP.SectionSixSpecialCentralizer
  - ClassicalFPP.SectionSixRotationLevels
  - ClassicalFPP.SectionSixSignatureLevels
  - ClassicalFPP.SectionSixCentralizerReindex
  - ClassicalFPP.SectionSixSignatureCentralizer
  - ClassicalFPP.SectionSixDegenerateChambers
  - ClassicalFPP.SectionSixResidual
  - ClassicalFPP.SectionSixSites
  - ClassicalFPP.SectionSixOriginalContents
  - ClassicalFPP.SectionSixPairing
  - ClassicalFPP.SectionSixUnmatched
  - ClassicalFPP.SectionSixNilradical
  - ClassicalFPP.SectionSixPairedBasis
  - ClassicalFPP.SectionSixMatrixCongruence
  - ClassicalFPP.SectionSixOrthogonalBasis
  - ClassicalFPP.SectionSixCompactGrading
  - ClassicalFPP.SectionSixMatrixParts
  - ClassicalFPP.SectionSixComplexification
  - ClassicalFPP.SectionSixSignatureCoordinates
  - ClassicalFPP.SectionSixCutoffShift
  - ClassicalFPP.SectionSixPositiveRoots
  - ClassicalFPP.SectionSixResidualTrace
  - ClassicalFPP.SectionSixShift
  - ClassicalFPP.SectionSixCoordinates
  - ClassicalFPP.SectionSixBlocks
  - ClassicalFPP.SectionSixAxisCharacters
  - ClassicalFPP.SectionSixAxisExterior
  - ClassicalFPP.SectionSixHodge
  - ClassicalFPP.SectionSixExtremalRestriction
  - ClassicalFPP.SectionSixLeviRestriction
  - ClassicalFPP.SectionSixOrthogonalRestriction
  - ClassicalFPP.SectionSixResidualRestriction
  - ClassicalFPP.SectionSixResidualCoordinates
  - ClassicalFPP.SectionSixResidualRoots
  - ClassicalFPP.SectionSixResidualHighest
  - ClassicalFPP.SectionSixHighestEmbedding
  - ClassicalFPP.SectionSixOrderedPairing
  - ClassicalFPP.SectionSixExterior
  - ClassicalFPP.SectionSixSphere
  - ClassicalFPP.SectionSixDeformation
  - ClassicalFPP.SectionSixGap
  declarations:
  - ClassicalFPP.SectionSix.signatureOriginalLeviProductModule
  - ClassicalFPP.SectionSix.signatureOriginalLeviProductPair
  - ClassicalFPP.SectionSix.signatureOriginalLeviProductEquiv
  - ClassicalFPP.SectionSix.signatureUnitaryProductComplexificationEquiv
  - ClassicalFPP.SectionSix.signatureOriginalLeviComplexificationEquiv
  - ClassicalFPP.SectionSix.signatureOriginalLeviProductModule_irreducible
  - ClassicalFPP.SectionSix.signatureOriginalLeviProductModule_action
  - ClassicalFPP.SectionSix.signatureUnitaryProductComplexificationEquiv_tmul
  - ClassicalFPP.SectionSix.signatureCentralizerOriginalLeviComplexification_bijective
  - ClassicalFPP.SectionSix.signatureCentralizerOriginalLeviComplexification_ambient
  - ClassicalFPP.SectionSix.signatureCentralizerRealInclusion_injective
  - ClassicalFPP.SectionSix.unitaryCoordinateDeterminantCharacter
  - ClassicalFPP.SectionSix.unitaryCoordinateDefiningPairModule
  - ClassicalFPP.SectionSix.unitaryCoordinateDeterminantCharacter_point
  - ClassicalFPP.SectionSix.unitaryCoordinateDeterminantCharacter_differential
  - ClassicalFPP.SectionSix.unitaryCoordinateDefiningPairModule_action
  - ClassicalFPP.SectionSix.unitaryCoordinateDefiningRepresentation_tangent
  - ClassicalFPP.SectionSix.unitaryCoordinateDefiningRepresentation_point
  - ClassicalFPP.SectionSix.unitaryCoordinateDefiningRepresentation_coefficients
  - ClassicalFPP.SectionSix.unitaryCoordinateMatrix_counit
  - ClassicalFPP.SectionSix.unitaryCoordinateMatrix_comul
  - ClassicalFPP.SectionSix.unitaryCoordinate_pointsSeparate
  - ClassicalFPP.SectionSix.signaturePositiveLevel_full_coefficient_comparison
  - ClassicalFPP.SectionSix.unitaryBorelInducingPairCharacter
  - ClassicalFPP.SectionSix.unitaryBorelCompactCharacter
  - ClassicalFPP.SectionSix.unitaryNormalizedBorelDifferential
  - ClassicalFPP.SectionSix.exists_unitary_full_inducing_coefficient
  - ClassicalFPP.SectionSix.unitaryNormalizedBorelDifferential_rational
  - ClassicalFPP.SectionSix.unitaryNormalizedBorelDifferential_point
  - ClassicalFPP.SectionSix.unitarySplitBorelDiagonal_point
  - ClassicalFPP.SectionSix.unitarySplitBorelMatrix_point
  - ClassicalFPP.SectionSix.unitaryBorel_original_adjoint_point
  - ClassicalFPP.SectionSix.unitaryBorelCompactCharacter_normalized_tangent
  - ClassicalFPP.SectionSix.unitaryBorelCompactTangent_reflection
  - ClassicalFPP.SectionSix.unitaryInducingCartanGroupLike_tangent
  - ClassicalFPP.SectionSix.unitaryBorelCompactCharacter_tangent
  - ClassicalFPP.SectionSix.unitaryNormalizedInducing_compact_sum
  - ClassicalFPP.SectionSix.unitaryCompactExponents_pair
  - ClassicalFPP.SectionSix.unitaryInducingCoefficient_pair
  - ClassicalFPP.SectionSix.unitarySplitRho_reflection
  - ClassicalFPP.SectionSix.unitarySplitExponent_reflection
  - ClassicalFPP.SectionSix.unitaryBorelCompactCharacter_point
  - ClassicalFPP.SectionSix.unitaryBorelCompactPointMatrix_diagonal
  - ClassicalFPP.SectionSix.unitaryNormalizedBorelDifferential_apply
  - ClassicalFPP.SectionSix.unitarySplitBorelMatrix_bracket_diagonal
  - ClassicalFPP.SectionSix.unitarySplitLeviMatrix_offBlock
  - ClassicalFPP.SectionSix.exists_unitary_inducing_compact_exponents
  - ClassicalFPP.SectionSix.unitaryLeviContent_integral_of_unmatched
  - ClassicalFPP.SectionSix.unitaryTwiceLeviContent_cast
  - ClassicalFPP.SectionSix.exists_unique_genuine_inducing_character_descent
  - ClassicalFPP.SectionSix.unitarySpinInducingProjection_surjective
  - ClassicalFPP.SectionSix.originalUnitarySpinProjection_kernel
  - ClassicalFPP.SectionSix.originalUnitarySpinDeck_scalar
  - ClassicalFPP.SectionSix.originalUnitarySpinDeck_coordinates
  - ClassicalFPP.SectionSix.originalUnitarySpinCoverEquiv
  - ClassicalFPP.SectionSix.exists_unique_original_unitary_spin_coordinates
  - ClassicalFPP.SectionSix.polarizedCliffordLift_mem_annihilatorNormalizer
  - ClassicalFPP.SectionSix.exists_original_real_spin_lift
  - ClassicalFPP.SectionSix.realSpinPolarizationClifford_involute
  - ClassicalFPP.SectionSix.exists_real_unitary_clifford_lift
  - ClassicalFPP.SectionSix.polarizedCliffordLift_unitary_real
  - ClassicalFPP.SectionSix.polarizedCliffordLift_realStructure_vacuum
  - ClassicalFPP.SectionSix.spinPolarizationRealStructure_vector
  - ClassicalFPP.SectionSix.spinPolarizationRealStructure_involutive
  - ClassicalFPP.SectionSix.spinPolarizationRealStructure_smul
  - ClassicalFPP.SectionSix.realSpinUnitary_coordinates_injective
  - ClassicalFPP.SectionSix.realSpinUnitary_clifford_lift
  - ClassicalFPP.SectionSix.spinPolarizationRealStructure_ι
  - ClassicalFPP.SectionSix.spinPolarizationRealStructure_fixed_iff
  - ClassicalFPP.SectionSix.realSpinPolarizationClifford_injective
  - ClassicalFPP.SectionSix.spinPolarizationComplexification_real
  - ClassicalFPP.SectionSix.coordinateCliffordRealStructure_ι
  - ClassicalFPP.SectionSix.coordinateCliffordRealStructure_smul
  - ClassicalFPP.SectionSix.coordinateCliffordRealStructure_algebraMap
  - ClassicalFPP.SectionSix.coordinateCliffordRealStructure_complexification
  - ClassicalFPP.SectionSix.coordinateCliffordRealStructure_fixed_iff
  - ClassicalFPP.SectionSix.coordinateCliffordRealStructure_involutive
  - ClassicalFPP.SectionSix.coordinateCliffordRealStructure_real
  - ClassicalFPP.SectionSix.complexifyCoordinateClifford_injective
  - ClassicalFPP.SectionSix.coordinateCliffordComplexification_real
  - ClassicalFPP.SectionSix.coordinateCliffordComplexification_ι
  - ClassicalFPP.SectionSix.polarizedCliffordLift_normalizes
  - ClassicalFPP.SectionSix.polarizedCliffordLift_even
  - ClassicalFPP.SectionSix.spinPolarizationForm_nondegenerate
  - ClassicalFPP.SectionSix.polarizedCliffordLift_norm_one
  - ClassicalFPP.SectionSix.polarizedCliffordLift_reverse_mul
  - ClassicalFPP.SectionSix.polarizedCliffordLift_annihilator
  - ClassicalFPP.SectionSix.polarizedCliffordLift_creation
  - ClassicalFPP.SectionSix.polarizedCliffordLift_top
  - ClassicalFPP.SectionSix.polarizedCliffordLift_vacuum
  - ClassicalFPP.SectionSix.polarizedCliffordLift_action
  - ClassicalFPP.SectionSix.spinPolarizationCliffordEquiv_apply
  - ClassicalFPP.SectionSix.realSpinHalfDeterminant_untwist_inducing_character
  - ClassicalFPP.SectionSix.realSpinHalfDeterminant_compactTorus
  - ClassicalFPP.SectionSix.realSpinUnitaryCoordinateCircle_pi
  - ClassicalFPP.SectionSix.realSpinUnitaryCoordinateCircle_halfDeterminant
  - ClassicalFPP.SectionSix.exists_realSpinUnitaryCoordinateCircle
  - ClassicalFPP.SectionSix.realSpinHalfDeterminant_connected_positive_split
  - ClassicalFPP.SectionSix.realSpinHalfDeterminant_continuous
  - ClassicalFPP.SectionSix.realSpinUnitaryVacuumCharacter_continuous
  - ClassicalFPP.SectionSix.realSpinHalfDeterminant_norm
  - ClassicalFPP.SectionSix.realSpinHalfDeterminant_scalar_neg_one
  - ClassicalFPP.SectionSix.realSpinHalfDeterminant_square
  - ClassicalFPP.SectionSix.realSpinUnitaryVacuumCharacter_square_det
  - ClassicalFPP.SectionSix.spinTopVector_map
  - ClassicalFPP.SectionSix.spinChevalleyPairing_realSpin_invariant
  - ClassicalFPP.SectionSix.realSpinPolarization_reverse_units
  - ClassicalFPP.SectionSix.realSpinPolarizationClifford_reverse
  - ClassicalFPP.SectionSix.spinChevalleyPairing_clifford_adjoint
  - ClassicalFPP.SectionSix.spinTopVector_eq_ιMulti
  - ClassicalFPP.SectionSix.spinChevalleyPairing_one_top
  - ClassicalFPP.SectionSix.spinChevalleyPairing_contraction
  - ClassicalFPP.SectionSix.spinChevalleyPairing_creation
  - ClassicalFPP.SectionSix.spinTopContraction_topVector
  - ClassicalFPP.SectionSix.spinTopContraction_contract
  - ClassicalFPP.SectionSix.realSpinUnitary_exterior_action
  - ClassicalFPP.SectionSix.realSpinUnitary_creation_conjugation
  - ClassicalFPP.SectionSix.spinPolarizationCliffordAction_creation
  - ClassicalFPP.SectionSix.realSpinUnitaryProjection_realification
  - ClassicalFPP.SectionSix.realSpinVectorMatrix_preserves_form
  - ClassicalFPP.SectionSix.realSpinUnitaryVacuumCharacter_scalar_neg_one
  - ClassicalFPP.SectionSix.realSpinPolarizationNormalizer_eq_unitaryPullback
  - ClassicalFPP.SectionSix.realSpinPolarizationNormalizer_mem_iff
  - ClassicalFPP.SectionSix.realMatrix_preserves_spin_polarization_iff
  - ClassicalFPP.SectionSix.realSpinPolarization_conjugation
  - ClassicalFPP.SectionSix.complexSpinPolarization_bijective
  - ClassicalFPP.SectionSix.realSpinVacuumCharacter_deck
  - ClassicalFPP.SectionSix.realSpinVacuumCharacter_scalar_neg_one
  - ClassicalFPP.SectionSix.realSpinPolarizationClifford_ι
  - ClassicalFPP.SectionSix.complexSpinPolarization_quadratic
  - ClassicalFPP.SectionSix.cliffordVacuumCharacter_scalar_neg_one
  - ClassicalFPP.SectionSix.cliffordVacuumCoefficient_spec
  - ClassicalFPP.SectionSix.cliffordPolarization_vacuum_scalar
  - ClassicalFPP.SectionSix.spinPolarizationCliffordAction_annihilator
  - ClassicalFPP.SectionSix.spinPolarizationContraction_surjective
  - ClassicalFPP.SectionSix.spinPolarizationContraction_apply
  - ClassicalFPP.SectionSix.exterior_common_contraction_kernel
  - ClassicalFPP.SectionSix.signaturePositiveLevel_inducing_coordinate_translation
  - ClassicalFPP.SectionSix.signaturePositiveLevel_compact_rank_pos
  - ClassicalFPP.SectionSix.orthogonalUnitaryTranslation_cast
  - ClassicalFPP.SectionSix.OrthogonalPositivePair
  - ClassicalFPP.SectionSix.orthogonalRootSign
  - ClassicalFPP.SectionSix.orthogonalPositiveLongRoot
  - ClassicalFPP.SectionSix.orthogonalPositiveLongRoot_coordinate
  - ClassicalFPP.SectionSix.orthogonalPositiveLongRoot_injective
  - ClassicalFPP.SectionSix.orthogonalPositiveLongRoots_subset_of_last_sign
  - ClassicalFPP.SectionSix.orthogonalPositiveLongRoots_eq_of_last_sign
  - ClassicalFPP.SectionSix.coordinateVector_long_rho
  - ClassicalFPP.SectionSix.exists_signed_coordinates_nonnegative_last
  - ClassicalFPP.SectionSix.long_chamber_of_scaled_coordinateForm
  - ClassicalFPP.SectionSix.rank_two_long_chamber_of_positive_form
  - ClassicalFPP.SectionSix.signatureCoordinateWeightForm_signed_long_chamber
  - ClassicalFPP.SectionSix.signatureCoordinateWeightForm_signed_long_projection
  - ClassicalFPP.SectionSix.signed_sites_long_content_projection
  - ClassicalFPP.SectionSix.bottomLayer_even_even_content_lambdaA
  - ClassicalFPP.SectionSix.signature_original_even_even_content_lambdaA_of_rank_pos
  - ClassicalFPP.SectionSix.signature_original_even_even_content_lambdaA
  - ClassicalFPP.SectionSix.signature_original_content_lambdaA
  - ClassicalFPP.SectionSix.signature_original_real_content_lambdaA
  - ClassicalFPP.SectionSix.positiveNoncompactRectangleEquiv_apply
  - ClassicalFPP.SectionSix.rectangleDiagonalAction_trace
  - ClassicalFPP.SectionSix.positiveRectangle_intertwines_cartan
  - ClassicalFPP.SectionSix.noncompact_nilradical_trace_rectangle
  - ClassicalFPP.SectionSix.rectangle_weight_sum_eq_ite
  - ClassicalFPP.SectionSix.bottomLayer_noncompactShift_eq_matrix_trace
  - ClassicalFPP.SectionSix.orthogonal_bottomLayer_shift_trace
  - ClassicalFPP.SectionSix.signature_bottomLayer_shift_trace_rectangle
  - ClassicalFPP.SectionSix.complex_sum_indicator
  - ClassicalFPP.SectionSix.compactRow_sum_eq
  - ClassicalFPP.SectionSix.rectangle_sum_single_plane
  - ClassicalFPP.SectionSix.rectangle_weight_sum_first_plane
  - ClassicalFPP.SectionSix.signed_row_sum_below_positive
  - ClassicalFPP.SectionSix.signed_row_sum_below_negative
  - ClassicalFPP.SectionSix.complex_comparison_counts
  - ClassicalFPP.SectionSix.rectangle_positive_plane_coefficient
  - ClassicalFPP.SectionSix.rectangle_weight_sum_swap
  - ClassicalFPP.SectionSix.rectangle_positive_second_plane_coefficient
  - ClassicalFPP.SectionSix.compactRowWeight_single_complex
  - ClassicalFPP.SectionSix.compactRowWeight_complex_zero
  - ClassicalFPP.SectionSix.rectangle_real_positive_first_plane
  - ClassicalFPP.SectionSix.rectangle_real_positive_second_plane
  - ClassicalFPP.SectionSix.signature_bottomLayer_shift_positive_first_plane
  - ClassicalFPP.SectionSix.signature_bottomLayer_shift_positive_second_plane
  - ClassicalFPP.SectionSix.signature_prescribed_lowest_positive_first_plane
  - ClassicalFPP.SectionSix.signature_prescribed_lowest_positive_second_plane
  - ClassicalFPP.SectionSix.unitaryNilradicalCartanAction_eq_bracket
  - ClassicalFPP.SectionSix.unitaryNilradicalCartanAction_trace
  - ClassicalFPP.SectionSix.double_sum_single_first
  - ClassicalFPP.SectionSix.unitary_nilradical_first_plane_shift
  - ClassicalFPP.SectionSix.unitary_nilradical_second_plane_shift
  - ClassicalFPP.SectionSix.plane_comparison_card_partition
  - ClassicalFPP.SectionSix.unitary_orthogonal_first_inducing_translation
  - ClassicalFPP.SectionSix.unitary_orthogonal_second_inducing_translation
  - ClassicalFPP.SectionSix.matrixGradingAction_entry
  - ClassicalFPP.SectionSix.matrixPositiveGradingPart_support
  - ClassicalFPP.SectionSix.matrixPositiveGradingPart_of_support
  - ClassicalFPP.SectionSix.mem_matrixPositiveGradingPart_iff
  - ClassicalFPP.SectionSix.unitary_noncompact_nilradical_identification
  - ClassicalFPP.SectionSix.signature_prescribed_unitary_translation_first_plane
  - ClassicalFPP.SectionSix.signature_prescribed_unitary_translation_second_plane
  - ClassicalFPP.SectionSix.signature_compact_dual_coordinate_evaluation
  - ClassicalFPP.SectionSix.signatureChosenCompactPlane_first_ambient
  - ClassicalFPP.SectionSix.signatureChosenCompactPlane_second_ambient
  - ClassicalFPP.SectionSix.signature_prescribed_lowest_first_coordinate
  - ClassicalFPP.SectionSix.signature_prescribed_lowest_second_coordinate
  - ClassicalFPP.SectionSix.signature_prescribed_unitary_translation_first_coordinate
  - ClassicalFPP.SectionSix.signature_prescribed_unitary_translation_second_coordinate
  - ClassicalFPP.SectionSix.parabolic_complexTheta_involutive
  - ClassicalFPP.SectionSix.parabolic_complexTheta_grading
  - ClassicalFPP.SectionSix.parabolic_complexTheta_grading_eigenspace
  - ClassicalFPP.SectionSix.parabolic_complexTheta_gradingPart
  - ClassicalFPP.SectionSix.parabolic_complexTheta_radical
  - ClassicalFPP.SectionSix.parabolic_complexTheta_levi
  - ClassicalFPP.SectionSix.parabolic_halfTrace_cartan_invariant
  - ClassicalFPP.SectionSix.parabolic_halfTrace_zero_on_split
  - ClassicalFPP.SectionSix.parabolic_rhoU_zero_on_split_cartan
  - ClassicalFPP.SectionSix.parabolic_inducing_translation_split_unchanged
  - ClassicalFPP.SectionSix.split_coordinate_sum_zero
  - ClassicalFPP.SectionSix.positiveSplitTorus_det_one
  - ClassicalFPP.SectionSix.positiveSplitDiagonal_preserves_gram
  - ClassicalFPP.SectionSix.positiveSplitTorus_preserves_form
  - ClassicalFPP.SectionSix.splitCartanMatrix_trace_zero
  - ClassicalFPP.SectionSix.unitarySplitGram_reflection_support
  - ClassicalFPP.SectionSix.unitaryBlockPositiveSplitTorus_det_one
  - ClassicalFPP.SectionSix.unitaryBlockPositiveSplitTorus_det_twist_trivial
  - ClassicalFPP.SectionSix.matrixTheta_trace_zero
  - ClassicalFPP.SectionSix.pair_determinant_split_differential
  - ClassicalFPP.SectionSix.pair_determinant_noncompact_differential
  - ClassicalFPP.SectionSix.pair_determinant_split_action_unchanged
  - ClassicalFPP.SectionSix.original_split_normalization_twist_unchanged
  - ClassicalFPP.SectionSix.signatureCentralizerRealElement_commutes
  - ClassicalFPP.SectionSix.signatureCentralizer_mem_original_levi
  - ClassicalFPP.SectionSix.signatureCentralizerOriginalLeviElement_split
  - ClassicalFPP.SectionSix.signature_original_halfTrace_zero_on_symmetric_centralizer
  - ClassicalFPP.SectionSix.realification_selfAdjoint_transpose
  - ClassicalFPP.SectionSix.signatureUnitaryCentralizerElement_matrix
  - ClassicalFPP.SectionSix.signatureUnitaryCentralizerElement_symmetric
  - ClassicalFPP.SectionSix.signature_original_halfTrace_zero_on_unitary_split
  - ClassicalFPP.SectionSix.matrix_subgroup_val_continuous
  - ClassicalFPP.SectionSix.continuous_matrix_subgroup_map
  - ClassicalFPP.SectionSix.complexMatrixOfRealBlocks_realification
  - ClassicalFPP.SectionSix.continuous_complexMatrixRealification
  - ClassicalFPP.SectionSix.continuous_complexMatrixOfRealBlocks
  - ClassicalFPP.SectionSix.unitaryWeightedGroupEquiv_symm_matrix
  - ClassicalFPP.SectionSix.continuous_complex_blockDiagonal
  - ClassicalFPP.SectionSix.unitaryBlockGroupEquiv_symm_matrix
  - ClassicalFPP.SectionSix.continuous_matrix_submatrix
  - ClassicalFPP.SectionSix.continuous_matrix_fromBlocks_zero
  - ClassicalFPP.SectionSix.topologicalGroupEquiv_mem_identity_component_iff
  - ClassicalFPP.SectionSix.orthogonalAllBlocks_identity_component_iff
  - ClassicalFPP.SectionSix.specialOrthogonalAllBlocks_identity_component_iff
  - ClassicalFPP.SectionSix.orthogonalCentralizerGroupReindex_symm_matrix
  - ClassicalFPP.SectionSix.reindexedCentralizerTopologicalEquivTo_toMulEquiv
  - ClassicalFPP.SectionSix.signatureCentralizerGroupTopologicalEquiv_toMulEquiv
  - ClassicalFPP.SectionSix.signatureCentralizer_identity_component_iff
  - ClassicalFPP.SectionSix.compact_unitary_joined_one
  - ClassicalFPP.SectionSix.pathConnectedSpace_compact_unitary
  - ClassicalFPP.SectionSix.involution_conjugate_eq_inverse
  - ClassicalFPP.SectionSix.hermitian_involution_conjugate_sqrt
  - ClassicalFPP.SectionSix.positive_sqrt_preserves_involutive_form
  - ClassicalFPP.SectionSix.star_preserves_involutive_form
  - ClassicalFPP.SectionSix.exists_unitary_positive_polar_factors
  - ClassicalFPP.SectionSix.involution_quotient_preserves_form
  - ClassicalFPP.SectionSix.positive_form_square_joined_one
  - ClassicalFPP.SectionSix.positive_form_joined_one
  - ClassicalFPP.SectionSix.exists_skewHermitian_log_commuting
  - ClassicalFPP.SectionSix.compact_form_joined_one
  - ClassicalFPP.SectionSix.indefinite_unitary_joined_one
  - ClassicalFPP.SectionSix.pathConnectedSpace_indefinite_unitary
  - ClassicalFPP.SectionSix.pathConnectedSpace_real_sign_unitary
  - ClassicalFPP.SectionSix.pathConnectedSpace_signature_unitary_level
  - ClassicalFPP.SectionSix.signatureCentralizer_identity_component_iff_zero
  - ClassicalFPP.SectionSix.signatureUnitary_image_mem_connected_orthogonal
  - ClassicalFPP.SectionSix.matrix_involution_conjugation_mul
  - ClassicalFPP.SectionSix.unitarySignatureConjugation_involutive
  - ClassicalFPP.SectionSix.unitarySignatureConjugation_lie
  - ClassicalFPP.SectionSix.unitarySignatureConjugation_fixed_iff
  - ClassicalFPP.SectionSix.unitarySignature_matrix_eq_parts
  - ClassicalFPP.SectionSix.unitarySignature_real_add_imag_eq_zero
  - ClassicalFPP.SectionSix.unitaryScalarExtensionLinear_tmul
  - ClassicalFPP.SectionSix.unitaryComplexificationMap_tmul
  - ClassicalFPP.SectionSix.unitaryComplexificationMap_bijective
  - ClassicalFPP.SectionSix.unitaryComplexificationEquiv_tmul
  - ClassicalFPP.SectionSix.unitaryComplexificationMap_conjugation
  - ClassicalFPP.SectionSix.rotationLevelForm_complex_star
  - ClassicalFPP.SectionSix.rotationLevelForm_complex_square
  - ClassicalFPP.SectionSix.signaturePlaneSign_square
  - ClassicalFPP.SectionSix.signatureUnitaryLevelComplexificationEquiv_tmul
  - ClassicalFPP.SectionSix.complexScalarExtensionLieHom_tmul
  - ClassicalFPP.SectionSix.signatureUnitaryCentralizerLieHom_apply
  - ClassicalFPP.SectionSix.signatureUnitaryFactorOriginalLeviHom_real
  - ClassicalFPP.SectionSix.signatureOriginalUnitaryFactorAction_real
  - ClassicalFPP.SectionSix.signatureUnitaryScalarExtension_conjugation
  - ClassicalFPP.SectionSix.signatureUnitaryFactorOriginalLeviHom_conjugation
  - ClassicalFPP.SectionSix.signatureOriginalUnitaryFactorAction_hermitian
  - ClassicalFPP.SectionSix.signatureUnitaryFactorOriginalLeviHom_split_halfTrace
  - ClassicalFPP.SectionSix.compactUnitaryFactorCoordinates_top
  - ClassicalFPP.SectionSix.compactUnitaryFactorCoordinates_bottom
  - ClassicalFPP.SectionSix.compactUnitaryFactorUniversal_blocks
  - ClassicalFPP.SectionSix.compactUnitaryFactorUniversal_coordinate_entries
  - ClassicalFPP.SectionSix.generalLinear_coefficient_comul
  - ClassicalFPP.SectionSix.generalLinear_coefficient_counit
  - ClassicalFPP.SectionSix.compactUnitaryFactorRestriction_matrix
  - ClassicalFPP.SectionSix.compactUnitaryFactorUniversal_comul
  - ClassicalFPP.SectionSix.compactUnitaryFactorUniversal_counit
  - ClassicalFPP.SectionSix.compactUnitaryDefiningRepresentation_coefficients
  - ClassicalFPP.SectionSix.compactUnitaryDefiningRepresentation_point
  - ClassicalFPP.SectionSix.scalarCayley_realification_upper
  - ClassicalFPP.SectionSix.scalarCayley_real_matrix_upper
  - ClassicalFPP.SectionSix.compactUnitaryRealMatrix_commutes_J
  - ClassicalFPP.SectionSix.compactUnitaryDefiningRepresentation_real_point
  - ClassicalFPP.SectionSix.compactUnitaryDefiningRepresentation_realification
  - ClassicalFPP.SectionSix.compactUnitaryFactor_pointsSeparate
  - ClassicalFPP.SectionSix.compactUnitaryDefiningPairModule_action
  - ClassicalFPP.SectionSix.compactUnitaryDefiningPairModule_compact
  - ClassicalFPP.SectionSix.compactUnitaryDeterminant_differential
  - ClassicalFPP.SectionSix.compactUnitaryDeterminant_point
  - ClassicalFPP.SectionSix.compactUnitaryPointMatrix_unitary
  - ClassicalFPP.SectionSix.compactUnitaryPointMatrix_commutes
  - ClassicalFPP.SectionSix.compactUnitaryPointMatrix_image
  - ClassicalFPP.SectionSix.compactUnitaryPointMatrix_injective
  - ClassicalFPP.SectionSix.nonnegativeHeightBasis_map_plane
  - ClassicalFPP.SectionSix.nonnegativeHeightBasis_map_zero
  - ClassicalFPP.SectionSix.full_halfSum_restrict_compact_order
  - ClassicalFPP.SectionSix.signature_full_short_extra_disjoint
  - ClassicalFPP.SectionSix.signature_parity_halfSum_shift
  - ClassicalFPP.SectionSix.bottomLayer_rho_in_compact_order
  - ClassicalFPP.SectionSix.signature_original_rho_in_compact_order
  - ClassicalFPP.SectionSix.realCoordinateBasis_coefficients
  - ClassicalFPP.SectionSix.signedRealCoordinateBasis_coefficients
  - ClassicalFPP.SectionSix.nonnegativeHeightBasis_coefficients
  - ClassicalFPP.SectionSix.eq_realCoordinateWeightMap_of_coefficients
  - ClassicalFPP.SectionSix.linearMap_equivFun_symm_sum
  - ClassicalFPP.SectionSix.realCoordinateWeightMap_signed_expansion
  - ClassicalFPP.SectionSix.signed_nonnegative_coefficients_eq
  - ClassicalFPP.SectionSix.signed_content_reconstruction
  - ClassicalFPP.SectionSix.realTwoRow_sites_translate
  - ClassicalFPP.SectionSix.signature_original_shifted_weight_real_sites
  - ClassicalFPP.SectionSix.signature_original_shifted_weight_translated_sites
  - ClassicalFPP.SectionSix.real_coordinate_eq_of_weight_expansion
  - ClassicalFPP.SectionSix.coordinate_root_finset_of_ordered_image
  - ClassicalFPP.SectionSix.signature_parity_real_halfSum_shift
  - ClassicalFPP.SectionSix.bottomLayer_ordered_coordinate_roots_rho
  - ClassicalFPP.SectionSix.signature_original_ordered_coordinate_roots_rho
  - ClassicalFPP.SectionSix.signed_sites_short_long_content_projection
  - ClassicalFPP.SectionSix.signature_restricted_short_flag_nonempty
  - ClassicalFPP.SectionSix.signature_short_metric_case
  - ClassicalFPP.SectionSix.bottomLayer_isLambdaA_of_subsingleton_weight
  - ClassicalFPP.SectionSix.bottomLayer_short_long_content_lambdaA
  - ClassicalFPP.SectionSix.signature_original_short_long_content_lambdaA_of_rank_pos
  - ClassicalFPP.SectionSix.signature_original_short_long_content_lambdaA
  - ClassicalFPP.SectionSix.orthogonal_root_additive_image_mem
  - ClassicalFPP.SectionSix.realCoordinateWeightMap_re_coordinates_of_range
  - ClassicalFPP.SectionSix.restricted_coordinate_root_mem_real_range
  - ClassicalFPP.SectionSix.signature_root_mem_real_coordinate_range
  - ClassicalFPP.SectionSix.signatureRestrictedRootCoordinates
  - ClassicalFPP.SectionSix.signatureRestrictedRootCoordinates_weight
  - ClassicalFPP.SectionSix.signature_restricted_root_isRealWeight
  - ClassicalFPP.SectionSix.signatureRestrictedRootCoordinates_ne_zero
  - ClassicalFPP.SectionSix.positiveCoordinateRoots
  - ClassicalFPP.SectionSix.coordinateRootHalfSum
  - ClassicalFPP.SectionSix.bottomLayer_dominant_iff_coordinate_roots
  - ClassicalFPP.SectionSix.bottomLayer_projection_iff_coordinate_projection
  - ClassicalFPP.SectionSix.bottomLayer_rho_all_coordinate_halfSum
  - ClassicalFPP.SectionSix.bottomLayer_isLambdaA_of_coordinate_projection
  - ClassicalFPP.SectionSix.signaturePositiveRootCoordinates
  - ClassicalFPP.SectionSix.signatureRestrictedRhoCoordinates
  - ClassicalFPP.SectionSix.signature_dominant_iff_coordinate_roots
  - ClassicalFPP.SectionSix.signature_projection_iff_coordinate_projection
  - ClassicalFPP.SectionSix.signatureRestrictedRhoCoordinates_weight
  - ClassicalFPP.SectionSix.signature_isLambdaA_of_coordinate_projection
  - ClassicalFPP.SectionSix.bottomLayer_ordered_positive_root_finset
  - ClassicalFPP.SectionSix.signature_original_ordered_positive_roots
  - ClassicalFPP.SectionSix.restricted_orthogonal_root_mem
  - ClassicalFPP.SectionSix.restricted_orthogonal_root_surjective
  - ClassicalFPP.SectionSix.signature_original_restricted_root_range
  - ClassicalFPP.SectionSix.complex_positive_root_image_of_range
  - ClassicalFPP.SectionSix.ordered_positive_root_image_of_regular
  - ClassicalFPP.SectionSix.signature_original_ordered_restricted_positive_roots
  - ClassicalFPP.SectionSix.signedRealCoordinateBasis
  - ClassicalFPP.SectionSix.signedRealCoordinateBasis_apply
  - ClassicalFPP.SectionSix.realCoordinateWeightMap_signed_basis
  - ClassicalFPP.SectionSix.signedRealCoordinateBasis_diagonal
  - ClassicalFPP.SectionSix.signedRealCoordinateBasis_gram
  - ClassicalFPP.SectionSix.complexPositiveRowRoots_image_real_basis
  - ClassicalFPP.SectionSix.finset_eq_of_injective_image
  - ClassicalFPP.SectionSix.signed_coordinate_positive_roots_of_regular
  - ClassicalFPP.SectionSix.content_projection_with_restricted_rho
  - ClassicalFPP.SectionSix.signature_original_signed_coordinate_positive_roots
  - ClassicalFPP.SectionSix.signatureCoordinateWeightForm_signed_scalar
  - ClassicalFPP.SectionSix.signatureCoordinateWeightForm_signed_rank_two_projection
  - ClassicalFPP.SectionSix.compactRowCoordinateRoots_mapsTo
  - ClassicalFPP.SectionSix.complex_signed_permutation_preserves_roots
  - ClassicalFPP.SectionSix.complex_coordinate_short_reflection_basis
  - ClassicalFPP.SectionSix.complex_coordinate_difference_reflection_basis
  - ClassicalFPP.SectionSix.complex_coordinate_sum_reflection_basis
  - ClassicalFPP.SectionSix.complex_coordinate_short_reflection_preserves
  - ClassicalFPP.SectionSix.complex_coordinate_difference_reflection_preserves
  - ClassicalFPP.SectionSix.complex_coordinate_sum_reflection_preserves
  - ClassicalFPP.SectionSix.complex_corootFunctional_eq_of_preserving_reflection
  - ClassicalFPP.SectionSix.complex_orthogonal_short_corootFunctional
  - ClassicalFPP.SectionSix.complex_orthogonal_difference_corootFunctional
  - ClassicalFPP.SectionSix.complex_orthogonal_sum_corootFunctional
  - ClassicalFPP.SectionSix.complex_invariantForm_two_mul_apply_root
  - ClassicalFPP.SectionSix.complex_orthogonal_invariantForm_diagonal_eq
  - ClassicalFPP.SectionSix.complex_typeB_invariantForm_off_diagonal
  - ClassicalFPP.SectionSix.complex_orthogonal_invariantForm_off_diagonal_of_third
  - ClassicalFPP.SectionSix.exists_third_index_of_card_ge_three
  - ClassicalFPP.SectionSix.complex_orthogonal_invariantForm_off_diagonal
  - ClassicalFPP.SectionSix.scalar_gram_of_equal_diagonal
  - ClassicalFPP.SectionSix.signature_full_invariantForm_diagonal_eq
  - ClassicalFPP.SectionSix.signature_full_invariantForm_off_diagonal
  - ClassicalFPP.SectionSix.signature_compact_weightForm_diagonal_eq
  - ClassicalFPP.SectionSix.signature_compact_weightForm_off_diagonal
  - ClassicalFPP.SectionSix.signature_compact_weightForm_scalar_gram
  - ClassicalFPP.SectionSix.signature_compact_weightForm_gram_classification
  - ClassicalFPP.SectionSix.realCoordinateBasis
  - ClassicalFPP.SectionSix.realCoordinateBasis_apply
  - ClassicalFPP.SectionSix.realCoordinateWeightMap_single
  - ClassicalFPP.SectionSix.real_coordinate_form_on_basis
  - ClassicalFPP.SectionSix.real_coordinate_form_eq_scalar_of_basis_gram
  - ClassicalFPP.SectionSix.signatureCoordinateWeightForm_basis
  - ClassicalFPP.SectionSix.signatureCoordinateWeightForm_diagonal_eq
  - ClassicalFPP.SectionSix.signatureCoordinateWeightForm_scalar
  - ClassicalFPP.SectionSix.signatureCoordinateWeightForm_classification
  - ClassicalFPP.SectionSix.signatureCoordinateWeightForm_projection
  - ClassicalFPP.SectionSix.signatureCoordinateWeightForm_rank_two_positive_components
  - ClassicalFPP.SectionSix.signatureCoordinateWeightForm_rank_two_projection
  - ClassicalFPP.SectionSix.complexCartan_coordinate_decomposition
  - ClassicalFPP.SectionSix.complexCartan_coordinates_real_of_pure_imaginary
  - ClassicalFPP.SectionSix.signatureRotation_coordinates_zero
  - ClassicalFPP.SectionSix.signatureCompactCartanAmbient
  - ClassicalFPP.SectionSix.signatureRotation_mem_kReal
  - ClassicalFPP.SectionSix.signatureChosenCompactCartanEquiv_matrix
  - ClassicalFPP.SectionSix.signature_compact_real_coordinates_ambient
  - ClassicalFPP.SectionSix.signature_compact_complex_coordinates_ambient
  - ClassicalFPP.SectionSix.signature_compact_coordinates_real_of_pure_imaginary
  - ClassicalFPP.SectionSix.coordinate_dual_evaluation
  - ClassicalFPP.SectionSix.coordinate_dual_real_iff
  - ClassicalFPP.SectionSix.realFunctionComplexEmbedding
  - ClassicalFPP.SectionSix.realCoordinateWeightMap
  - ClassicalFPP.SectionSix.realCoordinateWeightMap_coordinates
  - ClassicalFPP.SectionSix.realCoordinateWeightMap_coefficients
  - ClassicalFPP.SectionSix.realCoordinateWeightMap_injective
  - ClassicalFPP.SectionSix.realCoordinateWeightMap_range_iff
  - ClassicalFPP.SectionSix.signature_isRealWeight_iff_real_coordinate_evaluation
  - ClassicalFPP.SectionSix.signature_isRealWeight_iff_real_coefficients
  - ClassicalFPP.SectionSix.signature_isRealWeight_realCoordinateWeightMap
  - ClassicalFPP.SectionSix.signature_isRealWeight_iff_exists_real_coordinates
  - ClassicalFPP.SectionSix.signatureCoordinateWeightForm
  - ClassicalFPP.SectionSix.signatureCoordinateWeightForm_symmetric
  - ClassicalFPP.SectionSix.signatureCoordinateWeightForm_positive
  - ClassicalFPP.SectionSix.signatureCoordinateWeightForm_agrees_full
  - ClassicalFPP.SectionSix.fullDualBasis_extension_plane
  - ClassicalFPP.SectionSix.basis_fixed_of_zero_right_coordinates
  - ClassicalFPP.SectionSix.signature_compact_dualBasis_extension_plane
  - ClassicalFPP.SectionSix.signature_full_weight_retraction_of_zero_extra
  - ClassicalFPP.SectionSix.signature_isRealWeight_compact_basis
  - ClassicalFPP.SectionSix.signature_weightForm_compact_basis_agrees
  - ClassicalFPP.SectionSix.signature_full_rho_eq_restricted_extension
  - ClassicalFPP.SectionSix.complexPositiveRowRoots_nonnegative_mem_iff
  - ClassicalFPP.SectionSix.complexOneRow_positive_root_finset
  - ClassicalFPP.SectionSix.complexOneRow_actual_halfSum
  - ClassicalFPP.SectionSix.compactRowSignMap
  - ClassicalFPP.SectionSix.compactRowSignMap_involutive
  - ClassicalFPP.SectionSix.compactRowSignEquiv
  - ClassicalFPP.SectionSix.compactRowCoordinateRoots_signed
  - ClassicalFPP.SectionSix.nonnegativeHeightBasis
  - ClassicalFPP.SectionSix.nonnegativeHeightBasis_apply
  - ClassicalFPP.SectionSix.nonnegativeHeightBasis_height
  - ClassicalFPP.SectionSix.nonnegativeHeightBasis_roots
  - ClassicalFPP.SectionSix.basis_pair_sum_ne_zero
  - ClassicalFPP.SectionSix.regular_root_heights_abs_injective
  - ClassicalFPP.SectionSix.exists_descending_coordinate_equiv
  - ClassicalFPP.SectionSix.exists_ordered_nonnegative_root_coordinates
  - ClassicalFPP.SectionSix.cartanRootHalfSum
  - ClassicalFPP.SectionSix.exists_ordered_cartan_halfSum
  - ClassicalFPP.SectionSix.nonnegative_typeD_halfSum_zero_coordinate
  - ClassicalFPP.SectionSix.bottomLayer_rho_all_eq_full_restriction
  - ClassicalFPP.SectionSix.OrderedFullRhoExpansion
  - ClassicalFPP.SectionSix.bottomLayer_ordered_full_rho
  - ClassicalFPP.SectionSix.bottomLayer_full_rho_zero_coordinate
  - ClassicalFPP.SectionSix.signature_original_full_rho_coordinates
  - ClassicalFPP.SectionSix.signature_original_full_rho_extra_zero
  - ClassicalFPP.SectionSix.complexPairSkew
  - ClassicalFPP.SectionSix.complexPairDiagonal
  - ClassicalFPP.SectionSix.complexPairSkew_basis
  - ClassicalFPP.SectionSix.pairedSumOpposite
  - ClassicalFPP.SectionSix.pairedSumOpposite_involutive
  - ClassicalFPP.SectionSix.pairedSumWeight
  - ClassicalFPP.SectionSix.pairedSumPairingMatrix
  - ClassicalFPP.SectionSix.pairedSumBasis
  - ClassicalFPP.SectionSix.pairedSumBasisInverse
  - ClassicalFPP.SectionSix.pairedSumBasis_inverse_mul
  - ClassicalFPP.SectionSix.pairedSumBasis_mul_inverse
  - ClassicalFPP.SectionSix.pairedSumBasisInvertible
  - ClassicalFPP.SectionSix.pairedSumBasis_congruence
  - ClassicalFPP.SectionSix.pairedSumLieEquiv
  - ClassicalFPP.SectionSix.pairedSumLieEquiv_val
  - ClassicalFPP.SectionSix.pairedSumBasis_diagonalization
  - ClassicalFPP.SectionSix.pairedSumPlaneEquiv
  - ClassicalFPP.SectionSix.pairedSum_root_differences
  - ClassicalFPP.SectionSix.signaturePairingMatrix_merged
  - ClassicalFPP.SectionSix.signatureMergedPairedLieEquiv
  - ClassicalFPP.SectionSix.signatureMergedPairedLieEquiv_val
  - ClassicalFPP.SectionSix.signatureOddCartan_merged
  - ClassicalFPP.SectionSix.signatureOddPairedComplexificationEquiv
  - ClassicalFPP.SectionSix.signatureOddPairedComplexificationEquiv_val
  - ClassicalFPP.SectionSix.compactRowCoordinateRoots_reindex
  - ClassicalFPP.SectionSix.subsingletonProductEquiv
  - ClassicalFPP.SectionSix.oddFullPlaneIndexEquiv
  - ClassicalFPP.SectionSix.signature_odd_fullCartan_matrix
  - ClassicalFPP.SectionSix.signature_odd_full_root_range_reordered
  - ClassicalFPP.SectionSix.signature_odd_full_root_range
  - ClassicalFPP.SectionSix.fullDualBasis_restrict_coordinates
  - ClassicalFPP.SectionSix.compactRowCoordinateRoots_congr_unpaired
  - ClassicalFPP.SectionSix.signature_full_dualBasis_restrict_plane
  - ClassicalFPP.SectionSix.signature_full_dualBasis_restrict_unpaired
  - ClassicalFPP.SectionSix.signature_nonOdd_full_root_range_fullBasis
  - ClassicalFPP.SectionSix.signature_original_full_root_range
  - ClassicalFPP.SectionSix.pairedWeightDifferences
  - ClassicalFPP.SectionSix.pairedWeightDifferences_reindex
  - ClassicalFPP.SectionSix.range_root_of_paired_matrix_equiv
  - ClassicalFPP.SectionSix.signaturePlaneReorder_opposite
  - ClassicalFPP.SectionSix.signature_all_row_root_differences
  - ClassicalFPP.SectionSix.signatureUnpairedCrossMatrix_eq_zero
  - ClassicalFPP.SectionSix.signatureOriginalFullCartanDualBasis_apply
  - ClassicalFPP.SectionSix.signature_nonOdd_fullCartan_matrix
  - ClassicalFPP.SectionSix.signature_nonOdd_full_root_range
  - ClassicalFPP.SectionSix.lieFamilyCentralizer
  - ClassicalFPP.SectionSix.lie_eq_zero_of_mem_abelian_subalgebra
  - ClassicalFPP.SectionSix.cartan_eq_familyCentralizer
  - ClassicalFPP.SectionSix.lieFamilyCentralizer_isLieAbelian_of_map
  - ClassicalFPP.SectionSix.compactRowCartanWeight_zero
  - ClassicalFPP.SectionSix.compactRowCartanWeight_nonzero
  - ClassicalFPP.SectionSix.compactRows_cross_separate
  - ClassicalFPP.SectionSix.signatureCartanDiagonalCoordinate_separates_nonfixed
  - ClassicalFPP.SectionSix.signatureUnpairedIndex
  - ClassicalFPP.SectionSix.signature_fixed_iff_unpaired
  - ClassicalFPP.SectionSix.sum_subsingleton_no_third
  - ClassicalFPP.SectionSix.signature_fixed_no_third
  - ClassicalFPP.SectionSix.pairedDiagonalFamilyCentralizer
  - ClassicalFPP.SectionSix.pairedDiagonalFamily_entry_zero
  - ClassicalFPP.SectionSix.pairedFixedBlockMatrices_mul_comm
  - ClassicalFPP.SectionSix.pairedDiagonalFamilyCentralizer_isLieAbelian
  - ClassicalFPP.SectionSix.signaturePairedCompactCentralizer
  - ClassicalFPP.SectionSix.signaturePairedCompactCentralizer_isLieAbelian
  - ClassicalFPP.SectionSix.signaturePairedCompactCentralizer_entry_zero
  - ClassicalFPP.SectionSix.signature_fixed_same_color_eq
  - ClassicalFPP.SectionSix.signaturePairedCompactCentralizer_theta_average
  - ClassicalFPP.SectionSix.signatureAmbientCompactDiagonal
  - ClassicalFPP.SectionSix.signatureAmbientCompactDiagonal_image
  - ClassicalFPP.SectionSix.signatureAmbientCompactCentralizer
  - ClassicalFPP.SectionSix.signatureAmbientCompactCentralizer_map_iff
  - ClassicalFPP.SectionSix.signatureAmbientCompactCentralizer_isLieAbelian
  - ClassicalFPP.SectionSix.signature_bottomLayer_fullCartan_eq
  - ClassicalFPP.SectionSix.signature_bottomLayer_fullCartan_image
  - ClassicalFPP.SectionSix.signature_bottomLayer_project_matrix
  - ClassicalFPP.SectionSix.signature_bottomLayer_project_plane_coordinates
  - ClassicalFPP.SectionSix.signatureUnpairedCrossMatrix
  - ClassicalFPP.SectionSix.signatureUnpairedCoordinates
  - ClassicalFPP.SectionSix.signatureUnpairedCross_mem
  - ClassicalFPP.SectionSix.signatureUnpairedCross
  - ClassicalFPP.SectionSix.signatureUnpairedCrossMap
  - ClassicalFPP.SectionSix.signaturePairedDiagonal_mem_compactCentralizer
  - ClassicalFPP.SectionSix.signatureUnpairedCross_mem_compactCentralizer
  - ClassicalFPP.SectionSix.signaturePlaneCoordinates_cross
  - ClassicalFPP.SectionSix.signatureUnpairedCoordinates_cross
  - ClassicalFPP.SectionSix.signatureUnpairedCoordinates_diagonal
  - ClassicalFPP.SectionSix.signaturePlaneCoordinates_diagonal_diag
  - ClassicalFPP.SectionSix.signatureUnpairedCrossMatrix_diag_zero
  - ClassicalFPP.SectionSix.signaturePaired_diagonal_coordinates
  - ClassicalFPP.SectionSix.signatureUnpairedCrossMatrix_zero_nonfixed
  - ClassicalFPP.SectionSix.signaturePairedCompactCentralizer_reconstruct
  - ClassicalFPP.SectionSix.signaturePairedFullCoordinateMap
  - ClassicalFPP.SectionSix.signaturePairedFullCoordinateMap_injective
  - ClassicalFPP.SectionSix.signaturePairedFullCoordinateMap_surjective
  - ClassicalFPP.SectionSix.signaturePairedFullCoordinateEquiv
  - ClassicalFPP.SectionSix.signature_bottomLayer_fullCartan_map
  - ClassicalFPP.SectionSix.signatureOriginalFullCartanLieEquiv
  - ClassicalFPP.SectionSix.signatureOriginalFullCartanLieEquiv_apply
  - ClassicalFPP.SectionSix.signatureOriginalFullCartanCoordinateEquiv
  - ClassicalFPP.SectionSix.signatureOriginalFullCartanCoordinateEquiv_apply
  - ClassicalFPP.SectionSix.signatureOriginalFullCartanCoordinateEquiv_first
  - ClassicalFPP.SectionSix.signatureOriginalFullCartanCoordinateEquiv_include
  - ClassicalFPP.SectionSix.signatureOriginalFullCartanCoordinateEquiv_project
  - ClassicalFPP.SectionSix.signature_compact_weight_extension_full_coordinates
  - ClassicalFPP.SectionSix.imaginaryScalarEquiv
  - ClassicalFPP.SectionSix.sumArrow_single_left
  - ClassicalFPP.SectionSix.sumArrow_single_right
  - ClassicalFPP.SectionSix.fullDualBasis_zero_extension
  - ClassicalFPP.SectionSix.signatureNormalizedFullCartanCoordinateEquiv
  - ClassicalFPP.SectionSix.signatureNormalizedFullCartanCoordinateEquiv_first
  - ClassicalFPP.SectionSix.signatureNormalizedFullCartanCoordinateEquiv_project
  - ClassicalFPP.SectionSix.signatureOriginalFullFunctionEquiv
  - ClassicalFPP.SectionSix.signatureOriginalFullCartanBasis
  - ClassicalFPP.SectionSix.signatureOriginalFullCartanDualBasis
  - ClassicalFPP.SectionSix.signatureOriginalFullFunctionEquiv_plane
  - ClassicalFPP.SectionSix.signatureOriginalFullFunctionEquiv_unpaired
  - ClassicalFPP.SectionSix.signature_original_full_weight_extension_coordinates
  - ClassicalFPP.SectionSix.signature_original_fullCartan_finrank
  - ClassicalFPP.SectionSix.signature_bottomLayer_root_nonzero
  - ClassicalFPP.SectionSix.signature_bottomLayer_full_positive_iff
  - ClassicalFPP.SectionSix.signature_bottomLayer_compact_positiveElement_regular
  - ClassicalFPP.SectionSix.signatureNormalizedFullCartanCoordinateEquiv_include
  - ClassicalFPP.SectionSix.compactRowCartanWeight_opposite
  - ClassicalFPP.SectionSix.compactRowCartanWeight_separates
  - ClassicalFPP.SectionSix.signatureCartanDiagonalCoordinate
  - ClassicalFPP.SectionSix.signatureCartanDiagonalCoordinate_opposite
  - ClassicalFPP.SectionSix.signatureCartanDiagonalCoordinate_separates
  - ClassicalFPP.SectionSix.signaturePairedDiagonal
  - ClassicalFPP.SectionSix.signaturePairedDiagonal_theta
  - ClassicalFPP.SectionSix.signaturePairedDiagonalMap
  - ClassicalFPP.SectionSix.exists_signatureCompactDiagonal
  - ClassicalFPP.SectionSix.signatureCompactDiagonal
  - ClassicalFPP.SectionSix.signatureCompactDiagonal_image
  - ClassicalFPP.SectionSix.signatureCompactDiagonalMap
  - ClassicalFPP.SectionSix.matrixDiagonal_bracket_entry_complex
  - ClassicalFPP.SectionSix.pairedDiagonalSubalgebra
  - ClassicalFPP.SectionSix.pairedDiagonalSubalgebra_isLieAbelian
  - ClassicalFPP.SectionSix.signatureStandardCompactCartan
  - ClassicalFPP.SectionSix.signatureCompactDiagonal_mem_standardCartan
  - ClassicalFPP.SectionSix.signatureStandardCompactCartan_isLieAbelian
  - ClassicalFPP.SectionSix.signatureStandardCompactCartan_self_normalizing
  - ClassicalFPP.SectionSix.isCartanSubalgebra_signatureStandardCompactCartan
  - ClassicalFPP.SectionSix.signaturePlaneIndex
  - ClassicalFPP.SectionSix.signaturePlaneCoordinates
  - ClassicalFPP.SectionSix.signaturePlaneCoordinates_diagonal
  - ClassicalFPP.SectionSix.orthogonalPairing_fixed_diagonal_zero
  - ClassicalFPP.SectionSix.signaturePairedDiagonal_reconstruct
  - ClassicalFPP.SectionSix.signatureStandardCartanCoordinateMap
  - ClassicalFPP.SectionSix.signatureStandardCartanCoordinateMap_injective
  - ClassicalFPP.SectionSix.signatureStandardCartanCoordinateMap_surjective
  - ClassicalFPP.SectionSix.signatureStandardCompactCartanEquiv
  - ClassicalFPP.SectionSix.signatureStandardCompactCartanEquiv_matrix
  - ClassicalFPP.SectionSix.signatureStandardCompactCartanBasis
  - ClassicalFPP.SectionSix.signatureStandardCompactWeight
  - ClassicalFPP.SectionSix.signatureStandardCompactWeight_diagonal
  - ClassicalFPP.SectionSix.signatureStandardCompactDualBasis
  - ClassicalFPP.SectionSix.signatureStandardCompactDualBasis_apply
  - ClassicalFPP.SectionSix.signature_standard_compact_roots
  - ClassicalFPP.SectionSix.signatureChosenCompactCartanEquiv
  - ClassicalFPP.SectionSix.signatureChosenCompactWeight
  - ClassicalFPP.SectionSix.signatureChosenCompactDualBasis
  - ClassicalFPP.SectionSix.signatureChosenCompactDualBasis_apply
  - ClassicalFPP.SectionSix.signatureChosenCompactWeight_diagonal
  - ClassicalFPP.SectionSix.signature_chosen_compact_roots
  - ClassicalFPP.SectionSix.signature_chosen_compact_rho
  - ClassicalFPP.SectionSix.signedPositivePairRoot
  - ClassicalFPP.SectionSix.signedPositivePairRoot_sum
  - ClassicalFPP.SectionSix.signedPositivePairRoot_basis_coordinate
  - ClassicalFPP.SectionSix.signedPositivePairRoot_basis_injective
  - ClassicalFPP.SectionSix.complexPositiveLongRowRoots
  - ClassicalFPP.SectionSix.complexPositiveShortRowRoots
  - ClassicalFPP.SectionSix.complexPositiveLongRowRoots_halfSum
  - ClassicalFPP.SectionSix.complexPositiveShortRowRoots_sum
  - ClassicalFPP.SectionSix.complexPositiveShortLongRowRoots_disjoint
  - ClassicalFPP.SectionSix.complexPositiveShortLongRowRoots_halfSum
  - ClassicalFPP.SectionSix.complexPositiveRowRoots
  - ClassicalFPP.SectionSix.complexPositiveRowRoots_mem_iff
  - ClassicalFPP.SectionSix.complexPositiveRowRoots_halfSum
  - ClassicalFPP.SectionSix.compactRowCoordinateRoots_map_self
  - ClassicalFPP.SectionSix.compactRowCoordinateRoots_map_zero
  - ClassicalFPP.SectionSix.compactRowCoordinateRoots_disjoint_basis
  - ClassicalFPP.SectionSix.cartanWeightRealEvaluation
  - ClassicalFPP.SectionSix.complexTwoRow_positive_root_finset
  - ClassicalFPP.SectionSix.complexTwoRow_actual_halfSum
  - ClassicalFPP.SectionSix.signature_chosen_compact_rho_coordinates
  - ClassicalFPP.SectionSix.compactRowCoordinateRoots_regular
  - ClassicalFPP.SectionSix.signaturePositivePlaneCoordinate
  - ClassicalFPP.SectionSix.descendingNatCoordinate_pos
  - ClassicalFPP.SectionSix.descendingNatCoordinate_strictAnti
  - ClassicalFPP.SectionSix.signatureChosenPositiveElement
  - ClassicalFPP.SectionSix.signatureChosenCompactWeight_on_positiveElement
  - ClassicalFPP.SectionSix.signatureChosenPositiveElement_first_pos
  - ClassicalFPP.SectionSix.signatureChosenPositiveElement_second_pos
  - ClassicalFPP.SectionSix.signatureChosenPositiveElement_first_strictAnti
  - ClassicalFPP.SectionSix.signatureChosenPositiveElement_second_strictAnti
  - ClassicalFPP.SectionSix.signatureChosenPositiveElement_regular
  - ClassicalFPP.SectionSix.signatureStandardPositiveWeightData
  - ClassicalFPP.SectionSix.signature_standard_positive_compact_rho
  - ClassicalFPP.SectionSix.complex_half_parity_fin
  - ClassicalFPP.SectionSix.complexTwoRow_basis_coordinates
  - ClassicalFPP.SectionSix.complexTwoRow_shifted_basis_coordinates
  - ClassicalFPP.SectionSix.signature_original_compact_rho
  - ClassicalFPP.SectionSix.signature_original_shifted_weight_coordinates
  - ClassicalFPP.SectionSix.signature_original_shifted_weight_eq_sites
  - ClassicalFPP.SectionSix.linearFunctional_shift_pow
  - ClassicalFPP.SectionSix.linearFunctional_generalized_eigenvalue
  - ClassicalFPP.SectionSix.matrix_genWeight_entry
  - ClassicalFPP.SectionSix.exists_matrix_weight_entry
  - ClassicalFPP.SectionSix.cartan_compact_iff_complexTheta_fixed
  - ClassicalFPP.SectionSix.matrixTheta_eq_self_iff
  - ClassicalFPP.SectionSix.orthogonalPairingRootVector_entry
  - ClassicalFPP.SectionSix.orthogonalPairingRootVector_ne_zero
  - ClassicalFPP.SectionSix.orthogonalPairingRootVector_theta
  - ClassicalFPP.SectionSix.signatureCompactLieHom
  - ClassicalFPP.SectionSix.signatureCompactLieHom_injective
  - ClassicalFPP.SectionSix.signatureCompactLieHom_theta
  - ClassicalFPP.SectionSix.signatureCompactLieHom_image_iff
  - ClassicalFPP.SectionSix.signatureCompact_rootVector_lift
  - ClassicalFPP.SectionSix.matrix_genWeight_lie_eq_smul
  - ClassicalFPP.SectionSix.pairedCartan_bracket_entry
  - ClassicalFPP.SectionSix.compactRoot_matrix_entries
  - ClassicalFPP.SectionSix.compactRoot_of_matrix_unit
  - ClassicalFPP.SectionSix.compactRoot_range_eq_matrix_differences
  - ClassicalFPP.SectionSix.signature_compact_root_range
  - ClassicalFPP.SectionSix.compactMatrixRootWeights
  - ClassicalFPP.SectionSix.cartanRoot_toLinear_injective
  - ClassicalFPP.SectionSix.compactRoot_finset_eq_matrix_weights
  - ClassicalFPP.SectionSix.compactRoot_positive_finset_eq_matrix_weights
  - ClassicalFPP.SectionSix.compactCartan_halfSum_eq_matrix_sum
  - ClassicalFPP.SectionSix.signature_compact_rho_eq_matrix_sum
  - ClassicalFPP.SectionSix.compactRowCartanWeight
  - ClassicalFPP.SectionSix.compactRowCoordinateRoots
  - ClassicalFPP.SectionSix.compactRow_matrix_root_differences
  - ClassicalFPP.SectionSix.compactRowCoordinateRoots_empty
  - ClassicalFPP.SectionSix.signatureCartanWeight
  - ClassicalFPP.SectionSix.signature_matrix_root_differences
  - ClassicalFPP.SectionSix.signature_compact_roots_eq_row_roots
  - ClassicalFPP.SectionSix.orthogonal_sign_mul
  - ClassicalFPP.SectionSix.mapsTo_rootSetD_of_signed_basis
  - ClassicalFPP.SectionSix.mapsTo_rootSetB_of_signed_basis
  - ClassicalFPP.SectionSix.coordinate_short_reflection_basis
  - ClassicalFPP.SectionSix.coordinate_difference_reflection_basis
  - ClassicalFPP.SectionSix.coordinate_sum_reflection_basis
  - ClassicalFPP.SectionSix.coordinate_short_reflection_preserves_B
  - ClassicalFPP.SectionSix.coordinate_difference_reflection_preserves_D
  - ClassicalFPP.SectionSix.coordinate_difference_reflection_preserves_B
  - ClassicalFPP.SectionSix.coordinate_sum_reflection_preserves_D
  - ClassicalFPP.SectionSix.coordinate_sum_reflection_preserves_B
  - ClassicalFPP.SectionSix.corootFunctional_eq_of_preserving_reflection
  - ClassicalFPP.SectionSix.typeB_short_corootFunctional
  - ClassicalFPP.SectionSix.typeB_difference_corootFunctional
  - ClassicalFPP.SectionSix.typeB_sum_corootFunctional
  - ClassicalFPP.SectionSix.typeD_difference_corootFunctional
  - ClassicalFPP.SectionSix.typeD_sum_corootFunctional
  - ClassicalFPP.SectionSix.invariantForm_two_mul_apply_root
  - ClassicalFPP.SectionSix.invariantForm_diagonal_eq_of_difference_root
  - ClassicalFPP.SectionSix.typeB_invariantForm_off_diagonal
  - ClassicalFPP.SectionSix.typeB_invariantForm_diagonal_eq
  - ClassicalFPP.SectionSix.typeD_invariantForm_diagonal_eq
  - ClassicalFPP.SectionSix.typeD_invariantForm_off_diagonal_of_third
  - ClassicalFPP.SectionSix.fin_exists_third
  - ClassicalFPP.SectionSix.typeD_invariantForm_off_diagonal
  - ClassicalFPP.SectionSix.orthogonalCoordinateForm
  - ClassicalFPP.SectionSix.orthogonalCoordinateForm_apply
  - ClassicalFPP.SectionSix.bilinearForm_eq_coordinateForm_of_basis
  - ClassicalFPP.SectionSix.typeB_invariantForm_eq_coordinateForm
  - ClassicalFPP.SectionSix.typeD_invariantForm_eq_coordinateForm
  - ClassicalFPP.SectionSix.IsBilinearRootProjection
  - ClassicalFPP.SectionSix.orthogonalCoordinateNorm_sub_comm
  - ClassicalFPP.SectionSix.coordinateForm_self_eq_norm
  - ClassicalFPP.SectionSix.bilinearRootProjection_of_scaled_coordinateForm
  - ClassicalFPP.SectionSix.typeB_positiveInvariantForm_exists_scalar
  - ClassicalFPP.SectionSix.typeD_positiveInvariantForm_exists_scalar
  - ClassicalFPP.SectionSix.typeB_rootProjection_of_invariantForm
  - ClassicalFPP.SectionSix.typeD_rootProjection_of_invariantForm_of_rank_ge_three
  - ClassicalFPP.SectionSix.IsRootSystemProjection
  - ClassicalFPP.SectionSix.rootSystemProjection_of_positive_root_finset
  - ClassicalFPP.SectionSix.orthogonalPositiveLongRoots_rank_two
  - ClassicalFPP.SectionSix.rank_two_coordinate_chamber
  - ClassicalFPP.SectionSix.rank_two_bilinearForm_value
  - ClassicalFPP.SectionSix.rank_two_bilinearForm_sum_root
  - ClassicalFPP.SectionSix.rank_two_bilinearForm_difference_root
  - ClassicalFPP.SectionSix.rank_two_bilinearForm_self
  - ClassicalFPP.SectionSix.rank_two_positive_coefficients
  - ClassicalFPP.SectionSix.rank_two_bilinear_chamber
  - ClassicalFPP.SectionSix.rank_two_projection_component_minima
  - ClassicalFPP.SectionSix.rank_two_rootProjection_of_positive_form
  - ClassicalFPP.SectionSix.empty_rootProjection_eq_source
  - ClassicalFPP.SectionSix.typeD_rootProjection_of_invariantForm
  - ClassicalFPP.SectionSix.positive_root_finset_B_iff
  - ClassicalFPP.SectionSix.positive_root_finset_D_iff
  - ClassicalFPP.SectionSix.typeB_rootSystemProjection_of_invariantForm
  - ClassicalFPP.SectionSix.typeD_rootSystemProjection_of_invariantForm
  - ClassicalFPP.SectionSix.typeD_regularHeight_root_eval
  - ClassicalFPP.SectionSix.typeB_regularHeight_root_eval
  - ClassicalFPP.SectionSix.typeD_actual_invariant_projection
  - ClassicalFPP.SectionSix.typeB_actual_invariant_projection
  - ClassicalFPP.SectionSix.mixed_actual_invariant_contents
  - ClassicalFPP.SectionSix.evenEven_actual_invariant_contents
  - ClassicalFPP.SectionSix.oddOdd_actual_invariant_contents
  - ClassicalFPP.SectionSix.orthogonalPositiveLongRoots
  - ClassicalFPP.SectionSix.orthogonalLongRho
  - ClassicalFPP.SectionSix.orthogonalLongRho_eq
  - ClassicalFPP.SectionSix.orthogonalPositiveShortRoots
  - ClassicalFPP.SectionSix.orthogonal_short_long_disjoint
  - ClassicalFPP.SectionSix.orthogonalShortLongRho
  - ClassicalFPP.SectionSix.orthogonalShortLongRho_eq
  - ClassicalFPP.SectionSix.orthogonalWeightFunctional
  - ClassicalFPP.SectionSix.orthogonalWeightFunctional_basis
  - ClassicalFPP.SectionSix.orthogonalWeightFunctional_longRoot
  - ClassicalFPP.SectionSix.orthogonal_long_chamber_iff
  - ClassicalFPP.SectionSix.orthogonal_short_long_chamber_iff
  - ClassicalFPP.SectionSix.orthogonal_long_chamber_typeD_iff
  - ClassicalFPP.SectionSix.mem_orthogonalPositiveLongRoots_iff
  - ClassicalFPP.SectionSix.mem_orthogonalPositiveShortLongRoots_iff
  - ClassicalFPP.SectionSix.orthogonal_halfSum_of_rootSetD
  - ClassicalFPP.SectionSix.orthogonal_halfSum_of_rootSetB
  - ClassicalFPP.SectionSix.orthogonalRegularHeight
  - ClassicalFPP.SectionSix.orthogonalRegularHeight_positive
  - ClassicalFPP.SectionSix.orthogonalRegularHeight_strictAnti
  - ClassicalFPP.SectionSix.typeDPositiveCartanElement
  - ClassicalFPP.SectionSix.typeBPositiveCartanElement
  - ClassicalFPP.SectionSix.typeD_actual_positive_halfSum
  - ClassicalFPP.SectionSix.typeB_actual_positive_halfSum
  - ClassicalFPP.SectionSix.orthogonalCoordinateNorm
  - ClassicalFPP.SectionSix.IsOrthogonalRootProjection
  - ClassicalFPP.SectionSix.orthogonal_rootProjection_B_of_coordinates
  - ClassicalFPP.SectionSix.orthogonal_rootProjection_D_of_coordinates
  - ClassicalFPP.SectionSix.orthogonalLongRho_coordinates
  - ClassicalFPP.SectionSix.orthogonalShortLongRho_coordinates
  - ClassicalFPP.SectionSix.orthogonal_shifted_weight_D
  - ClassicalFPP.SectionSix.orthogonal_shifted_weight_B
  - ClassicalFPP.SectionSix.mixed_content_root_projection
  - ClassicalFPP.SectionSix.evenEven_content_root_projection
  - ClassicalFPP.SectionSix.orthogonal_compact_shift_D
  - ClassicalFPP.SectionSix.orthogonal_compact_shift_B
  - ClassicalFPP.SectionSix.oddOdd_content_root_projection
  - ClassicalFPP.SectionSix.doubledRealForm
  - ClassicalFPP.SectionSix.realification_real_matrix
  - ClassicalFPP.SectionSix.realMatrixCentralizer
  - ClassicalFPP.SectionSix.unitarySignatureLie
  - ClassicalFPP.SectionSix.mem_unitarySignatureLie_iff
  - ClassicalFPP.SectionSix.orthogonalRotationCentralizer
  - ClassicalFPP.SectionSix.exists_realification_of_commute_J
  - ClassicalFPP.SectionSix.unitaryRotationCentralizerHom
  - ClassicalFPP.SectionSix.unitaryRotationCentralizerHom_bijective
  - ClassicalFPP.SectionSix.unitaryRotationCentralizerEquiv
  - ClassicalFPP.SectionSix.unitaryRotationCentralizerEquiv_apply
  - ClassicalFPP.SectionSix.weightedRotation
  - ClassicalFPP.SectionSix.complexRotationDiagonal
  - ClassicalFPP.SectionSix.commute_weightedRotation_implies_commute_J
  - ClassicalFPP.SectionSix.realification_complex_rotation
  - ClassicalFPP.SectionSix.realification_commute_weightedRotation_iff
  - ClassicalFPP.SectionSix.complexDiagonalCentralizer
  - ClassicalFPP.SectionSix.unitaryWeightedCentralizer
  - ClassicalFPP.SectionSix.orthogonalWeightedCentralizer
  - ClassicalFPP.SectionSix.mem_complexDiagonalCentralizer_iff
  - ClassicalFPP.SectionSix.unitaryWeightedCentralizerHom
  - ClassicalFPP.SectionSix.unitaryWeightedCentralizerHom_bijective
  - ClassicalFPP.SectionSix.unitaryWeightedCentralizerEquiv
  - ClassicalFPP.SectionSix.unitaryWeightedCentralizerEquiv_apply
  - ClassicalFPP.SectionSix.unitaryBlockProductLieRing
  - ClassicalFPP.SectionSix.unitaryBlockProductLieAlgebra
  - ClassicalFPP.SectionSix.unitary_blockDiagonal_iff
  - ClassicalFPP.SectionSix.blockDiagonal_mem_complexDiagonalCentralizer
  - ClassicalFPP.SectionSix.complexDiagonalCentralizer_eq_blockDiagonal
  - ClassicalFPP.SectionSix.unitaryBlocksHom
  - ClassicalFPP.SectionSix.unitaryBlocksHom_bijective
  - ClassicalFPP.SectionSix.unitaryBlockFactorsEquiv
  - ClassicalFPP.SectionSix.unitaryBlockFactorsEquiv_apply
  - ClassicalFPP.SectionSix.orthogonalPositiveBlocksEquiv
  - ClassicalFPP.SectionSix.orthogonalPositiveBlocksEquiv_apply
  - ClassicalFPP.SectionSix.starFormPreservingUnits
  - ClassicalFPP.SectionSix.unitsCentralizer
  - ClassicalFPP.SectionSix.unitarySignatureGroup
  - ClassicalFPP.SectionSix.unitaryWeightedGroup
  - ClassicalFPP.SectionSix.orthogonalWeightedGroup
  - ClassicalFPP.SectionSix.realification_preserves_form_iff
  - ClassicalFPP.SectionSix.unitaryWeightedGroupHom
  - ClassicalFPP.SectionSix.unitaryWeightedGroupHom_bijective
  - ClassicalFPP.SectionSix.unitaryWeightedGroupEquiv
  - ClassicalFPP.SectionSix.unitaryWeightedGroupEquiv_apply
  - ClassicalFPP.SectionSix.complexBlockDiagonalUnitsHom
  - ClassicalFPP.SectionSix.unitary_group_blockDiagonal_iff
  - ClassicalFPP.SectionSix.unitaryBlockGroupHom
  - ClassicalFPP.SectionSix.unitaryBlockGroupHom_bijective
  - ClassicalFPP.SectionSix.unitaryBlockGroupEquiv
  - ClassicalFPP.SectionSix.orthogonalPositiveBlockGroupsEquiv
  - ClassicalFPP.SectionSix.orthogonalPositiveBlockGroupsEquiv_apply
  - ClassicalFPP.SectionSix.realification_complex_basis
  - ClassicalFPP.SectionSix.realification_det
  - ClassicalFPP.SectionSix.unitary_signature_det_normSq
  - ClassicalFPP.SectionSix.unitary_realification_det_one
  - ClassicalFPP.SectionSix.orthogonalWeightedGroup_det_one
  - ClassicalFPP.SectionSix.realLieCentralizer
  - ClassicalFPP.SectionSix.zeroRotationExtension
  - ClassicalFPP.SectionSix.orthogonalMatrixCentralizer
  - ClassicalFPP.SectionSix.commute_zeroRotationExtension_iff
  - ClassicalFPP.SectionSix.zeroRotationExtension_decomposition
  - ClassicalFPP.SectionSix.blockDiagonal_skewAdjoint_iff
  - ClassicalFPP.SectionSix.blockDiagonal_preserves_form_iff
  - ClassicalFPP.SectionSix.weightedRotationInverse
  - ClassicalFPP.SectionSix.weightedRotation_mul_inverse
  - ClassicalFPP.SectionSix.weightedRotation_inverse_mul
  - ClassicalFPP.SectionSix.zeroCentralizerLieHom
  - ClassicalFPP.SectionSix.zeroCentralizerLieHom_bijective
  - ClassicalFPP.SectionSix.zeroCentralizerLieEquiv
  - ClassicalFPP.SectionSix.zeroCentralizerLieEquiv_apply
  - ClassicalFPP.SectionSix.orthogonalMatrixCentralizerGroup
  - ClassicalFPP.SectionSix.realBlockDiagonalUnitsHom
  - ClassicalFPP.SectionSix.zeroCentralizerGroupHom
  - ClassicalFPP.SectionSix.zeroCentralizerGroupHom_bijective
  - ClassicalFPP.SectionSix.zeroCentralizerGroupEquiv
  - ClassicalFPP.SectionSix.zeroCentralizerGroupEquiv_apply
  - ClassicalFPP.SectionSix.realLieProductEquiv
  - ClassicalFPP.SectionSix.fullRotationForm
  - ClassicalFPP.SectionSix.fullRotationOperator
  - ClassicalFPP.SectionSix.orthogonalAllBlocksLieEquiv
  - ClassicalFPP.SectionSix.orthogonalAllBlocksLieEquiv_apply
  - ClassicalFPP.SectionSix.orthogonalAllBlocksGroupEquiv
  - ClassicalFPP.SectionSix.orthogonalAllBlocksGroupEquiv_apply
  - ClassicalFPP.SectionSix.blockDiagonal_det_ne_zero
  - ClassicalFPP.SectionSix.orthogonalAllBlocksGroupEquiv_det
  - ClassicalFPP.SectionSix.fullCentralizer_det_eq_zeroBlock_det
  - ClassicalFPP.SectionSix.realSpecialOrthogonalGroup
  - ClassicalFPP.SectionSix.mem_realSpecialOrthogonalGroup_iff
  - ClassicalFPP.SectionSix.specialOrthogonalMatrixCentralizerGroup
  - ClassicalFPP.SectionSix.specialOrthogonalAllBlocksHom
  - ClassicalFPP.SectionSix.specialOrthogonalAllBlocksHom_bijective
  - ClassicalFPP.SectionSix.specialOrthogonalAllBlocksEquiv
  - ClassicalFPP.SectionSix.specialOrthogonalAllBlocksEquiv_apply
  - ClassicalFPP.SectionSix.rotationPositiveLevels
  - ClassicalFPP.SectionSix.RotationPositiveLevel
  - ClassicalFPP.SectionSix.RotationLevelIndex
  - ClassicalFPP.SectionSix.RotationPositiveIndex
  - ClassicalFPP.SectionSix.RotationZeroIndex
  - ClassicalFPP.SectionSix.RotationZeroSpaceIndex
  - ClassicalFPP.SectionSix.RotationNormalIndex
  - ClassicalFPP.SectionSix.rotationPositiveLevelFintype
  - ClassicalFPP.SectionSix.rotationLevelIndexFintype
  - ClassicalFPP.SectionSix.rotationPositiveLevel_pos
  - ClassicalFPP.SectionSix.rotationZeroIndex_value
  - ClassicalFPP.SectionSix.rotationPositiveIndex_value
  - ClassicalFPP.SectionSix.rotationPositiveIndex_val_injective
  - ClassicalFPP.SectionSix.rotationZero_ne_positive
  - ClassicalFPP.SectionSix.rotationNormalIndexMap
  - ClassicalFPP.SectionSix.rotationNormalIndexMap_injective
  - ClassicalFPP.SectionSix.rotationNormalIndexMap_surjective
  - ClassicalFPP.SectionSix.rotationNormalIndexEquiv
  - ClassicalFPP.SectionSix.rotation_operator_normal_coordinates
  - ClassicalFPP.SectionSix.rotationZeroForm
  - ClassicalFPP.SectionSix.rotationLevelForm
  - ClassicalFPP.SectionSix.rotation_form_normal_coordinates
  - ClassicalFPP.SectionSix.signaturePlaneReorder
  - ClassicalFPP.SectionSix.signatureZeroAxisForm
  - ClassicalFPP.SectionSix.signaturePlaneSign
  - ClassicalFPP.SectionSix.signatureRotationMatrix_merged_planes
  - ClassicalFPP.SectionSix.realSignatureForm_merged_planes
  - ClassicalFPP.SectionSix.signatureLevelIndexEquiv
  - ClassicalFPP.SectionSix.signature_rotation_level_coordinates
  - ClassicalFPP.SectionSix.signature_form_level_coordinates
  - ClassicalFPP.SectionSix.realMatrixReindex_transpose
  - ClassicalFPP.SectionSix.realMatrixReindex_skew_iff
  - ClassicalFPP.SectionSix.realMatrixReindex_commute_iff
  - ClassicalFPP.SectionSix.realMatrixReindex_preserves_form_iff
  - ClassicalFPP.SectionSix.realMatrixReindex_centralizer_iff
  - ClassicalFPP.SectionSix.orthogonalCentralizerReindexHom
  - ClassicalFPP.SectionSix.orthogonalCentralizerReindexHom_bijective
  - ClassicalFPP.SectionSix.orthogonalCentralizerReindexEquiv
  - ClassicalFPP.SectionSix.orthogonalCentralizerGroupReindexHom
  - ClassicalFPP.SectionSix.orthogonalCentralizerGroupReindexHom_bijective
  - ClassicalFPP.SectionSix.orthogonalCentralizerGroupReindexEquiv
  - ClassicalFPP.SectionSix.signatureCentralizerLieEquiv
  - ClassicalFPP.SectionSix.signatureCentralizerGroupEquiv
  - ClassicalFPP.SectionSix.orthogonalLongRoots_empty_of_rank_le_one
  - ClassicalFPP.SectionSix.orthogonalShortRoots_empty_rank_zero
  - ClassicalFPP.SectionSix.orthogonal_rootProjection_D_rank_le_one
  - ClassicalFPP.SectionSix.orthogonal_rootProjection_B_rank_zero
  - ClassicalFPP.SectionSix.orthogonalLongRho_zero_of_rank_le_one
  - ClassicalFPP.SectionSix.orthogonalShortLongRho_zero_rank_zero
  - ClassicalFPP.SectionSix.half_integral_content
  - ClassicalFPP.SectionSix.content_projection
  - ClassicalFPP.SectionSix.projection_unique
  - ClassicalFPP.SectionSix.typeD_projection
  - ClassicalFPP.SectionSix.typeD_with_zero_projection
  - ClassicalFPP.SectionSix.unitary_rawContent_shift
  - ClassicalFPP.SectionSix.strict_compact_boundary
  - ClassicalFPP.SectionSix.terminal_odd_positive
  - ClassicalFPP.SectionSix.mixed_zero_interface
  - ClassicalFPP.SectionSix.retainedRank_bounds
  - ClassicalFPP.SectionSix.retained_weight_bound
  - ClassicalFPP.SectionSix.residual_dimension
  - ClassicalFPP.SectionSix.residual_row_shape
  - ClassicalFPP.SectionSix.original_residual_sites
  - ClassicalFPP.SectionSix.retained_second_rawContent
  - ClassicalFPP.SectionSix.retained_pair_rawContent
  - ClassicalFPP.SectionSix.original_second_row_split
  - ClassicalFPP.SectionSix.original_pair_parameters
  - ClassicalFPP.SectionSix.original_pair_position_bounds
  - ClassicalFPP.SectionSix.original_pair_offset_bounds
  - ClassicalFPP.SectionSix.original_unmatched_rawContent
  - ClassicalFPP.SectionSix.original_unmatched_enumeration
  - ClassicalFPP.SectionSix.matrixTheta_eq_neg_iff
  - ClassicalFPP.SectionSix.mem_positiveNoncompactMatrices_iff
  - ClassicalFPP.SectionSix.nilradicalCartanAction_eq_bracket
  - ClassicalFPP.SectionSix.orthogonalGradingAction_entry
  - ClassicalFPP.SectionSix.mem_orthogonalPositivePart_iff
  - ClassicalFPP.SectionSix.noncompact_nilradical_identification
  - ClassicalFPP.SectionSix.nilradicalReflection_anti_commute
  - ClassicalFPP.SectionSix.residual_determinant_weight_zero
  - ClassicalFPP.SectionSix.noncompact_lieAction_inclusion
  - ClassicalFPP.SectionSix.noncompact_lieAction_bracket
  - ClassicalFPP.SectionSix.bottomLayer_residual_shift_zero
  - ClassicalFPP.SectionSix.eigenspace_sum_map
  - ClassicalFPP.SectionSix.eigenspace_sum_mem_iff
  - ClassicalFPP.SectionSix.cartan_noncompact_iff_complexTheta_neg
  - ClassicalFPP.SectionSix.orthogonal_coordinates_radical
  - ClassicalFPP.SectionSix.orthogonal_coordinates_noncompact
  - ClassicalFPP.SectionSix.orthogonal_coordinates_noncompact_radical
  - ClassicalFPP.SectionSix.orthogonalNilradicalCoordinateMap_bijective
  - ClassicalFPP.SectionSix.orthogonalNilradicalCoordinateEquiv_val
  - ClassicalFPP.SectionSix.orthogonal_bottomLayer_shift_zero
  - ClassicalFPP.SectionSix.compactPairBasis_inverse_mul
  - ClassicalFPP.SectionSix.compactPairBasis_mul_inverse
  - ClassicalFPP.SectionSix.compactRowBasis_congruence
  - ClassicalFPP.SectionSix.orthogonalFormCongruence_val
  - ClassicalFPP.SectionSix.orthogonalFormCongruence_val_of_inverse
  - ClassicalFPP.SectionSix.orthogonalCompactBasis_inverse_mul
  - ClassicalFPP.SectionSix.orthogonalCompactBasis_mul_inverse
  - ClassicalFPP.SectionSix.orthogonalCompactBasis_congruence
  - ClassicalFPP.SectionSix.orthogonalCompactLieEquiv_val
  - ClassicalFPP.SectionSix.orthogonalCompactLieEquiv_theta
  - ClassicalFPP.SectionSix.orthogonalSignatureCartan_eq_neg_transpose
  - ClassicalFPP.SectionSix.realOrthogonalInclusion_mem
  - ClassicalFPP.SectionSix.matrixPart_mem_orthogonal
  - ClassicalFPP.SectionSix.orthogonal_matrix_eq_real_add_imag
  - ClassicalFPP.SectionSix.orthogonalComplexificationMap_bijective
  - ClassicalFPP.SectionSix.orthogonalComplexificationEquiv_tmul
  - ClassicalFPP.SectionSix.orthogonalComplexificationEquiv_part
  - ClassicalFPP.SectionSix.compactPairGrading_eq_imaginary_rotation
  - ClassicalFPP.SectionSix.compactRowGrading_basis
  - ClassicalFPP.SectionSix.signatureRotationMatrix_mem
  - ClassicalFPP.SectionSix.signatureGradingMatrix_diagonalization
  - ClassicalFPP.SectionSix.signatureRealCartan_eq_neg_transpose
  - ClassicalFPP.SectionSix.signatureRealCartan_involutive
  - ClassicalFPP.SectionSix.signatureComplexificationEquiv_cartan
  - ClassicalFPP.SectionSix.signaturePairedComplexificationEquiv_grading
  - ClassicalFPP.SectionSix.signaturePairedComplexificationEquiv_theta
  - ClassicalFPP.SectionSix.signature_bottomLayer_shift_zero
  - ClassicalFPP.SectionSix.zero_grading_noncompact_nilradical
  - ClassicalFPP.SectionSix.compact_cutoff_shift_zero
  - ClassicalFPP.SectionSix.original_cutoff_shift_zero
  - ClassicalFPP.SectionSix.original_cutoff_shift_zero_on_span
  - ClassicalFPP.SectionSix.lieSpan_le_complementary_span
  - ClassicalFPP.SectionSix.negative_span_le_initial_sup_lower
  - ClassicalFPP.SectionSix.invariant_subspace_eq_extremal_eigenspace
  - ClassicalFPP.SectionSix.gradingCentralizer
  - ClassicalFPP.SectionSix.gradingEigenspace
  - ClassicalFPP.SectionSix.positive_grading_annihilates_maximal_eigenspace
  - ClassicalFPP.SectionSix.maximal_eigenspace_levi_irreducible
  - ClassicalFPP.SectionSix.central_eigenspace_eq_top
  - ClassicalFPP.SectionSix.central_action_on_grading_eigenspace
  - ClassicalFPP.SectionSix.orthogonal_borel_le_centralizer_sup_positive
  - ClassicalFPP.SectionSix.orthogonal_maximal_eigenspace_levi_irreducible
  - ClassicalFPP.SectionSix.orthogonal_gradingCentralizer_entry_eq_zero
  - ClassicalFPP.SectionSix.orthogonal_diagonal_mem_gradingCentralizer
  - ClassicalFPP.SectionSix.orthogonal_level_diagonal_central
  - ClassicalFPP.SectionSix.orthogonal_maximal_eigenspace_fixed_diagonal
  - ClassicalFPP.SectionSix.orthogonal_highest_eigenspace_fixed_diagonal
  - ClassicalFPP.SectionSix.pairedCartanCoordinate
  - ClassicalFPP.SectionSix.pairedCartanCoordinate_antisymmetric
  - ClassicalFPP.SectionSix.pairedCartanCoordinate_constant_on_levels
  - ClassicalFPP.SectionSix.orthogonal_highest_eigenspace_plane_character
  - ClassicalFPP.SectionSix.restriction_irreducible_of_scalar_complement
  - ClassicalFPP.SectionSix.orthogonalRealGradingElement
  - ClassicalFPP.SectionSix.orthogonalResidualLevi
  - ClassicalFPP.SectionSix.orthogonal_centralizer_residual_decomposition
  - ClassicalFPP.SectionSix.orthogonal_maximal_eigenspace_residual_irreducible
  - ClassicalFPP.SectionSix.orthogonal_highest_eigenspace_residual_irreducible
  - ClassicalFPP.SectionSix.OrthogonalZeroIndex
  - ClassicalFPP.SectionSix.orthogonalZeroIndexFintype
  - ClassicalFPP.SectionSix.orthogonalZeroOpposite
  - ClassicalFPP.SectionSix.orthogonalZeroOpposite_involutive
  - ClassicalFPP.SectionSix.orthogonalResidual_matrix_mul
  - ClassicalFPP.SectionSix.orthogonalResidualCompression
  - ClassicalFPP.SectionSix.orthogonalResidualCompression_injective
  - ClassicalFPP.SectionSix.orthogonalResidualCompression_surjective
  - ClassicalFPP.SectionSix.orthogonalResidualLieEquiv
  - ClassicalFPP.SectionSix.orthogonalResidualLieEquiv_apply
  - ClassicalFPP.SectionSix.orthogonalResidualLieEquiv_symm_apply
  - ClassicalFPP.SectionSix.orthogonalResidualInclusion
  - ClassicalFPP.SectionSix.orthogonalResidualInclusion_apply
  - ClassicalFPP.SectionSix.orthogonalResidualInclusion_off_zero
  - ClassicalFPP.SectionSix.orthogonalResidualInclusion_rootVector
  - ClassicalFPP.SectionSix.zeroExtendDiagonal
  - ClassicalFPP.SectionSix.zeroExtendDiagonal_antisymmetric
  - ClassicalFPP.SectionSix.orthogonalResidualInclusion_diagonal
  - ClassicalFPP.SectionSix.gradingCentralizerEigenspace
  - ClassicalFPP.SectionSix.lieModule_irreducible_comp_surjective
  - ClassicalFPP.SectionSix.orthogonalResidualAction
  - ClassicalFPP.SectionSix.orthogonalResidualAction_apply
  - ClassicalFPP.SectionSix.orthogonalResidualAction_rootVector
  - ClassicalFPP.SectionSix.orthogonalResidualAction_positive_annihilation
  - ClassicalFPP.SectionSix.orthogonalResidualAction_diagonal_eigenline
  - ClassicalFPP.SectionSix.orthogonalResidualAction_coordinate_weight
  - ClassicalFPP.SectionSix.orthogonalResidualOrder_antisymmetric
  - ClassicalFPP.SectionSix.orthogonalResidualOrder_injective
  - ClassicalFPP.SectionSix.orthogonalResidualSpace_irreducible
  - ClassicalFPP.SectionSix.exists_orthogonalLie_embedding_into_compact_highest_line
  - ClassicalFPP.SectionSix.pairedHeight_involutive
  - ClassicalFPP.SectionSix.exists_ordered_paired_equiv
  - ClassicalFPP.SectionSix.retained_content_bound
  - ClassicalFPP.SectionSix.retained_exterior_content_gap
  - ClassicalFPP.SectionSix.complete_content_blocks
  - ClassicalFPP.SectionSix.zero_content_retained
  - ClassicalFPP.SectionSix.axisCharacter_eq_iff
  - ClassicalFPP.SectionSix.axisCharacterSpace_finrank_below_middle
  - ClassicalFPP.SectionSix.axisCharacterSpace_eq_span_middle
  - ClassicalFPP.SectionSix.middleHodgeCoefficient_sign
  - ClassicalFPP.SectionSix.middleHodge_square
  - ClassicalFPP.SectionSix.middleHodge_axis_commutes
  - ClassicalFPP.SectionSix.middle_signed_character_space
  - ClassicalFPP.SectionSix.middle_signed_character_multiplicity_one
  - ClassicalFPP.SectionSix.exterior_insertion_ne_zero
  - ClassicalFPP.SectionSix.exterior_contraction_first_ne_zero
  - ClassicalFPP.SectionSix.independent_axes_sum_ne_zero
  - ClassicalFPP.SectionSix.sphereMultiplier_hasDerivAt
  - ClassicalFPP.SectionSix.sphere_end_half_sum
  - ClassicalFPP.SectionSix.sphere_normalized_scalar
  - ClassicalFPP.SectionSix.sphere_end_scalar
  - ClassicalFPP.SectionSix.local_degree_bound
  - ClassicalFPP.SectionSix.exists_moving_line
  - ClassicalFPP.SectionSix.ordinary_gap_bounds
  - ClassicalFPP.SectionSix.typeB_residual_difference
  - ClassicalFPP.SectionSix.typeD_residual_difference
---
# Orthogonal contents, residual compact rows and exterior operations in Section 6

The assertions below are supporting results for Lemmas 6.1 and 6.3, Propositions 6.2 and 6.4, and the integral orthogonal conclusion. The full representation-theoretic statements remain open.

**Definitions.** Let $a,b,\epsilon,\delta$ be nonnegative integers. For nonnegative integral rows $\alpha=(\alpha_1,\ldots,\alpha_a)$ and $\beta=(\beta_1,\ldots,\beta_b)$, define
$$
y_i=\alpha_i+2(a-i)+\epsilon,\qquad z_j=\beta_j+2(b-j)+\delta.
$$
Let $\mathcal S$ be the multiset of these sites. For $B\in\mathbb N$, let $n_<(B)$ denote the number of sites strictly smaller than $B$, counted with multiplicity, and let $m(B)$ denote the multiplicity of $B$. For $\kappa\in\mathbb R$, put
$$
d_\kappa(B)=B-\kappa-n_<(B)-\frac{\max(m(B)-1,0)}2,\qquad
c_\kappa(B)=\max(0,d_\kappa(B)).
$$
For integral orthogonal rows, $\kappa=(\epsilon+\delta)/2$. A common shift $t$ of both rows adds $t$ to every untruncated content and is represented by replacing $\kappa$ by $\kappa-t$.

**Proposition 1.** Suppose that both rows are decreasing. Arrange the $N=a+b>0$ sites as $B_1\geq\cdots\geq B_N$ and put
$$
A_i=B_i-(N-1)-\kappa+(i-1),\qquad p_i=c_\kappa(B_i).
$$
Then $p_1\geq\cdots\geq p_N\geq0$, and for every decreasing nonnegative real vector $w$,
$$
\sum_i(p_i-A_i)^2+\sum_i(w_i-p_i)^2\leq\sum_i(w_i-A_i)^2.
$$
In particular, $p$ is the unique nearest point to $A$ in the nonnegative decreasing chamber. If $A_N\geq0$, then $p$ also minimizes distance in the type $D$ chamber. Adjoining a zero coordinate to $A$ and $p$ likewise gives the type $D$ projection when the additional shifted coordinate is zero.

**Proof.** Each row has spacing at least two. Thus sites two or more positions apart in the merged ordering have difference at least two. Equal adjacent sites are averaged; the resulting coordinates are decreasing. Truncation at zero preserves this order. The half-tie corrections and the negative truncated coordinates give nonpositive scalar products with every displacement toward the chamber. Expanding the squared distances gives the displayed inequality and proves uniqueness. For the first type $D$ assertion, replacing the last coordinate of a comparison vector by its absolute value decreases its distance from $A_N\geq0$. For the assertion with an additional zero, the preceding coordinates are nonnegative, and the squared distance in the last coordinate is nonnegative. This completes the proof. $\square$

**Proposition 2.** If $C<B$ are sites, then
$$
d_\kappa(B)-d_\kappa(C)\leq B-C-\frac{m(B)+m(C)}2,
\qquad c_\kappa(B)-c_\kappa(C)\leq B-C-1.
$$
Consequently, equal consecutive entries of either compact row have content difference at most one. A content difference greater than one therefore implies a strict compact inequality.

If $\delta\in\{0,1\}$ and an odd row with $\epsilon=1$ ends in zero, positive content at the terminal site is possible only when $\delta=0$, the other row has no site at most one, and the terminal content is $1/2$.

In mixed parity, if $B=C+2$ and $d_{1/2}(C)\leq0$, then $d_{1/2}(B)\leq1/2$, including tied endpoints.

**Proof.** The sites strictly below $B$ include all sites below $C$ and all $m(C)$ copies of $C$. Substitution proves the first inequality; truncation and $m(B),m(C)\geq1$ prove the second. At an odd terminal zero, the exact raw content is
$$
1-\frac{1+\delta}{2}-n_{\beta,<}(1)-\frac{m_\beta(1)}2.
$$
Positivity forces $\delta=0$ and both counts to vanish. For the final assertion, a single site in mixed parity has strictly half-integral raw content. Its nonpositive content is therefore at most $-1/2$. If either endpoint is tied, the first displayed bound is at most $1/2$. These alternatives prove the assertion. $\square$

**Proposition 3.** Let $u,v$ be the numbers of terminal zeros in the two rows, and suppose $2v+\delta\leq2u+\epsilon$. Let $s$ be the number of second-row sites strictly below $2u+\epsilon$. Then
$$
v\leq s\leq b,\qquad 2s+\delta\leq2u+\epsilon.
$$
Put $d=2u+\epsilon-(2s+\delta)$. The retained second row is decreasing and each of its entries is at most $d+1$. Its entries have the form
$$
(l_1,\ldots,l_r,1^j,0^w),\qquad d+1\geq l_1\geq\cdots\geq l_r\geq2,
\qquad r+j+w=s.
$$
The original site multiset is the sum of the two discarded prefixes, the zero first row of length $u$, and this retained second row, with their original parities and sites. The discarded first-row sites are at least $2u+\epsilon+1$; the discarded second-row sites are at least $2u+\epsilon$. For $\epsilon\in\{0,1\}$, every retained second-row coordinate $k$ has raw content $(k-1)/2$. If $k>0$ and its site is $X$, there is a site $B$ of the first zero string such that $X=B$ or $X=B+1$ and both original raw contents equal $(k-1)/2$.

**Proof.** The site cutoff selects a terminal subrow because each row of sites is decreasing. It contains the second zero tail by the dimension inequality. If its first compact coordinate is positive, the cutoff gives $2s+\delta\leq2u+\epsilon$; if that coordinate is zero, the same assertion follows from $s\leq v$. Applying the cutoff again to the first retained coordinate gives its bound $d+1$. Dominance gives the same bound for the entire retained row. The entries at least two, equal to one, and equal to zero form the three consecutive intervals in the displayed row. Splitting each original row at the cutoff gives the asserted multiset equality and exterior inequalities.

For $X<2u+\epsilon$, the first zero string satisfies
$$
2n_{\alpha,<}(X)+m_\alpha(X)+\epsilon=X+1.
$$
The second-row count below its own site is its original row index counted from the end. Substitution into the raw content formula gives $(k-1)/2$. For $k>0$, put $B=2\lfloor(X-\epsilon)/2\rfloor+\epsilon$. Then $B$ is a site of the first zero string and $X-B\in\{0,1\}$. If $X=B+1$, each of $B,X$ is single, because neither row contains consecutive sites. Their raw contents are equal. This completes the proof. $\square$

**Proposition 4.** Let $(e_i)_{i\in A}$ be a basis of a complex vector space $W$. Exterior multiplication by $e_i$ is nonzero on an exterior product of distinct basis vectors omitting $e_i$, and vanishes if the product contains $e_i$. Contraction by the dual coordinate $e_i^*$ is nonzero on a product beginning with $e_i$ and otherwise omitting $e_i$, and vanishes on a product omitting $e_i$. A complementary tensor annihilated by the chosen operation cannot cancel its nonzero value on the first tensor.

If $A$ is finite, $E$ is a complex vector space, $c_i\in\mathbb C$, and $w_i\in E$, then
$$
c_i\ne0,\quad w_i\ne0\quad\Longrightarrow\quad
\sum_{j\in A}c_j e_j\otimes w_j\ne0.
$$

**Proof.** Pairing an exterior product of distinct basis vectors with the corresponding product of dual coordinates gives determinant one. The contraction and exterior multiplication identities therefore give the first assertions, including their vanishing statements. For the tensor sum, apply $e_i^*\otimes1$ to obtain $c_iw_i\ne0$. This completes the proof. $\square$

**Proposition 5.** For $d,x,s\in\mathbb R$, define
$$
M_{d,x,s}(t)=(\cosh t-s\sinh t)^{-x-d/2}.
$$
Then $M_{d,x,s}'(0)=(x+d/2)s$. If $d$ is a nonnegative integer, the Lorentz algebra with $d+1$ spatial coordinates has positive adjoint eigenspaces with root half-sum $d/2$. For two linear actions with the stated constant-vector coefficients, normalization on the constant vector and intertwining give the scalar $(d/2-x)/(d/2+x)$ on the linear vector whenever $x+d/2\ne0$. For $d\geq0$ and $x>d/2$, this scalar is nonzero, negative, and regular throughout $x+v$, $v\geq0$.

**Proof.** The derivative of the denominator at zero is $-s$, and its value is one. The power rule gives the derivative. The root half-sum follows from the actual positive Lorentz adjoint eigenspaces. Applying the intertwining identity to the constant vector and dividing by $x+d/2$ gives the scalar. Its numerator is negative and its denominator positive on the indicated ray. This completes the proof. $\square$

The remaining proved numerical assertions give the two-line degree bound $t\leq2$, the line-plane bound $t\leq l+1$, their integral degree alternatives, and the four strict deformation inequalities along the entire nonnegative ray. For the residual spectrum consisting of the fixed compact string, real-line exponents, and plane coordinates $y_a+(l_a-1)/2$ and $|y_a-(l_a-1)/2|$, a spectral gap of width greater than one has a moving real line whenever all plane upper endpoints are low. In type $B$, the fixed coordinate $1/2$ excludes odd residual difference greater than one; in type $D$, the fixed zero excludes positive even residual difference when the spectrum has no zero.

**Proposition 6.** Retain the notation of Proposition 3. A content block is the multiset of all sites with a given truncated content. Every retained content is at most $d/2$, and every retained content is strictly smaller than every exterior content. Consequently the retained sites form a union of entire content blocks and include all sites of content zero.

**Proof.** Adjoin the next site $C=2u+\epsilon$ to the first zero string. The enlarged zero row and retained second row are dominant compact rows. Their content at $C$ is $d/2$. Since exterior sites do not affect the counts at a retained site, monotonicity of contents gives the upper bound.

Let $T$ be the greatest retained site and $B$ the least exterior site, assuming both multisets are nonempty. No original site lies strictly between $T$ and $B$. If $m(T),m(B)$ denote their multiplicities, then
$$
d_\kappa(B)-d_\kappa(T)=B-T-\frac{m(B)+m(T)}2.
$$
Each multiplicity is at most two. If $B=C$, the site $B$ is single, $d>0$, and $T+2\leq B$. If $B>C$ and $T=C-1$, the site $T$ is single and again $T+2\leq B$. In every other case $T+3\leq B$. Thus the raw content difference is at least $1/2$ in all cases. The first exterior raw content is positive: it equals $d/2$ at $B=C$, and is at least $(d+1)/2$ when $B>C$. Truncating at zero therefore preserves strict separation. Monotonicity gives separation for all retained and exterior sites. Positivity of every exterior content also proves the assertion concerning content zero. This completes the proof. $\square$

**Proposition 7.** Let $A$ be a finite linearly ordered set of cardinality $f$, and let $(e_i)_{i\in A}$ be the coordinate basis of $\mathbb C^A$. Define
$$
H=\{(s_i)_{i\in A}:s_i\in\{1,-1\},\ \prod_{i\in A}s_i=1\},\qquad
\chi_S(s)=\prod_{i\in S}s_i\quad(S\subseteq A).
$$
The group $H$ acts diagonally on $\mathbb C^A$ and hence on its exterior powers. For $|S|=j$, let $e_S$ denote the exterior product of its coordinate vectors in increasing order. For a character $\chi$ of $H$, its character space in an $H$-representation $V$ is
$$
V[\chi]=\{w\in V:s\cdot w=\chi(s)w\text{ for every }s\in H\}.
$$
Then $\chi_S=\chi_T$ if and only if $S=T$ or $S=T^c$. If $2j<f$, then
$$
\left(\bigwedge^j\mathbb C^A\right)[\chi_S]=\mathbb C e_S.
$$
If $f=2j>0$, let $\omega$ be the ordered volume form, normalized by $\omega(e_A)=1$, and define the Hodge operator by
$$
*e_S=c_S e_{S^c},\qquad c_S=\omega(e_S\wedge e_{S^c}).
$$
Then $*^2=(-1)^{j^2}$, the operator $*$ commutes with $H$, and
$$
\left(\bigwedge^j\mathbb C^A\right)[\chi_S]=\mathbb C e_S+\mathbb C e_{S^c}.
$$
For every $\zeta\in\mathbb C$ with $\zeta^2=(-1)^{j^2}$,
$$
\left(\bigwedge^j\mathbb C^A\right)[\chi_S]\cap\ker(*-\zeta)
=\mathbb C\bigl(e_S+(c_S/\zeta)e_{S^c}\bigr).
$$
In particular, each of these simultaneous eigenspaces has dimension one.

**Proof.** Reflection in two axes belongs to $H$. Equality of the characters on all such reflections forces the membership functions of $S,T$ either to agree everywhere or to be complementary everywhere. Conversely, complementary characters agree because the determinant is one. The exterior basis vector $e_T$ has character $\chi_T$. If $|S|=|T|=j$ and $2j<f$, the complementary alternative is excluded by cardinality. At middle degree, exactly the two complementary basis vectors remain.

The coefficient $c_S$ is the sign of the permutation which sorts $S$ followed by $S^c$. Thus $c_S^2=1$. Graded commutativity gives $c_Sc_{S^c}=(-1)^{j^2}$ and proves the asserted square of $*$. Complementary characters agree, so $*$ commutes with $H$. Finally, for $w=a e_S+b e_{S^c}$, the equation $*w=\zeta w$ gives $b=a c_S/\zeta$. The displayed spanning vector has $e_S$-coordinate one and is therefore nonzero. This completes the proof. $\square$

**Proposition 8.** Suppose the hypotheses of Proposition 3 hold and $\epsilon,\delta\in\{0,1\}$. Put
$$
q_0=\max(0,\delta-\epsilon),\qquad \sigma=|\epsilon-\delta|,\qquad
m=u-s-q_0,\qquad P=u-v-q_0.
$$
Read the positive retained second-row entries from the end, and denote them by $k_i$, $1\leq i\leq s-v$. Define
$$
t_i=i+\left\lfloor\frac{k_i-\sigma}{2}\right\rfloor,\qquad
e_i=k_i-\sigma-2\left\lfloor\frac{k_i-\sigma}{2}\right\rfloor,\qquad
B_t=2(v+q_0+t-1)+\epsilon.
$$
Then $t_1<\cdots<t_{s-v}$, $i\leq t_i\leq i+m$, $e_i\in\{0,1\}$, and the original site of $k_i$ is $B_{t_i}+e_i$. For $1\leq t\leq P$ with $t\notin\{t_i\}$,
$$
d_{(\epsilon+\delta)/2}(B_t)
=\frac{\sigma}{2}+t-1-\#\{i:t_i<t\}.
$$
There are exactly $m$ such unmatched positions. In increasing order, their original truncated contents are
$$
\frac{\sigma}{2},\ \frac{\sigma}{2}+1,\ldots,\frac{\sigma}{2}+m-1.
$$
Since $d=2m+\sigma$, the last content is $d/2-1$ when $m>0$.

**Proof.** The positive retained entries are weakly increasing in this ordering. The formula for $t_i$ therefore gives strict increase. Proposition 3 gives $1\leq k_i\leq d+1$, which implies $i\leq t_i\leq i+m$. Euclidean division by two proves the formulas for $e_i$ and the original sites.

Fix an unmatched position $t$. The site $B_t$ occurs once in the first zero string. Every discarded site is larger than $B_t$. All $v$ sites of the second zero tail are smaller than $B_t$. A positive retained second-row site is smaller than $B_t$ if and only if its paired position is smaller than $t$, and no such site equals $B_t$. Substitution in the raw content formula proves the displayed identity.

Strict increase gives $s-v$ distinct paired positions in $\{1,\ldots,P\}$. Thus the complement has cardinality $P-(s-v)=m$. If $t$ is its $j$th member, then $t-\#\{i:t_i<t\}=j$. Its raw content is consequently $\sigma/2+j-1\geq0$, so truncation leaves it unchanged. This completes the proof. $\square$

**Proposition 9.** Let $J$ be a finite set, let $i\mapsto\bar i$ be an involution of $J$, and let $a:J\to\mathbb R$ satisfy $a_{\bar i}=-a_i$. Let $c:J\to\{0,1\}$ satisfy $c_{\bar i}=c_i$. Define
$$
Q_{ij}=\mathbf1_{\bar i=j},\qquad
\mathfrak g=\{M\in\operatorname{Mat}_J(\mathbb C):M^tQ+QM=0\},\qquad
\theta(M)_{ij}=(-1)^{c_i+c_j}M_{ij}.
$$
Put $A=\operatorname{diag}(a_i)$ and
$$
\mathfrak u=\sum_{\operatorname{Re}z>0}\ker(\operatorname{ad}(A)-z),\qquad
V=\mathfrak u\cap\ker(\theta+1).
$$
Then
$$
V=\{M:M_{\bar j,\bar i}=-M_{ij},\quad
M_{ij}=0\text{ if }a_i\leq a_j\text{ or }c_i=c_j\}.
$$
For every $d:J\to\mathbb C$ satisfying $d_{\bar i}=-d_i$ and $d_i=0$ whenever $a_i\ne0$, the operator
$$
T_d:V\longrightarrow V,\qquad T_d(M)=[\operatorname{diag}(d_i),M],
$$
has trace zero.

**Proof.** The skew-adjoint condition is equivalent to $M_{\bar j,\bar i}=-M_{ij}$. Moreover,
$$
[A,M]_{ij}=(a_i-a_j)M_{ij}.
$$
Every strictly positive adjoint eigenvector therefore vanishes when $a_i\leq a_j$. Conversely, every skew-adjoint matrix with this vanishing property is the sum
$$
M=\frac12\sum_{i,j}M_{ij}\bigl(E_{ij}-E_{\bar j,\bar i}\bigr),
$$
where $E_{ij}$ denotes the matrix unit. Each nonzero summand has strictly positive adjoint eigenvalue $a_i-a_j$. The equation $\theta(M)=-M$ is equivalent to vanishing on entries with $c_i=c_j$. These observations establish the asserted description of $V$ and show that $T_d$ preserves $V$.

Define $r(i)=\bar i$ when $a_i=0$ and $r(i)=i$ otherwise. The map $r$ is an involution, commutes with $i\mapsto\bar i$, and preserves $a$ and $c$. Hence $R(M)_{ij}=M_{r(i),r(j)}$ defines a linear involution of $V$. The assumptions on $d$ give $d_{r(i)}=-d_i$, so $RT_d=-T_dR$. Consequently $RT_dR^{-1}=-T_d$. Invariance of trace under conjugation yields $\operatorname{tr}(T_d)=-\operatorname{tr}(T_d)$, and therefore $\operatorname{tr}(T_d)=0$. This completes the proof. $\square$

**Proposition 10.** Let $G$ be an algebraic real reductive group with complexified Lie algebra $\mathfrak g$, Cartan involution $\theta$, and a $\theta$-stable parabolic subalgebra $\mathfrak q=\mathfrak l+\mathfrak u$. Suppose a grading element $H$ defines $\mathfrak u$ as the sum of the adjoint eigenspaces with strictly positive real eigenvalue. Retain the notation of Proposition 9 for the paired orthogonal Lie algebra, denoting that Lie algebra by $\mathfrak g_Q$. Suppose a complex Lie algebra isomorphism
$$
F:\mathfrak g\longrightarrow\mathfrak g_Q
$$
satisfies $F(H)=A$ and $F\theta=\theta_QF$, where $\theta_Q$ is the matrix involution of Proposition 9. Put $\mathfrak p=\ker(\theta+1)$. Then restriction of $F$ gives a linear isomorphism
$$
\mathfrak u\cap\mathfrak p\ \simeq\ V.
$$
Let $\mathfrak t\subseteq\mathfrak l\cap\ker(\theta-1)$ be a compact Cartan subalgebra. Define the noncompact determinant weight on $\mathfrak t$ by
$$
\nu(T)=\operatorname{tr}\left(d\rho(T)\bigm|_{\mathfrak u\cap\mathfrak p}\right),
$$
where $\rho$ is the rational adjoint action of the compact Levi group. If $T\in\mathfrak t$ satisfies $F(T)=\operatorname{diag}(d_i)$ with $d_{\bar i}=-d_i$ and $d_i=0$ for $a_i\ne0$, then $\nu(T)=0$. In particular, the noncompact determinant shift appearing in the bottom-layer formula vanishes on such residual Cartan directions.

**Proof.** A linear isomorphism intertwining two endomorphisms carries each eigenspace of the first endomorphism onto the corresponding eigenspace of the second. Since $F$ preserves brackets and sends $H$ to $A$, it identifies the positive adjoint eigenspace sums. Its compatibility with the involutions identifies their negative eigenspaces. Restriction therefore gives the asserted isomorphism of noncompact radicals.

The inclusion of the rational noncompact-radical representation in the radical commutes with coactions. Applying a tangent functional to this equality shows that the inclusion also commutes with their differentials. The differential of the radical adjoint coaction is the ambient Lie bracket. Consequently $d\rho(T)M=[T,M]$ on $\mathfrak u\cap\mathfrak p$. Restriction of $F$ intertwines this operator with $T_d$ of Proposition 9. Invariance of trace under conjugation and Proposition 9 give $\nu(T)=0$. This completes the proof. $\square$

**Proposition 11.** Let $a,b,\epsilon,\delta$ be nonnegative integers, and put $P=2a+\epsilon$, $Q=2b+\delta$. The four orthogonal parity cases correspond to $\epsilon,\delta\in\{0,1\}$. For every nonnegative integer $n$, define
$$
C_n=\begin{pmatrix}I_n&\tfrac12 I_n\\ \mathrm i I_n&-\tfrac{\mathrm i}{2}I_n\end{pmatrix},\qquad
J_n=\begin{pmatrix}0&I_n\\I_n&0\end{pmatrix},\qquad
U_{n,e}=\operatorname{diag}(I_e,C_n).
$$
Here $I_n$ denotes the identity matrix of size $n$. Set
$$
D=\operatorname{diag}(I_P,-I_Q),\qquad
U=\operatorname{diag}(U_{a,\epsilon},\mathrm iU_{b,\delta}),\qquad
Q_0=\operatorname{diag}(I_\epsilon,J_a,I_\delta,J_b).
$$
Then $U$ is invertible, $U^tDU=Q_0$, and $UD=DU$. Consequently
$$
\Phi:\mathfrak{so}(D)\longrightarrow\mathfrak{so}(Q_0),\qquad
\Phi(X)=U^{-1}XU,
$$
is a complex Lie algebra isomorphism, where $\mathfrak{so}(B)=\{X:X^tB+BX=0\}$ for a symmetric invertible matrix $B$. It intertwines the Cartan involution $\theta_D(X)=-X^t$ with $\theta_{Q_0}(M)=DMD$. In particular, $\theta_{Q_0}$ multiplies an entry by $-1$ precisely when its two indices belong to different compact rows.

**Proof.** Direct multiplication gives
$$
C_n^{-1}=\begin{pmatrix}\tfrac12I_n&-\tfrac{\mathrm i}{2}I_n\\I_n&\mathrm iI_n\end{pmatrix},\qquad
C_n^tC_n=J_n.
$$
These identities give the inverse of each $U_{n,e}$ and the inverse of $U$. Since $\mathrm i^2=-1$, they also give $U^tDU=Q_0$. Both $U$ and $D$ preserve the two compact rows, and $D$ is scalar on each row; hence $UD=DU$.

Conjugation by an invertible matrix preserves brackets, and the congruence $U^tDU=Q_0$ identifies the two skew-adjoint conditions. Thus $\Phi$ is the asserted Lie algebra isomorphism. For $X\in\mathfrak{so}(D)$, the defining identity and $D^2=I$ give $-X^t=DXD$. Commutation of $U$ with $D$ therefore yields
$$
\Phi(\theta_D(X))=U^{-1}DXDU=D\Phi(X)D.
$$
The final assertion follows from the two diagonal signs of $D$. This completes the proof. $\square$

**Proposition 12.** For a real square matrix $D$, let $D_{\mathbb C}$ denote the same matrix with complex entries, and define
$$
\mathfrak s_{\mathbb R}(D)=\{X:X^tD+DX=0\},\qquad
\mathfrak s_{\mathbb C}(D_{\mathbb C})=\{M:M^tD_{\mathbb C}+D_{\mathbb C}M=0\}.
$$
The map
$$
\Psi_D:\mathbb C\otimes_{\mathbb R}\mathfrak s_{\mathbb R}(D)
\longrightarrow\mathfrak s_{\mathbb C}(D_{\mathbb C}),\qquad c\otimes X\longmapsto cX,
$$
is a complex Lie algebra isomorphism. Its inverse is
$$
M\longmapsto 1\otimes\operatorname{Re}M+\mathrm i\otimes\operatorname{Im}M,
$$
where real and imaginary parts are taken entrywise. No nondegeneracy assumption on $D$ is required.

**Proof.** Since $D$ is real, taking real or imaginary parts of the skew-adjoint equation gives
$$
(\operatorname{Re}M)^tD+D\operatorname{Re}M=0,\qquad
(\operatorname{Im}M)^tD+D\operatorname{Im}M=0.
$$
Thus the proposed inverse takes values in the indicated complexification. Every tensor has a unique expression $1\otimes X+\mathrm i\otimes Y$ with $X,Y$ real, because $(1,\mathrm i)$ is a real basis of $\mathbb C$. Entrywise real and imaginary parts show that the two displayed maps are mutually inverse. Finally,
$$
\Psi_D([c\otimes X,d\otimes Y])=cd[X,Y]=[cX,dY]
$$
for every $c,d\in\mathbb C$ and $X,Y\in\mathfrak s_{\mathbb R}(D)$. Complex bilinearity extends this identity to all tensors. This completes the proof. $\square$

**Proposition 13.** Retain $D,U,Q_0$ from Proposition 11, and identify the complexification of $\mathfrak{so}(D)_{\mathbb R}$ with $\mathfrak{so}(D)_{\mathbb C}$ by Proposition 12. For $t=(t_1,\ldots,t_a)\in\mathbb R^a$ and $s=(s_1,\ldots,s_b)\in\mathbb R^b$, put
$$
R(t)=\begin{pmatrix}0&-\operatorname{diag}(t)\\\operatorname{diag}(t)&0\end{pmatrix},\qquad
R_e(t)=\operatorname{diag}(0_e,R(t)),\qquad
R(t,s)=\operatorname{diag}(R_\epsilon(t),R_\delta(s)).
$$
Here $0_e$ is the zero matrix of size $e$. Then $R(t,s)\in\mathfrak{so}(D)_{\mathbb R}$. For the canonical isomorphism $F=\Phi\Psi_D$,
$$
F(\mathrm i\otimes R(t,s))
=\operatorname{diag}(0_\epsilon,t,-t,0_\delta,s,-s).
$$
The real involution $X\mapsto-X^t$ is an involutive Lie algebra automorphism, and its complexification is intertwined by $F$ with $M\mapsto DMD$.

Suppose a proper $\theta$-stable parabolic in this signature presentation has grading $H=\mathrm i\otimes R(t,s)$. Let $\nu$ be its rational noncompact determinant weight, as in Proposition 10. For a compact Cartan element $T=\mathrm i\otimes R(t',s')$, assume
$$
t_i\ne0\Longrightarrow t_i'=0\quad(1\leq i\leq a),\qquad
s_j\ne0\Longrightarrow s_j'=0\quad(1\leq j\leq b).
$$
Then $\nu(T)=0$.

**Proof.** Each $R(t)$ is skew-symmetric, and $R(t,s)$ commutes with $D$. This proves membership in the real signature algebra. Direct multiplication gives
$$
\mathrm iR(t)C_a=C_a\operatorname{diag}(t,-t).
$$
The unpaired coordinates have grading zero. Combining the two rows and multiplying by $U^{-1}$ gives the displayed formula for $F$. Negative transpose is a Lie algebra automorphism on the signature algebra and squares to the identity. Its compatibility with $F$ follows from Proposition 11 and the entrywise formula of Proposition 12.

The diagonal grading has entries $0_\epsilon,t,-t,0_\delta,s,-s$. The displayed support assumptions say precisely that the diagonal of $F(T)$ is zero wherever this grading is nonzero. Proposition 10 therefore gives $\nu(T)=0$ for the actual rational determinant action. This completes the proof. $\square$

**Corollary 14.** Retain the original rows and cutoff of Proposition 3. Put
$$
t_i=\begin{cases}1,&i\leq a-u,\\0,&i>a-u,\end{cases}\qquad
w_j=\begin{cases}1,&j\leq b-s,\\0,&j>b-s.\end{cases}
$$
Suppose the parabolic in Proposition 13 has grading $\mathrm i\otimes R(t,w)$. Define the retained compact Cartan subspace to be the complex span of its compact Cartan elements $\mathrm i\otimes R(t',w')$ satisfying
$$
t_i'=0\quad(i\leq a-u),\qquad w_j'=0\quad(j\leq b-s).
$$
Then the rational noncompact determinant weight vanishes on this entire subspace. If the grading is zero, its positive noncompact nilradical is zero.

**Proof.** Each generating Cartan element satisfies the support conditions of Proposition 13. The determinant weight is complex-linear, so it vanishes on their complex span. For zero grading, there are no strictly positive adjoint eigenspaces; hence the noncompact nilradical is zero. This completes the proof. $\square$

**Definitions.** Let $\mathfrak g$ be a complex Lie algebra, let $V$ be a $\mathfrak g$-module, and let $H\in\mathfrak g$. For $\lambda\in\mathbb C$, put
$$
\mathfrak g_\lambda(H)=\{X\in\mathfrak g:[H,X]=\lambda X\},\qquad
V_\lambda(H)=\{v\in V:H\cdot v=\lambda v\}.
$$
Define $\mathfrak g^-(H)=\sum_{\operatorname{Re}\lambda<0}\mathfrak g_\lambda(H)$ and $\mathfrak g^+(H)=\sum_{\operatorname{Re}\lambda>0}\mathfrak g_\lambda(H)$, where each sum is the algebraic sum of subspaces. The grading centralizer is $\mathfrak l_H=\{X\in\mathfrak g:[H,X]=0\}$. A nonzero eigenspace $V_z(H)$ is maximal in real part if $V_t(H)=0$ whenever $\operatorname{Re}t>\operatorname{Re}z$.

**Proposition 15.** Let $V$ be an irreducible complex $\mathfrak g$-module. Suppose that $\mathfrak n,\mathfrak b,\mathfrak l$ are Lie subalgebras of $\mathfrak g$ satisfying
$$
\mathfrak g=\mathfrak n+\mathfrak b,\qquad
\mathfrak n\subseteq\mathfrak g^-(H),\qquad
\mathfrak b\subseteq\mathfrak l+\mathfrak g^+(H),\qquad
\mathfrak l\subseteq\mathfrak l_H.
$$
If $V_z(H)$ is nonzero and maximal in real part, then $V_z(H)$ is an irreducible $\mathfrak l$-module. No finite-dimensionality assumption on $V$ is required.

**Proof.** Put $E=V_z(H)$. The identity
$$
H\cdot(X\cdot v)=[H,X]\cdot v+X\cdot(H\cdot v)
$$
shows that $E$ is $\mathfrak l$-invariant. It also shows that $\mathfrak g^+(H)$ annihilates $E$: a vector of adjoint degree $\alpha$, with $\operatorname{Re}\alpha>0$, sends $E$ into $V_{z+\alpha}(H)=0$.

Let $A$ be a nonzero $\mathfrak l$-invariant subspace of $E$. The inclusion $\mathfrak b\subseteq\mathfrak l+\mathfrak g^+(H)$ implies that $\mathfrak b$ preserves $A$. For every integer $m\geq0$, let $W_m$ be the span of the vectors
$$
X_1\cdot(X_2\cdot\ldots\cdot(X_k\cdot a)\ldots),
\qquad 0\leq k\leq m,\quad X_1,\ldots,X_k\in\mathfrak n,\quad a\in A.
$$
We claim that $\mathfrak bW_m\subseteq W_m$. For $m=0$ this is the invariance of $A$. Suppose the assertion holds for $m-1$. For $Y\in\mathfrak b$, $X\in\mathfrak n$ and $w\in W_{m-1}$, write $[Y,X]=N+B$ with $N\in\mathfrak n$ and $B\in\mathfrak b$. Then
$$
Y\cdot(X\cdot w)=X\cdot(Y\cdot w)+N\cdot w+B\cdot w\in W_m.
$$
This proves the claim by induction. Thus $W=\bigcup_{m\geq0}W_m$ is invariant under both $\mathfrak n$ and $\mathfrak b$, and hence under $\mathfrak g$. Since $A\ne0$ and $V$ is irreducible, $W=V$.

Every element of $\mathfrak n$ is a finite sum of negative adjoint eigenvectors. Expanding each product above into such eigenvectors shows that every term with $k\geq1$ belongs to an $H$-eigenspace whose eigenvalue has real part strictly less than $\operatorname{Re}z$. Consequently
$$
V=A+\sum_{\operatorname{Re}t<\operatorname{Re}z}V_t(H).
$$
Eigenspaces of one endomorphism for distinct eigenvalues are linearly independent. Intersecting the last equality with $E$ therefore gives $E=A$. This proves irreducibility. $\square$

**Proposition 16.** Let $J$ be a finite set, let $\iota:J\to J$ be an involution, and define the symmetric matrix $Q$ by $Q_{ij}=1$ if $j=\iota(i)$ and $Q_{ij}=0$ otherwise. Let
$$
\mathfrak g=\mathfrak{so}(Q),\qquad
h:J\to\mathbb R,\qquad h_{\iota(i)}=-h_i,\qquad H=\operatorname{diag}(h_i).
$$
For every irreducible complex $\mathfrak g$-module $V$, each nonzero eigenspace $V_z(H)$ maximal in real part is irreducible under $\mathfrak l_H$. This includes the case of repeated or zero grading coordinates.

**Proof.** Denote the matrix units by $E_{ij}$, and put $R_{ij}=E_{ij}-E_{\iota(j),\iota(i)}$. The defining equations of $\mathfrak{so}(Q)$ give
$$
X=\frac12\sum_{i,j\in J}X_{ij}R_{ij},\qquad [H,R_{ij}]=(h_i-h_j)R_{ij}.
$$
Let $\mathfrak n$ consist of the matrices supported on $h_i<h_j$, and let $\mathfrak b$ consist of the matrices supported on $h_i\geq h_j$. These are Lie subalgebras, $\mathfrak g=\mathfrak n+\mathfrak b$, and the displayed expansion gives
$$
\mathfrak n\subseteq\mathfrak g^-(H),\qquad
\mathfrak b\subseteq\mathfrak l_H+\mathfrak g^+(H).
$$
Proposition 15 applies with $\mathfrak l=\mathfrak l_H$. This completes the proof. $\square$

**Proposition 17.** Retain $J,\iota,Q$ from Proposition 16. Suppose that $h:J\to\mathbb R$ is injective and satisfies $h_{\iota(i)}=-h_i$. Let $g:J\to\mathbb R$ satisfy
$$
g_{\iota(i)}=-g_i,\qquad h_i<h_j\Longrightarrow g_i\leq g_j,
$$
and put $G=\operatorname{diag}(g_i)$. Let $V$ be an irreducible $\mathfrak{so}(Q)$-module, and let $v\in V$ be nonzero. Assume that every antisymmetric diagonal $\operatorname{diag}(a_i)$, where $a_{\iota(i)}=-a_i$, acts by a scalar on $v$, and that
$$
R_{ij}\cdot v=0\quad\text{whenever }h_i>h_j,\qquad G\cdot v=zv.
$$
Suppose $d:J\to\mathbb C$ satisfies
$$
d_{\iota(i)}=-d_i,\qquad g_i=g_j\Longrightarrow d_i=d_j,
$$
and write $D=\operatorname{diag}(d_i)$. If $D\cdot v=cv$, then $D\cdot w=cw$ for every $w\in V_z(G)$.

**Proof.** For the order determined by $h$, the nonnegative triangular subalgebra preserves the line $\mathbb Cv$: injectivity of $h$ makes its zero-degree part diagonal, and its strictly positive root vectors annihilate $v$. The argument with the spaces $W_m$ in Proposition 15 therefore shows that $V$ is spanned by negative root words applied to $v$. Each negative root vector $R_{ij}$ has $G$-degree $g_i-g_j\leq0$. Hence every such word is a $G$-eigenvector with eigenvalue of real part at most $\operatorname{Re}z$. Independence of distinct eigenspaces shows that $V_t(G)=0$ for $\operatorname{Re}t>\operatorname{Re}z$. Thus $V_z(G)$ is nonzero and maximal in real part, and Proposition 16 makes it irreducible under $\mathfrak l_G$.

For $X\in\mathfrak l_G$, the entrywise commutator formula gives
$$
(g_i-g_j)X_{ij}=0\qquad(i,j\in J).
$$
If $g_i\ne g_j$, then $X_{ij}=0$. If $g_i=g_j$, then $d_i=d_j$. In both cases $(d_i-d_j)X_{ij}=0$, so $[D,X]=0$. Also $[G,D]=0$, and therefore $D$ is central in $\mathfrak l_G$.

The $c$-eigenspace of $D$ in $V_z(G)$ is $\mathfrak l_G$-invariant, because $D$ is central. This eigenspace contains the nonzero vector $v$. Irreducibility forces it to be all of $V_z(G)$, as asserted. $\square$

**Corollary 18.** Under the hypotheses of Proposition 17, suppose $i\in J$ satisfies $g_i\ne0$ and
$$
g_j=g_i\Longrightarrow j=i\qquad(j\in J).
$$
Define $D_i=E_{ii}-E_{\iota(i),\iota(i)}$, and suppose $D_i\cdot v=c_iv$. Then $D_i\cdot w=c_iw$ for every $w\in V_z(G)$.

**Proof.** Since $g_i\ne0$, the indices $i$ and $\iota(i)$ are distinct. The antisymmetry of $g$ and the involution identity show that the level $g_{\iota(i)}=-g_i$ also consists of a single index. The diagonal of $D_i$ is $1$ at $i$, $-1$ at $\iota(i)$, and zero elsewhere. It is antisymmetric and constant on every $g$-level. Proposition 17 applies. This completes the proof. $\square$

**Corollary 19.** Under the hypotheses of Proposition 17, assume in addition that every nonzero $g$-level consists of a single index; explicitly,
$$
g_i\ne0\ \text{and}\ g_i=g_j\Longrightarrow i=j\qquad(i,j\in J).
$$
Let $Z=\{i\in J:g_i=0\}$, and define the residual orthogonal algebra by
$$
\mathfrak r=\{X\in\mathfrak l_G:X_{ij}=0\text{ whenever }i\notin Z\text{ or }j\notin Z\}.
$$
Then $V_z(G)$ is an irreducible $\mathfrak r$-module.

**Proof.** Matrices supported on $Z\times Z$ are closed under addition, scalar multiplication and commutators. Thus $\mathfrak r$ is a Lie subalgebra. By Proposition 16 and the maximality established in Proposition 17, $E=V_z(G)$ is an irreducible $\mathfrak l_G$-module.

For $X\in\mathfrak l_G$, define
$$
d_i=\begin{cases}0,&g_i=0,\\X_{ii},&g_i\ne0,\end{cases}\qquad D=\operatorname{diag}(d_i).
$$
The orthogonal equations give $X_{\iota(i),\iota(i)}=-X_{ii}$, and $Z$ is invariant under $\iota$. Hence $d$ is antisymmetric. On the zero $g$-level its value is zero, and every other $g$-level is a singleton; therefore $d$ is constant on each $g$-level. Proposition 17 shows that $D$ acts on $E$ by a scalar.

We claim that $Y=X-D$ lies in $\mathfrak r$. If $i\ne j$ and at least one of $g_i,g_j$ is nonzero, the singleton hypothesis gives $g_i\ne g_j$. Since $[G,X]=0$, the entrywise commutator equation gives $X_{ij}=0$. If $i=j$ and $g_i\ne0$, subtraction of $D$ removes $X_{ii}$. These two cases prove the claim. Thus every element of $\mathfrak l_G$ is the sum of an element of $\mathfrak r$ and an element acting by a scalar on $E$.

Every $\mathfrak r$-invariant subspace of $E$ is consequently $\mathfrak l_G$-invariant. The irreducibility of $E$ under $\mathfrak l_G$ proves the assertion. $\square$

**Proposition 20.** Retain $J,\iota,Q$ from Proposition 16. Let $g:J\to\mathbb R$ satisfy $g_{\iota(i)}=-g_i$, put $G=\operatorname{diag}(g_i)$, and define
$$
Z=\{i\in J:g_i=0\},\qquad
\mathfrak r=\{X\in\mathfrak l_G:X_{ij}=0\text{ whenever }i\notin Z\text{ or }j\notin Z\}.
$$
The restriction $\iota_Z$ of $\iota$ to $Z$ is an involution. Let $Q_Z$ be the matrix on $Z$ with $(Q_Z)_{ij}=1$ if $j=\iota_Z(i)$ and $(Q_Z)_{ij}=0$ otherwise. Restriction of matrix entries defines a complex Lie algebra isomorphism
$$
\mathfrak r\longrightarrow\mathfrak{so}(Q_Z),\qquad X\longmapsto(X_{ij})_{i,j\in Z}.
$$
Its inverse extends a matrix on $Z\times Z$ by zero outside $Z\times Z$. The assertion holds also when $Z$ is empty and does not require the singleton hypothesis of Corollary 19.

**Proof.** The antisymmetry of $g$ shows that $Z$ is $\iota$-invariant. Thus $\iota_Z$ is well defined and involutive. The entrywise orthogonal equations
$$
X_{\iota(j),\iota(i)}=-X_{ij}
$$
restrict to the corresponding equations on $Z$. Conversely, extending a matrix satisfying these equations on $Z$ by zero preserves the equations on $J$: the involution preserves both $Z$ and its complement. Such an extension commutes with $G$, because its only nonzero entries join zero grading coordinates. It therefore belongs to $\mathfrak r$.

Restriction and extension by zero are complex-linear and mutually inverse. If $X,Y\in\mathfrak r$ and $i,j\in Z$, then
$$
(XY)_{ij}=\sum_{k\in J}X_{ik}Y_{kj}=\sum_{k\in Z}X_{ik}Y_{kj}.
$$
The omitted terms vanish by the defining support condition. Restriction consequently preserves products of matrices supported on $Z\times Z$, and hence preserves their commutators. This proves the asserted Lie algebra isomorphism. $\square$

**Proposition 21.** Retain $J,\iota,g,Z,Q,Q_Z$ from Proposition 20, and let $\jmath:\mathfrak{so}(Q_Z)\to\mathfrak{so}(Q)$ be extension by zero. Write
$$
R_{ij}=E_{ij}-E_{\iota(j),\iota(i)},\qquad
R^Z_{ij}=E^Z_{ij}-E^Z_{\iota_Z(j),\iota_Z(i)},
$$
where $E^Z_{ij}$ denotes a matrix unit on $Z$. For every $i,j\in Z$, one has $\jmath(R^Z_{ij})=R_{ij}$. If $a:Z\to\mathbb C$ satisfies $a_{\iota_Z(i)}=-a_i$, define its extension by zero by
$$
\widetilde a_i=\begin{cases}a_i,&i\in Z,\\0,&i\notin Z.\end{cases}
$$
Then $\widetilde a_{\iota(i)}=-\widetilde a_i$ for every $i\in J$, and
$$
\jmath(\operatorname{diag}_Z(a))=\operatorname{diag}_J(\widetilde a).
$$

**Proof.** The set $Z$ is invariant under $\iota$. Every nonzero entry of $R_{ij}$, with $i,j\in Z$, therefore has both indices in $Z$. Restricting its entries to $Z\times Z$ gives precisely $R^Z_{ij}$, and Proposition 20 gives the first assertion. The antisymmetry of $\widetilde a$ follows separately on the invariant subsets $Z$ and $J\setminus Z$. Both diagonal matrices in the final identity have entry $a_i$ at $(i,i)$ for $i\in Z$, and entry zero everywhere else. This proves the identity. $\square$

**Proposition 22.** Retain the hypotheses of Proposition 17 and Corollary 19. Let $Z=\{i\in J:g_i=0\}$, put $E=V_z(G)$, and regard $E$ as a $\mathfrak{so}(Q_Z)$-module by
$$
A\cdot w=\jmath(A)\cdot w\qquad(A\in\mathfrak{so}(Q_Z),\ w\in E),
$$
where $\jmath$ is the extension of Proposition 21. Suppose $\lambda:J\to\mathbb C$ satisfies $R_{ii}\cdot v=\lambda_i v$ for every $i\in J$. Then $E$ is irreducible, $v\in E$ is nonzero, and
$$
R^Z_{ii}\cdot v=\lambda_i v\quad(i\in Z),\qquad
R^Z_{ij}\cdot v=0\quad(i,j\in Z,\ h_i>h_j).
$$
Every antisymmetric diagonal on $Z$ acts by a scalar on $v$. Moreover, $h|_Z$ is injective and satisfies $h_{\iota_Z(i)}=-h_i$. Thus the residual highest-weight coordinates are exactly the restrictions of the original coordinates to $Z$.

**Proof.** Corollary 19 gives irreducibility of $E$ under the residual algebra, and Proposition 20 identifies this algebra with $\mathfrak{so}(Q_Z)$. An invariant subspace for the transported action is invariant for the residual algebra, so the transported action is irreducible. The equation $G\cdot v=zv$ gives $v\in E$; the vector is nonzero by hypothesis.

Proposition 21 identifies each residual paired root vector with the corresponding original paired root vector. Applying the defining action to $v$ gives both displayed identities. The same proposition identifies a residual Cartan diagonal with an antisymmetric diagonal on $J$ extended by zero. This diagonal preserves the original highest-weight line by the hypotheses of Proposition 17. Finally, injectivity and antisymmetry restrict from $h$ to the invariant subset $Z$. This completes the proof. $\square$

**Proposition 23.** Let $J,\iota,Q$ be as in Proposition 16. Suppose $h:J\to\mathbb R$ is injective and satisfies $h_{\iota(i)}=-h_i$. Let $K$ be a compact connected real Lie group with Lie algebra $\mathfrak k$, let $\sigma$ be a smooth representation of $K$ on a finite-dimensional complex vector space $U$, and fix a complex Lie algebra isomorphism
$$
e:\mathbb C\otimes_{\mathbb R}\mathfrak k\longrightarrow\mathfrak{so}(Q).
$$
Write $F=d\sigma_{\mathbb C}\circ e^{-1}$ for the resulting action of $\mathfrak{so}(Q)$ on $U$. Let $V$ be an irreducible complex $\mathfrak{so}(Q)$-module, and let $v\in V$ and $u\in U$ be nonzero. Suppose a function $\chi$ on the antisymmetric diagonals satisfies
$$
\operatorname{diag}(a)\cdot v=\chi(a)v,\qquad
F(\operatorname{diag}(a))u=\chi(a)u
\quad\text{whenever }a_{\iota(i)}=-a_i,
$$
and that the common eigenspace
$$
\{w\in U:F(\operatorname{diag}(a))w=\chi(a)w
\text{ for every antisymmetric }a\}
$$
equals $\mathbb Cu$. Assume also
$$
R_{ij}\cdot v=0,\qquad F(R_{ij})u=0\qquad(h_i>h_j).
$$
Then there exists an injective complex-linear map $T:V\to U$ such that
$$
T(v)=u,\qquad T(X\cdot w)=F(X)T(w)
\quad(X\in\mathfrak{so}(Q),\ w\in V).
$$

**Proof.** Complete reducibility for finite-dimensional representations of compact groups gives a direct sum decomposition $U=\bigoplus_a U_a$ into irreducible $K$-modules. The projections to these summands commute with the group action and hence with its complexified differential. Thus, if $u=\sum_a u_a$ is the corresponding decomposition, each $u_a$ belongs to the displayed common eigenspace $\mathbb Cu$. Two distinct summands cannot contain nonzero multiples of the same vector. It follows that exactly one $u_a$ is nonzero, so $u$ lies in an irreducible $K$-submodule $U_0$ of $U$.

Since $K$ is connected, a subspace invariant under its Lie algebra is invariant under $K$: it is preserved by every one-parameter subgroup, and these subgroups generate the connected group. Consequently $U_0$ is irreducible under the complexified differential, and hence under $\mathfrak{so}(Q)$ through $e$.

The vectors $v$ and $u$ have the same diagonal character and are annihilated by the positive paired root vectors for the regular order $h$. The uniqueness theorem for irreducible highest-weight modules therefore gives a $\mathfrak{so}(Q)$-module isomorphism $V\to U_0$ carrying $v$ to $u$. Composing with the inclusion $U_0\subseteq U$ gives the asserted map. This completes the proof. $\square$

**Proposition 24.** Let $A$ and $B$ be finite sets of equal cardinality, and let $\sigma:A\to A$, $\tau:B\to B$, $h:A\to\mathbb R$ and $k:B\to\mathbb R$ satisfy
$$
h(\sigma(a))=-h(a)\quad(a\in A),\qquad
k(\tau(b))=-k(b)\quad(b\in B).
$$
Suppose $h$ and $k$ are injective. Then $\sigma$ and $\tau$ are involutions, and there exists a bijection $f:A\to B$ satisfying
$$
f(\sigma(a))=\tau(f(a))\quad(a\in A),\qquad
h(a)<h(b)\Longleftrightarrow k(f(a))<k(f(b))\quad(a,b\in A).
$$

**Proof.** The equation $h(\sigma^2(a))=-h(\sigma(a))=h(a)$ and injectivity give $\sigma^2(a)=a$. The same argument gives $\tau^2(b)=b$. Order $A$ by $h$ and $B$ by $k$. The equal cardinalities give an increasing bijection $f$ between these finite linear orders. Both $\sigma$ and $\tau$ reverse their respective orders. Consequently
$$
q=f^{-1}\circ\tau\circ f\circ\sigma:A\to A
$$
is strictly increasing. A strictly increasing self-map of a finite linear order is the identity, as follows by listing the elements in increasing order. Thus $\tau(f(\sigma(a)))=f(a)$ for every $a\in A$. Applying $\tau$ gives the required compatibility with the involutions. The final equivalence is the defining order property of $f$. This completes the proof. $\square$

**Proposition 25.** Let $e_1,\ldots,e_N$ be a basis of a finite-dimensional real vector space $V$. Define
$$
\Delta_D^+=\{e_i-e_j,e_i+e_j:1\leq i<j\leq N\},\qquad
\Delta_B^+=\Delta_D^+\cup\{e_i:1\leq i\leq N\}.
$$
If a linear functional has strictly decreasing positive values on this basis, these sets are exactly the positive roots of the standard coordinate root sets of types $D$ and $B$, respectively. Each displayed root occurs once, and
$$
\rho_D=\frac12\sum_{\alpha\in\Delta_D^+}\alpha
=\sum_{i=1}^N(N-i)e_i,\qquad
\rho_B=\frac12\sum_{\alpha\in\Delta_B^+}\alpha
=\sum_{i=1}^N\left(N-i+\frac12\right)e_i.
$$
For the diagonal Cartans of the standard split orthogonal matrix algebras, whenever the Killing form is nondegenerate, the same identities hold for the half-sums of their actual positive roots in the diagonal dual basis.

**Proof.** The coordinate root sets consist of the vectors $\pm e_i\pm e_j$ with $i\ne j$, together with $\pm e_i$ in type $B$. A strictly decreasing positive functional selects precisely the displayed roots. Linear independence of the basis shows that the smallest index with nonzero coefficient determines $i$, the other index determines $j$, and the second coefficient determines the sign. Thus the displayed enumeration has no repetitions. For each $i<j$, the two roots contribute
$$
(e_i-e_j)+(e_i+e_j)=2e_i.
$$
There are $N-i$ choices of $j>i$. Dividing by two gives $\rho_D$; adding the short roots gives $\rho_B$. The actual root sets of the split matrix Cartans are the standard coordinate root sets in their diagonal dual bases. Choosing the diagonal Cartan element with coordinates $(N,N-1,\ldots,1)$ selects the displayed positive roots, so the same sums compute the actual Cartan half-sums. This completes the proof. $\square$

**Proposition 26.** Retain the integral compact rows, parity parameters and sites of Lemma 6.1, and suppose the total compact rank $N$ is positive. Let $b_1\geq\cdots\geq b_N$ be the ordered compact sites, counted with multiplicity. Fix $t\in\{0,\tfrac12\}$, put $\gamma=(\epsilon+\delta)/2$, and define
$$
c_i=\max\left(0,b_i+t-\gamma-n_<(b_i)-\frac{m(b_i)-1}{2}\right),
$$
where $m(b_i)$ is the multiplicity of $b_i$ and $n_<(b_i)$ counts strictly smaller sites with multiplicity. Equip the coordinate space with the Euclidean form for which its coordinate basis is orthonormal. In even--even signature, $(c_1,\ldots,c_N)$ is the orthogonal projection of $(b_1+t,\ldots,b_N+t)-\rho_D$ onto the closed type $D_N$ chamber. In mixed signature, it is the projection of the same site vector minus $\rho_B$ onto the closed type $B_N$ chamber. In odd--odd signature, $(c_1,\ldots,c_N,0)$ is the projection of $(b_1+t,\ldots,b_N+t,0)-\rho_{D_{N+1}}$ onto the closed type $D_{N+1}$ chamber. The compact-row identities $\mu+2\rho_c=(b_i+t)$ follow from the half-sums of Proposition 25 in the two rows.

**Proof.** In the orthonormal coordinate basis, nonnegative pairing with $e_i-e_j$ and $e_i+e_j$ is equivalent to $|x_j|\leq x_i$ for $i<j$. Adding the short roots makes these conditions equivalent to $x_1\geq\cdots\geq x_N\geq0$. Thus the positive-root inequalities give exactly the usual type $D$ and type $B$ chambers.

The half-sums of Proposition 25 give shifted compact coordinates
$$
b_i-(N-1)-(\gamma-t)+(i-1).
$$
The previously proved site projection, with shift parameter $\gamma-t$, therefore gives the asserted contents. In even--even signature the final unaveraged coordinate is $b_N+t\geq0$; replacing a negative final trial coordinate by its absolute value does not increase its distance to this coordinate. This proves the minimizing property on the full type $D$ chamber. In odd--odd signature the additional shifted coordinate is zero, and the type $D$ inequalities make every preceding coordinate nonnegative. The extra squared-distance term is nonnegative, so adjoining zero to the compact projection gives the asserted full projection. Finally, twice the compact half-sum in a row of dimension $2a+\epsilon$ has entries $2(a-i)+\epsilon$. Adding the compact weight gives its declared sites, with the common translation $t$. This completes the proof. $\square$

**Proposition 27.** Let $D=\operatorname{diag}(I_p,-I_q)$, put $n=p+q$, and define
$$
J=\begin{pmatrix}0&-I_n\\I_n&0\end{pmatrix},\qquad
D^{(2)}=\begin{pmatrix}D&0\\0&D\end{pmatrix},\qquad
\mathfrak u(D)=\{X\in M_n(\mathbb C):X^*D+DX=0\}.
$$
Here $X^*$ denotes conjugate transpose. The realification map
$$
\mathcal R(A+\mathrm iB)=\begin{pmatrix}A&-B\\B&A\end{pmatrix}
$$
induces an isomorphism of real Lie algebras
$$
\mathfrak u(D)\longrightarrow
\{Y\in\mathfrak{so}(D^{(2)}):YJ=JY\}.
$$

**Proof.** For a real block matrix $Y=\begin{pmatrix}A&B\\C&E\end{pmatrix}$, the equation $YJ=JY$ is equivalent to $B=-C$ and $E=A$. Hence every matrix commuting with $J$ is uniquely $\mathcal R(A+\mathrm iC)$. Realification is an injective homomorphism of real associative algebras and satisfies
$$
\mathcal R(X^*)=\mathcal R(X)^t,\qquad \mathcal R(D)=D^{(2)}.
$$
Consequently
$$
\mathcal R(X^*D+DX)=\mathcal R(X)^tD^{(2)}+D^{(2)}\mathcal R(X).
$$
Injectivity identifies the unitary skew-adjoint equation with the real orthogonal skew-adjoint equation. Restriction therefore gives the asserted bijection, and preservation of products gives preservation of Lie brackets. This completes the proof. $\square$

**Proposition 28.** Let $B$ be a finite set. For each $b\in B$, let $D_b$ be a real square matrix of size $n_b$, and let $c_b>0$. Suppose the numbers $c_b$ are pairwise distinct. Put
$$
D=\bigoplus_{b\in B}D_b,\qquad H=\bigoplus_{b\in B}c_bI_{n_b},\qquad
T=\begin{pmatrix}0&-H\\H&0\end{pmatrix},\qquad
D^{(2)}=\begin{pmatrix}D&0\\0&D\end{pmatrix}.
$$
Define
$$
U(D_b)=\{g\in\operatorname{GL}_{n_b}(\mathbb C):g^*D_bg=D_b\},\qquad
O(D^{(2)})=\{g\in\operatorname{GL}_{2\sum_b n_b}(\mathbb R):g^tD^{(2)}g=D^{(2)}\}.
$$
Write $\mathfrak u(D_b)=\{X\in M_{n_b}(\mathbb C):X^*D_b+D_bX=0\}$ and $\mathfrak{so}(D^{(2)})=\{Y\in M_{2\sum_b n_b}(\mathbb R):Y^tD^{(2)}+D^{(2)}Y=0\}$. For a set $A$ of square matrices, write $Z_A(T)=\{a\in A:aT=Ta\}$. Realification of the block diagonal matrix gives isomorphisms
$$
\prod_{b\in B}\mathfrak u(D_b)\simeq Z_{\mathfrak{so}(D^{(2)})}(T),\qquad
\prod_{b\in B}U(D_b)\simeq Z_{O(D^{(2)})}(T).
$$
In particular, when $D_b=\operatorname{diag}(I_{p_b},-I_{q_b})$, the factors are the standard real Lie algebras and groups $\mathfrak u(p_b,q_b)$ and $U(p_b,q_b)$.

**Proof.** Write a real matrix as $M=\begin{pmatrix}A&B'\\C&E\end{pmatrix}$, and let $c_i$ denote the diagonal entry of $H$ at the coordinate $i$. The equation $MT=TM$ gives, for every pair of coordinates $i,j$,
$$
c_jB'_{ij}=-c_iC_{ij},\quad c_jA_{ij}=c_iE_{ij},\quad
c_jE_{ij}=c_iA_{ij},\quad c_jC_{ij}=-c_iB'_{ij}.
$$
Consequently
$$
(c_i+c_j)(B'_{ij}+C_{ij})=0,\qquad
(c_i+c_j)(E_{ij}-A_{ij})=0.
$$
Since $c_i+c_j>0$, it follows that $B'=-C$ and $E=A$. Thus $M$ commutes with the standard complex structure and is uniquely $\mathcal R(X)$ for a complex matrix $X$, by Proposition 27. Moreover $T=\mathcal R(\mathrm iH)$, so injectivity of realification gives
$$
MT=TM\quad\Longleftrightarrow\quad XH=HX.
$$
The latter equation is $(c_i-c_j)X_{ij}=0$. Distinctness of the $c_b$ implies that $X$ is block diagonal on the prescribed summands. Proposition 27 identifies the skew-adjoint equation separately on each summand, which proves the Lie algebra assertion.

The same argument applies to an invertible matrix $M$ and to its inverse. Hence $M=\mathcal R(X)$ is invertible if and only if the corresponding complex matrix $X$ is invertible. The identity
$$
\mathcal R(X^*DX)=\mathcal R(X)^tD^{(2)}\mathcal R(X)
$$
then identifies the form-preserving equations. An invertible block diagonal matrix has invertible diagonal blocks, with inverse given by their inverses. Restriction to the blocks therefore gives the asserted group isomorphism. This completes the proof. $\square$

**Proposition 29.** For every complex square matrix $X$,
$$
\det_{\mathbb R}\mathcal R(X)=|\det_{\mathbb C}X|^2.
$$
If $D$ is a nonsingular real square matrix and $g\in U(D)$, then $\det_{\mathbb R}\mathcal R(g)=1$. Consequently, every element of the positive weighted-rotation centralizer in Proposition 28 has real determinant one whenever $D$ is nonsingular.

**Proof.** The complexification of $\mathcal R(X)$ is similar to $\operatorname{diag}(\overline X,X)$. Explicitly, the invertible matrix
$$
P=\begin{pmatrix}I&\tfrac12I\\ \mathrm iI&-\tfrac{\mathrm i}{2}I\end{pmatrix}
$$
satisfies $\mathcal R(X)P=P\operatorname{diag}(\overline X,X)$. Taking determinants gives the first identity. For $g^*Dg=D$, taking determinants and cancelling $\det D\ne0$ gives $\overline{\det g}\det g=1$. The first identity therefore gives $\det_{\mathbb R}\mathcal R(g)=1$. The final assertion follows from the group isomorphism of Proposition 28. This completes the proof. $\square$

**Proposition 30.** The coordinate root sets of type $D$ in ranks zero and one and of type $B$ in rank zero have no positive roots. Their positive half-sums vanish. The chambers determined by these root inequalities are the whole coordinate spaces, and the orthogonal projection onto each such chamber is the identity.

**Proof.** A type $D$ positive root requires distinct indices $i<j$, which do not exist in ranks at most one. In rank zero there are no short roots either. Thus all the specified positive root sets are empty, their half-sums vanish, and their inequalities impose no conditions. Each vector has squared distance zero from itself, whereas squared distances are nonnegative. This proves the asserted projection statement. This completes the proof. $\square$

**Proposition 31.** Retain the positive rotation operator $T$ and form $D^{(2)}$ of Proposition 28. Let $D_0$ be a real square matrix, and put
$$
\widetilde D=\operatorname{diag}(D_0,D^{(2)}),\qquad
\widetilde T=\operatorname{diag}(0,T).
$$
Then block diagonal inclusion and realification give isomorphisms
$$
\mathfrak{so}(D_0)\times\prod_{b\in B}\mathfrak u(D_b)
\simeq Z_{\mathfrak{so}(\widetilde D)}(\widetilde T),\qquad
O(D_0)\times\prod_{b\in B}U(D_b)
\simeq Z_{O(\widetilde D)}(\widetilde T).
$$
If every $D_b$ is nonsingular, the determinant of the image of $(g_0,(g_b)_b)$ is $\det g_0$. Consequently the same inclusion restricts to a group isomorphism
$$
SO(D_0)\times\prod_{b\in B}U(D_b)
\simeq Z_{SO(\widetilde D)}(\widetilde T),
$$
where $SO(D)=\{g\in O(D):\det g=1\}$. The zero summand and the collection of positive summands may be empty.

**Proof.** The operator $T$ is invertible. Indeed, if $H$ is as in Proposition 28, then
$$
T^{-1}=\begin{pmatrix}0&H^{-1}\\-H^{-1}&0\end{pmatrix},
$$
since every diagonal entry of $H$ is positive. For $M=\begin{pmatrix}A&B'\\C&E\end{pmatrix}$, the equation $M\widetilde T=\widetilde T M$ gives
$$
B'T=0,\qquad TC=0,\qquad ET=TE.
$$
Multiplication by $T^{-1}$ gives $B'=0$ and $C=0$. Thus every commuting matrix is block diagonal, with arbitrary zero-space block $A$ and positive-space block $E$ commuting with $T$. The skew-adjoint and form-preserving equations separate on the two blocks. For an invertible commuting matrix the inverse also commutes with $\widetilde T$, so its diagonal blocks are the inverses of the original diagonal blocks. Proposition 28 therefore gives the asserted Lie algebra and group isomorphisms. If every $D_b$ is nonsingular, Proposition 29 gives $\det E=1$, and the block determinant identity gives $\det M=\det A$. Restricting this identity to determinant one proves the special orthogonal assertion. This completes the proof. $\square$

**Proposition 32.** Let $E,I,F,K$ be finite sets. Equip
$$
V=\mathbb R^E\oplus\mathbb R^I\oplus\mathbb R^I
\oplus\mathbb R^F\oplus\mathbb R^K\oplus\mathbb R^K
$$
with the symmetric form $D_{\mathrm{sig}}$ that is positive definite on the first three summands and negative definite on the last three, with the displayed coordinate bases orthonormal up to sign. Let $a:I\to\mathbb R_{\geq0}$ and $b:K\to\mathbb R_{\geq0}$. Define $T_{a,b}$ to vanish on $\mathbb R^E\oplus\mathbb R^F$ and to act on the two coordinates of the plane indexed by $i$ or $k$ as
$$
\begin{pmatrix}0&-a_i\\a_i&0\end{pmatrix},\qquad
\begin{pmatrix}0&-b_k\\b_k&0\end{pmatrix},
$$
respectively. Let $\mathcal C$ be the finite set of positive values among the $a_i$ and $b_k$. For each $v\in\mathcal C$, let
$$
Q_v=\{q\in I\sqcup K:c(q)=v\},\qquad c|_I=a,\quad c|_K=b,
$$
and let $D_v$ be the diagonal form on $\mathbb C^{Q_v}$ with entry $+1$ on $Q_v\cap I$ and $-1$ on $Q_v\cap K$. Let $V_0$ be the coordinate subspace consisting of the unpaired coordinates and all planes of weight zero, with its inherited form $D_0$. Then there are isomorphisms
$$
\mathfrak{so}(D_0)\times\prod_{v\in\mathcal C}\mathfrak u(D_v)
\simeq Z_{\mathfrak{so}(D_{\mathrm{sig}})}(T_{a,b}),\qquad
O(D_0)\times\prod_{v\in\mathcal C}U(D_v)
\simeq Z_{O(D_{\mathrm{sig}})}(T_{a,b}).
$$
These assertions include zero-dimensional rows and empty positive-level sets.

**Proof.** First list the unpaired coordinates in the order $E,F$, and merge the plane indices into $I\sqcup K$, retaining the first and second coordinate of every plane. Separate the planes of weight zero from the planes of positive weight. Finally group the positive planes according to their value $v\in\mathcal C$. Nonnegativity ensures that every plane belongs to exactly one of these subsets. The resulting coordinate map is bijective: a positive-level index records both its value and its original plane, while every zero-level index records its original plane and coordinate.

In these coordinates the original form is $\operatorname{diag}(D_0,D^{(2)})$, with $D=\bigoplus_{v\in\mathcal C}D_v$, and the rotation is $\operatorname{diag}(0,T)$, with $T$ as in Proposition 28 and positive parameters $v$. These are simultaneous identities for the actual form and rotation matrices. Reindexing matrices by a coordinate bijection preserves multiplication, transpose, Lie brackets and inverses; hence it preserves the skew-adjoint, form-preserving and commutation equations. Proposition 31 now gives the stated isomorphisms in the original signature coordinates. This completes the proof. $\square$

**Proposition 33.** Let $P$ be a finite real root system in a real vector space $V$, and let $(e_1,\ldots,e_N)$ be a basis. Write $f_1,\ldots,f_N$ for the dual coordinate functionals. Suppose the root set is $R_B=\{\pm e_i,\pm e_i\pm e_j:i\ne j\}$ or $R_D=\{\pm e_i\pm e_j:i\ne j\}$. The coroot functionals of the roots $e_i$, $e_i-e_j$ and $e_i+e_j$, whenever those roots occur, are respectively
$$
2f_i,\qquad f_i-f_j,\qquad f_i+f_j.
$$
Let $B$ be a positive definite symmetric bilinear form invariant under the root reflections. In type $B$, and in type $D$ when $N\geq3$, there is a constant $c>0$ such that
$$
B(x,y)=c\sum_{i=1}^N f_i(x)f_i(y)\qquad(x,y\in V).
$$
In rank-two type $D$, put $a=B(e_1,e_1)$ and $b=B(e_1,e_2)$. Then $B(e_2,e_2)=a$, $a+b>0$, $a-b>0$, and
$$
B(x,x)=\frac{a+b}{2}\bigl(f_1(x)+f_2(x)\bigr)^2
+\frac{a-b}{2}\bigl(f_1(x)-f_2(x)\bigr)^2.
$$
For every positive invariant form in these cases, the chamber defined by nonnegative pairing with the positive roots and the nearest-point projection onto that chamber agree with their Euclidean coordinate counterparts. The same projection assertion holds for the root-free coordinate chambers of Proposition 30.

**Proof.** A coordinate sign change preserves $R_B$, and a coordinate permutation or signed interchange of two coordinates preserves both root sets. Thus the reflections defined by the displayed functionals preserve the finite root set and evaluate to $2$ on their respective roots. The uniqueness theorem for a reflection functional preserving a finite spanning root set identifies these functionals with the actual coroot functionals.

Reflection invariance gives, for each root $\alpha$ and every $x\in V$,
$$
2B(x,\alpha)=\alpha^\vee(x)B(\alpha,\alpha).
$$
Indeed, apply invariance to $x$ and $\alpha$, using $s_\alpha\alpha=-\alpha$ and $s_\alpha x=x-\alpha^\vee(x)\alpha$.

In type $B$, the short-root identities give $B(e_i,e_j)=0$ for $i\ne j$. For either root set, the identity for $e_i-e_j$, together with symmetry, gives $B(e_i,e_i)=B(e_j,e_j)$. In type $D$ of rank at least three, choose distinct $i,j,k$. Applying the displayed identity to $x=e_i$ and the roots $e_j-e_k$ and $e_j+e_k$ gives
$$
B(e_i,e_j)-B(e_i,e_k)=0,\qquad
B(e_i,e_j)+B(e_i,e_k)=0.
$$
Hence the off-diagonal coefficients vanish. Expansion in the basis gives the common-scalar formula, and positive definiteness makes the scalar positive. Multiplying all squared distances and all root pairings by the same positive scalar changes neither dominance nor the minimizing point.

In rank two, symmetry and equality of the diagonal coefficients give the stated quadratic expression. Positive definiteness on $e_1+e_2$ and $e_1-e_2$ gives $a+b>0$ and $a-b>0$. In the coordinates $u=f_1+f_2$ and $v=f_1-f_2$, the chamber is $u\geq0$, $v\geq0$, and the squared distance is a sum of two independently minimized squares with positive coefficients. Equivalently, testing a Euclidean minimizer against a competitor that changes only $u$, and then one that changes only $v$, proves both componentwise minimizing inequalities. Their positive weighted sum proves minimization for $B$. Finally, a root-free chamber is the whole space, whose projection is the identity for every positive definite form. This completes the proof. $\square$

**Proposition 34.** Retain the sites, common translation and coordinate weights of Proposition 26, and let $r$ be the dimension of the full Cartan. On the actual split orthogonal matrix Cartans, under the nondegenerate Killing-form hypothesis of Proposition 25, every content vector in Proposition 26 is the chamber projection for every positive definite invariant symmetric form on the real Cartan weight space. Positivity of a root is determined by its value on the actual regular Cartan element with coordinate values $(r,r-1,\ldots,1)$. Thus the assertion concerns the actual indexed Cartan roots, in every parity, including the additional zero coordinate in odd--odd signature and the common half-integral translation.

**Proof.** The actual root sets are $R_B$ and $R_D$ in the diagonal dual bases, by Proposition 25. Evaluation on the displayed Cartan element agrees with the coordinate height functional, so its positive actual roots correspond exactly to the finite positive root sets used in Proposition 26. Proposition 33 transfers the coordinate projection to the given invariant form, including the rank-two case. The dominance and distance-minimizing assertions therefore hold with respect to the actual indexed roots and the given form. Applying this conclusion to the three parity formulas of Proposition 26 proves the assertion. This completes the proof. $\square$

**Proposition 35.** Let $H$ be a nilpotent complex Lie algebra, let $M$ be a complex $H$-module, and let $J$ be finite. Suppose $\Phi:M\to\operatorname{Mat}_J(\mathbb C)$ is an injective linear map, and let $w_j\in H^*$ satisfy
$$
\Phi([T,X])_{ij}=(w_i(T)-w_j(T))\Phi(X)_{ij}
\quad(T\in H,\ X\in M).
$$
Write $A_T(X)=[T,X]$ for the given Lie action. A generalized weight vector of weight $\chi:H\to\mathbb C$ means a vector $X$ such that, for every $T\in H$, some nonnegative power of $A_T-\chi(T)\operatorname{id}_M$ kills $X$. If $X$ is such a vector and $\Phi(X)_{ij}\ne0$, then $\chi=w_i-w_j$. Every generalized weight vector is an ordinary weight vector. Every nonzero generalized weight space therefore has weight $w_i-w_j$ for some pair of indices.

**Proof.** For a linear functional $f$ with $f(AX)=af(X)$, induction gives
$$
f((A-z)^kX)=(a-z)^kf(X).
$$
Apply this identity to the $(i,j)$ matrix entry, with $A=A_T$ and $z=\chi(T)$. Since the entry is nonzero, $a=z$. This proves $\chi(T)=w_i(T)-w_j(T)$ for every $T$. At a zero matrix entry both sides of the ordinary weight equation vanish; at a nonzero entry the equality just proved gives that equation. Injectivity of $\Phi$ gives $[T,X]=\chi(T)X$. Finally a nonzero vector has a nonzero matrix entry. This completes the proof. $\square$

**Proposition 36.** Let $E,I,F,K$ be finite sets and put
$$
J=(E\sqcup(I\sqcup I))\sqcup(F\sqcup(K\sqcup K)).
$$
Let $\sigma$ fix $E,F$ and exchange the two copies of each plane index. Let $c:J\to\{0,1\}$ distinguish the two outer summands, and let $Q_{ij}=1$ if $\sigma(i)=j$, and $Q_{ij}=0$ otherwise. Take the original real signature orthogonal Cartan pair, with the signature Cartan involution, and denote its complexified compact Lie algebra by $\mathfrak k$. The paired complexification map restricts to an injective Lie homomorphism
$$
\Phi:\mathfrak k\longrightarrow\mathfrak{so}(Q).
$$
Its image consists exactly of the matrices whose entries between distinct rows vanish. In particular, whenever $c(i)=c(j)$, the paired matrix unit
$$
R_{ij}=E_{ij}-E_{\sigma(j),\sigma(i)}
$$
has a preimage in $\mathfrak k$.

Let $\mathfrak h\subseteq\mathfrak k$ be the original compact Cartan. Suppose $w_j\in\mathfrak h^*$ describe its diagonal image, that is,
$$
\Phi(T)=\operatorname{diag}(w_j(T))_{j\in J}\qquad(T\in\mathfrak h).
$$
Then its actual nonzero root set is
$$
\{w_i-w_j:c(i)=c(j),\ i\ne\sigma(j),\ w_i-w_j\ne0\}.
$$
No nondegeneracy of the Killing form of $\mathfrak k$ is required.

**Proof.** The complexified fixed Lie algebra of the Cartan involution is its eigenvalue-one subspace. In paired coordinates the involution multiplies an entry by the product of its two row signs. Its fixed matrices have precisely the asserted support. The full paired complexification is bijective, so every such matrix has a compact preimage. Since $c(\sigma(i))=c(i)$, both entries of $R_{ij}$ lie in the same row when $c(i)=c(j)$.

Proposition 35 supplies a nonzero matrix entry for every root vector and identifies its weight with $w_i-w_j$. The compact support forces equal row colours. Orthogonal skew-adjointness gives $X_{\sigma(j),\sigma(i)}=-X_{ij}$, so an entry with $i=\sigma(j)$ vanishes. Conversely, for each listed pair, $R_{ij}$ is nonzero: its $(i,j)$ entry is one. Its compact preimage has weight $w_i-w_j$, since
$$
[\operatorname{diag}(w_k(T)),R_{ij}]=(w_i(T)-w_j(T))R_{ij}.
$$
Here $w_{\sigma(k)}(T)=-w_k(T)$ follows from diagonal skew-adjointness. Thus every listed nonzero difference is an actual root. This completes the proof. $\square$

**Proposition 37.** In the setting of Proposition 36, let $\mathcal R$ be the finite set of its distinct nonzero differences and let $T_0\in\mathfrak h$ be the original positive element. The compact half-sum in the original weight datum is exactly
$$
\rho_c=\frac12\sum_{\substack{\nu\in\mathcal R\\\operatorname{Re}\nu(T_0)>0}}\nu.
$$
The set $\mathcal R$ counts each weight once, irrespective of how many matrix entries give the same difference.

**Proof.** Proposition 36 identifies the set of actual roots with $\mathcal R$. The map from an actual root to its linear functional is injective, since equality of these functionals is equality of their values on every Cartan element. Its image therefore identifies the positive-root sum in the definition of the original compact half-sum with the displayed finite sum. This completes the proof. $\square$

**Proposition 38.** In Proposition 36, suppose the diagonal weights on the first row are zero on $E$, $e_i$ on the first copy of $I$, and $-e_i$ on the second copy. Suppose the second row has the corresponding weights $0,f_j,-f_j$. For a family $(e_i)_{i\in I}$, define $R_E(e)$ to consist of the nonzero vectors among
$$
\{\pm e_i:i\in I\}\quad\text{if }E\ne\varnothing,
\qquad
\{e_i-e_j,\ \pm(e_i+e_j):i,j\in I,\ i\ne j\}.
$$
The short vectors are omitted when $E=\varnothing$. Then the actual compact root set is
$$
R_E(e)\ \cup\ R_F(f).
$$
Thus the two standard orthogonal rows give their type $B$ or type $D$ roots according to whether the unpaired real coordinate is present. An even row with at most one plane has no roots, including the toral row of real dimension two.

**Proof.** Two plane coordinates of the same sign give a difference $e_i-e_j$ or its negative. Two of opposite signs give $\pm(e_i+e_j)$; the forbidden paired indices are exactly $i=j$. A plane coordinate and an unpaired coordinate give $\pm e_i$. Two unpaired coordinates give zero, which is excluded. Each displayed nonzero vector is obtained by one of these choices. Distinct rows cannot contribute a compact root by Proposition 36. If there is no unpaired coordinate and at most one plane index, neither a short root nor a pair of distinct plane indices exists. This completes the proof. $\square$

**Proposition 39.** Retain the original compact signature algebra $\mathfrak k$ and paired matrix homomorphism $\Phi$ of Proposition 36. Suppose each unpaired index set $E,F$ has cardinality at most one. Then
$$
\mathfrak h_0=\{X\in\mathfrak k:\Phi(X)\text{ is diagonal}\}
$$
is an abelian Cartan subalgebra. This includes empty compact rows and rows of real dimension two.

**Proof.** Diagonal matrices commute, so injectivity of $\Phi$ makes $\mathfrak h_0$ abelian and hence nilpotent. Every diagonal with entries $0,t_i,-t_i$ on the first row and $0,s_j,-s_j$ on the second belongs to the paired orthogonal algebra and is fixed by the Cartan involution. Proposition 36 therefore gives its unique preimage in $\mathfrak k$.

Let $X$ normalize $\mathfrak h_0$. Entries of $\Phi(X)$ between distinct rows already vanish. For distinct indices $i,j$ in the same row, some plane diagonal $H\in\mathfrak h_0$ has diagonal entries $h_i\ne h_j$: a plane coordinate distinguishes an unpaired coordinate from a plane coordinate, distinguishes different planes, and distinguishes the two signs of the same plane. There are no two distinct unpaired coordinates in one row. Since $[H,X]\in\mathfrak h_0$,
$$
0=\Phi([H,X])_{ij}=(h_i-h_j)\Phi(X)_{ij}.
$$
It follows that $\Phi(X)_{ij}=0$. Thus $X\in\mathfrak h_0$, proving that $\mathfrak h_0$ is self-normalizing. The nilpotent, self-normalizing subalgebra $\mathfrak h_0$ is Cartan. This completes the proof. $\square$

**Proposition 40.** In Proposition 39, taking the diagonal entry on the first coordinate of each plane defines a complex linear isomorphism
$$
q:\mathfrak h_0\longrightarrow\mathbb C^{I\sqcup K}.
$$
Its inverse sends $(t_i\mid s_j)$ to the compact preimage of the paired diagonal with row entries $0,t_i,-t_i$ and $0,s_j,-s_j$. In particular the coordinate functionals $e_i,f_j$ form a basis of $\mathfrak h_0^*$, dual to the inverse images of the coordinate basis under $q$.

**Proof.** Diagonal skew-adjointness forces the entries on opposite coordinates to be negatives. At a fixed coordinate it gives $x=-x$, so the entry vanishes. Thus every diagonal element is determined by the stated plane coordinates. Every assignment of plane coordinates gives a compact preimage by Proposition 36. The map is therefore bijective. Its definition is linear, so it is a linear isomorphism. The assertion about dual bases follows from evaluation on the inverse images of the coordinate vectors. This completes the proof. $\square$

**Proposition 41.** For the Cartan constructed in Proposition 39, the actual compact root set is $R_E(e)\cup R_F(f)$ of Proposition 38, with $e_i,f_j$ the coordinate functionals constructed in Proposition 40. If the selected Cartan of an original compact-weight datum $D$ is $\mathfrak h_0$, the same isomorphism supplies its coordinates and its actual compact root set. No separate diagonal-identification hypothesis is required.

**Proof.** Proposition 40 identifies the image of every Cartan element with the diagonal whose entries are precisely these coordinate functionals and their negatives. The hypotheses of Proposition 38 are therefore consequences of the construction. The equality of the selected Cartan with $\mathfrak h_0$ transports the constructed linear isomorphism to the Cartan of $D$, without changing the ambient elements or their matrices. This completes the proof. $\square$

**Proposition 42.** Let $(e_i)_{i=1}^a$ be a subfamily of a complex basis, and define the positive long-root set
$$
L_a^+=\{e_i-e_j,e_i+e_j:1\leq i<j\leq a\}.
$$
Its displayed enumeration is injective, and
$$
\frac12\sum_{\nu\in L_a^+}\nu=\sum_{i=1}^a(a-i)e_i.
$$
The short-root set $S_a^+=\{e_i:1\leq i\leq a\}$ is disjoint from $L_a^+$, so
$$
\frac12\sum_{\nu\in S_a^+\cup L_a^+}\nu
=\sum_{i=1}^a\left(a-i+\frac12\right)e_i.
$$
If an additive functional $\eta$ has strictly decreasing positive values on the $e_i$, then $L_a^+$, with $S_a^+$ added when an unpaired coordinate is present, is exactly the positive part of the corresponding row root set.

**Proof.** Comparing coefficients in the ambient complex basis determines the least nonzero index, the other index, and the sign of the second coefficient. This proves injectivity. For each $i<j$ the two long roots sum to $2e_i$, and there are $a-i$ choices of $j$. Taking half of their total gives the first formula. A linear functional taking value one on every ambient basis vector takes value one on a short root and value zero or two on the displayed long roots; the two sets are therefore disjoint. Their sums give the second formula.

Strict decrease makes $\eta(e_i-e_j)>0$ precisely for $i<j$. Positivity makes every sum $e_i+e_j$ positive and its negative negative; it also selects $e_i$ from the two short signs. These are all row roots. This completes the proof. $\square$

**Proposition 43.** Let $D$ be an original compact-weight datum with the standard Cartan of Proposition 39. Write $e_1,\ldots,e_a,f_1,\ldots,f_b$ for its coordinate dual basis. Suppose the real parts of their values on $D$'s positive element are strictly decreasing and positive within each row. Put $\epsilon=1$ if $E\ne\varnothing$ and $\epsilon=0$ otherwise, and define $\delta$ from $F$ in the same way. Then the original compact half-sum is
$$
\rho_c=\sum_{i=1}^a\left(a-i+\frac\epsilon2\right)e_i
+\sum_{j=1}^b\left(b-j+\frac\delta2\right)f_j.
$$
The formula includes empty rows and toral even rows.

**Proof.** Proposition 41 identifies the actual compact roots, and Proposition 42 identifies their positive parts and computes each row sum. The two row root sets are disjoint: the linear projection onto the first coordinate span fixes every first-row root and kills every second-row root, so a root belonging to both rows would be zero. Consequently the original positive-root sum is the sum of the two row sums. Each actual root occurs exactly once because its linear functional determines the root, as in Proposition 37. This gives the stated formula. The sums are empty in rank zero, and an even row of rank one has coefficient zero. This completes the proof. $\square$

**Proposition 44.** For the original datum in Proposition 43, the coordinate vector
$$
(a,a-1,\ldots,1\mid b,b-1,\ldots,1)
$$
has a unique preimage $H_0$ under its constructed Cartan coordinate isomorphism. Every compact root has nonzero real value at $H_0$. Replacing the positive element of $D$ by $H_0$ therefore gives a compact-weight datum with the same Cartan, coroots, weight form and noncompact representation, and its compact half-sum is the one in Proposition 43.

**Proof.** Existence and uniqueness follow from Proposition 40. A short root evaluates to a nonzero signed positive integer. A difference of two distinct coordinates in a row evaluates to a nonzero difference of distinct integers. A signed sum evaluates to a nonzero signed sum of positive integers. Proposition 41 exhausts the roots, proving regularity. The regularity requirement is the only condition on the positive element in the definition of the compact-weight datum; all other specified fields are retained. Proposition 43 applies because both coordinate rows of $H_0$ are positive and strictly decreasing. This completes the proof. $\square$

**Proposition 45.** In Proposition 44, suppose the positive element is $H_0$, the unpaired index sets are $\operatorname{Fin}(\epsilon)$ and $\operatorname{Fin}(\delta)$ with $\epsilon,\delta\in\{0,1\}$, and an actual compact weight $\mu\in\mathfrak h_0^*$ has real coordinate rows $(\alpha\mid\beta)$. Then the coordinates of the actual shifted compact weight $\mu+2\rho_c$ are exactly
$$
y_i=\alpha_i+2(a-i)+\epsilon,\qquad
z_j=\beta_j+2(b-j)+\delta.
$$
No integrality hypothesis is required for this equality.

**Proof.** Proposition 43 gives the coordinates of $\rho_c$ in the constructed dual basis. Taking the coordinates of $\mu+2\rho_c$ gives the stated equalities by linearity. Since the coordinates of $\mu$ are the indicated real numbers, these are also the real sites used in the content formulas. Thus the assertion applies to integral and simultaneously half-integral rows. This completes the proof. $\square$

**Proposition 46.** Let $E,I,F,K$ be finite sets with $|E|,|F|\leq1$, and retain the paired index set $J$, opposite involution $\sigma$ and orthogonal form $Q$ of Proposition 36. For every plane coordinate vector $t\in\mathbb C^{I\sqcup K}$, let $D(t)$ be the paired diagonal of Proposition 40. Define
$$
Z=\{X\in\mathfrak{so}(Q):[D(t),X]=0\text{ for every }t\}.
$$
An element $X\in Z$ has $X_{ij}=0$ whenever $i\ne j$ and at least one of $i,j$ is not fixed by $\sigma$. The algebra $Z$ is abelian. If $\theta$ is the signature Cartan involution in these coordinates, then
$$
\frac12(X+\theta X)=\operatorname{diag}(X_{ii}).
$$

**Proof.** Plane coordinate functions separate two distinct indices unless both indices are unpaired. Taking the $(i,j)$ entry of $[D(t),X]=0$ therefore gives the asserted vanishing. The only remaining part outside the plane diagonals is a skew-symmetric matrix on the unpaired coordinates. There are at most two such coordinates. Their skew-symmetric matrices commute: in dimension at most one they vanish, and in dimension two they are scalar multiples of one fixed skew matrix. Plane diagonals commute with each other and with this block. Hence $Z$ is abelian.

The involution fixes the diagonal entries. Two distinct unpaired coordinates must belong to opposite rows, so the involution negates their off-diagonal entries. All other off-diagonal entries already vanish. Taking the average gives exactly the displayed diagonal matrix. This completes the proof. $\square$

**Proposition 47.** Let the original compact-weight datum have the standard compact Cartan of Proposition 39. Let $\mathfrak h$ be the original full Cartan supplied by the bottom-layer datum, with its actual compact inclusion and theta-average compact projection. Under the canonical paired complexification, the image of $\mathfrak h$ is exactly $Z$ of Proposition 46. Its compact projection has matrix
$$
\operatorname{diag}(X_{ii})\qquad(X\in\mathfrak h).
$$

**Proof.** Every compact plane diagonal lies in the full Cartan by the prescribed inclusion. Nondegeneracy of the ambient Killing form makes this full Cartan abelian, so its elements centralize every compact plane diagonal. Thus its image is contained in $Z$.

Conversely $Z$ is abelian by Proposition 46, so every element of $Z$ commutes with the image of the full Cartan. Such an element normalizes that Cartan. A Cartan subalgebra is self-normalizing, so the element belongs to the Cartan. This proves equality. The original projection is the theta average by its defining ambient identity; Proposition 46 computes that average. This completes the proof. $\square$

**Proposition 48.** In Proposition 47, taking the plane diagonal entries and the entries from $E$ to $F$ gives a complex linear isomorphism
$$
q_{\mathrm{full}}:\mathfrak h\longrightarrow
\mathbb C^{I\sqcup K}\times\mathbb C^{E\times F}.
$$
For $(t,u)$ in its codomain, the paired matrix of its inverse is $D(t)+N(u)$, where
$$
N(u)_{e,f}=u(e,f),\qquad N(u)_{f,e}=-u(e,f),
$$
and all other entries of $N(u)$ vanish. Here $e,f$ denote their unpaired coordinate embeddings. In these coordinates the original compact inclusion is $t\mapsto(t,0)$, and the original compact projection is $(t,u)\mapsto t$. Moreover
$$
\dim_{\mathbb C}\mathfrak h=|I|+|K|+|E|\,|F|.
$$

**Proof.** Proposition 46 removes all other off-diagonal entries. Skew-adjointness fixes opposite plane entries as negatives and makes every unpaired diagonal entry zero. Within either unpaired row there is at most one coordinate, so no further skew block remains. Hence the stated entries reconstruct the entire matrix as $D(t)+N(u)$. Both summands belong to $Z$: diagonals commute, and every compact plane diagonal vanishes on the support of $N(u)$. Every pair $(t,u)$ therefore occurs uniquely, giving the linear isomorphism.

The compact inclusion has no entries between distinct rows and has exactly the prescribed plane coordinates, so its second component vanishes. Proposition 47 shows that projection keeps the diagonal part. The dimension formula follows from the dimensions of the two finite function spaces. This completes the proof. $\square$

**Proposition 49.** Replace the unpaired coordinate $u$ in Proposition 48 by $s=\mathrm i u$. These normalized coordinates define a coordinate basis of the original full Cartan and its dual basis. If $\mu$ is any original compact weight, its extension to the full Cartan is $\mu\circ\pi_c$, where $\pi_c$ is the prescribed compact projection. The coefficients of this extension in the full dual basis are the coefficients of $\mu$ in the constructed compact dual basis, followed by zero on every unpaired coordinate.

In particular, when the signature is odd--odd, every compact weight extended by $\pi_c$ has zero additional coordinate.

**Proof.** Multiplication by $\mathrm i$ is a complex linear isomorphism, with inverse multiplication by $-\mathrm i$. For every pair of normalized coordinates $(t,s)$, Proposition 48 gives
$$
(\mu\circ\pi_c)(q_{\mathrm{full}}^{-1}(t,-\mathrm i s))=\mu(q_c^{-1}(t)),
$$
where $q_c$ is the compact coordinate isomorphism of Proposition 40. Evaluation on the full coordinate basis gives the compact coefficients on plane coordinates and zero on unpaired coordinates. In odd--odd signature $E\times F$ has exactly one element, so this is the single additional coordinate. The assertion applies to every compact weight. This completes the proof. $\square$

**Proposition 50.** In Proposition 47, every nonzero root of the original full Cartan restricts nontrivially to the compact Cartan. Consequently the positivity equivalence and the regularity condition in the original bottom-layer datum apply to every full root. More precisely, if $H_c$ is its compact positive element, then for every full root $\alpha$,
$$
\alpha\text{ is positive}\quad\Longleftrightarrow\quad
\operatorname{Re}\alpha(\iota_c H_c)>0,
\qquad
\operatorname{Re}\alpha(\iota_c H_c)\ne0,
$$
where $\iota_c$ is the actual compact inclusion.

**Proof.** Suppose a nonzero full root $\alpha$ vanishes on the compact Cartan, and choose a nonzero vector $X$ in its root space. The root equation shows that $X$ commutes with every compact plane diagonal. Proposition 47 therefore places $X$ in the full Cartan. This Cartan is abelian, so $[T,X]=0$ for every Cartan element $T$. The same root equation gives $\alpha(T)X=0$. Since $\alpha$ is nonzero, some $T$ has $\alpha(T)\ne0$, forcing $X=0$, a contradiction. Every full root thus has nonzero restriction. The two stated conclusions now follow from the positivity and regularity fields of the original datum. This completes the proof. $\square$

**Proposition 51.** Let $J$ be a finite set, let $\sigma:J\to J$ be an involution, and define $Q_{ij}=1$ if $\sigma(i)=j$ and $Q_{ij}=0$ otherwise. Let $\mathfrak g$ be a finite-dimensional complex Lie algebra, let $\mathfrak h$ be a Cartan subalgebra, and suppose a complex Lie algebra isomorphism
$$
F:\mathfrak g\longrightarrow\mathfrak{so}(Q)
$$
has $F(T)=\operatorname{diag}(w_i(T))$ for complex linear functionals $w_i\in\mathfrak h^*$ and every $T\in\mathfrak h$. Then the set of roots of $\mathfrak h$ in $\mathfrak g$ is
$$
\{w_i-w_j:i,j\in J,\ i\ne\sigma(j),\ w_i-w_j\ne0\}.
$$

**Proof.** The $(i,j)$ entry of the bracket with a diagonal matrix is multiplication by $w_i(T)-w_j(T)$. A nonzero root vector has a nonzero entry, and hence its root is one of these differences. Skew-adjointness forces an entry with $i=\sigma(j)$ to vanish. Conversely, for $i\ne\sigma(j)$ the skew-adjoint matrix $E_{ij}-E_{\sigma(j),\sigma(i)}$ is nonzero and has precisely this diagonal weight. Its inverse image under $F$ is therefore a nonzero root vector whenever the difference is nonzero. This proves both inclusions. $\square$

**Proposition 52.** Retain the original full Cartan and normalized dual basis of Propositions 47--49, and suppose $E\times F$ is empty. For $p\in I\sqcup K$, write $e_p$ for the full dual-basis vector indexed by $p$. The full roots are exactly
$$
\{\eta e_p+\eta'e_q:p\ne q,\ \eta,\eta'\in\{1,-1\}\}
$$
if $E\sqcup F$ is empty, and the union of this set with $\{e_p,-e_p:p\in I\sqcup K\}$ otherwise. Thus the actual original full roots have type $D$ in even--even signature and type $B$ in mixed signature, with the usual empty root sets in degenerate ranks.

**Proof.** Proposition 48 shows that every element of the full Cartan has paired matrix $D(t)+N(u)$. Since $E\times F$ is empty, $N(u)=0$. The diagonal weights are $e_p,-e_p$ on each plane and zero on each unpaired coordinate. Apply Proposition 51 to the canonical paired complexification. Differences between distinct plane pairs give the displayed two-coordinate roots. Differences between a plane and an unpaired coordinate give the one-coordinate roots precisely when an unpaired coordinate exists. Opposite entries of one plane are excluded by $i\ne\sigma(j)$, so no $2e_p$ occurs. There is at most one unpaired coordinate under the stated hypotheses. This proves the assertion. $\square$

**Proposition 53.** In odd--odd signature, write $u$ for the entry between the two unpaired coordinates of the original full Cartan and $s=\mathrm i u$ for its normalized extra coordinate. The basis
$$
B=\begin{pmatrix}1&1/2\\ \mathrm i&-\mathrm i/2\end{pmatrix},\qquad
B^{-1}=\begin{pmatrix}1/2&-\mathrm i/2\\1&\mathrm i\end{pmatrix}
$$
on these two coordinates, together with the existing plane bases, gives a complex orthogonal Lie algebra isomorphism that diagonalizes the entire original full Cartan. Its eigenvalues on the additional pair are $s,-s$; all the original plane eigenvalues are unchanged. In the resulting coordinates every index has a distinct opposite index.

**Proof.** Direct multiplication gives $B^{-1}B=BB^{-1}=1$ and
$$
B^{\mathsf T}B=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
B^{-1}\begin{pmatrix}0&u\\-u&0\end{pmatrix}B
=\begin{pmatrix}\mathrm i u&0\\0&-\mathrm i u\end{pmatrix}.
$$
Proposition 48 identifies the original full Cartan with the sum of the plane diagonals and this unpaired skew block. Reordering the plane and unpaired coordinates puts the defining form into the corresponding orthogonal direct sum. Extend $B$ by the identity on all plane coordinates and apply conjugation. The displayed congruence gives the claimed isomorphism of orthogonal Lie algebras, and the second identity gives the asserted full-Cartan diagonalization. This completes the proof. $\square$

**Proposition 54.** Let $P=2a+\epsilon$, $Q=2b+\delta$, with $\epsilon,\delta\in\{0,1\}$, and retain the original full Cartan and normalized dual basis of Propositions 47--49. Index that basis by
$$
J=(\{1,\ldots,a\}\sqcup\{1,\ldots,b\})\sqcup(E\times F),
\qquad |E|=\epsilon,\quad |F|=\delta,
$$
and denote its elements by $e_p$, $p\in J$. The actual full roots are
$$
\{\eta e_p+\eta'e_q:p,q\in J,\ p\ne q,\ \eta,\eta'\in\{1,-1\}\},
$$
with the additional roots $\{e_p,-e_p:p\in J\}$ precisely when $\epsilon+\delta$ is odd. Thus the full root system is $D_{a+b+\epsilon\delta}$ in equal parity and $B_{a+b}$ in mixed parity.

If $e_p^c$ is the constructed compact coordinate dual basis and $\iota_c$ is the original compact inclusion, then
$$
e_p\circ\iota_c=e_p^c\quad\text{on plane indices},\qquad
e_z\circ\iota_c=0\quad(z\in E\times F).
$$

**Proof.** Proposition 52 gives the even--even and mixed full-root sets. Its plane family indexes the entire full basis because $E\times F$ is empty in these cases. In odd--odd signature, Proposition 53 pairs the two unpaired coordinates and diagonalizes the original full Cartan. Proposition 51 now gives precisely the nonzero differences between nonopposite eigenvalue coordinates. These are the displayed two-coordinate roots; the absence of fixed indices excludes one-coordinate roots. Reindexing the additional pair by the singleton $E\times F$ gives the original full dual basis rather than a separate basis. This proves all four parity cases.

The normalized coordinates of the original compact inclusion are $(t,0)$ by Proposition 49 and the inclusion formula in Proposition 48. Evaluating each full dual-basis functional on this inclusion gives the two restriction identities. This completes the proof. $\square$

**Proposition 55.** Let $V$ be a finite-dimensional complex vector space with basis $v_1,\ldots,v_r$, and let $\eta:V\to\mathbb R$ be an additive map. Let $\gamma\in\{0,1\}$, and let $\Phi_\gamma$ consist of the roots $\pm v_i\pm v_j$ for $i\ne j$, together with $\pm v_i$ when $\gamma=1$. Suppose
$$
\eta(v_i)\geq0\quad(1\leq i\leq r),\qquad
\eta(v_i)>\eta(v_j)\quad(1\leq i<j\leq r),
$$
and suppose $\eta(v_i)>0$ for every $i$ when $\gamma=1$. Then
$$
\Phi_\gamma^+=\{\alpha\in\Phi_\gamma:\eta(\alpha)>0\}
=\{v_i-v_j,v_i+v_j:i<j\}\cup
\begin{cases}\varnothing,&\gamma=0,\\\{v_i:1\leq i\leq r\},&\gamma=1,\end{cases}
$$
and
$$
\frac12\sum_{\alpha\in\Phi_\gamma^+}\alpha
=\sum_{i=1}^r\left(r-i+\frac\gamma2\right)v_i.
$$
The assertion includes empty index sets and a zero final height in type $D$.

**Proof.** Strict decrease gives $\eta(v_i-v_j)>0$ exactly when $i<j$. If $i<j$, then $\eta(v_i)>\eta(v_j)\geq0$, so $\eta(v_i+v_j)>0$. Their negatives have negative height. The one-coordinate roots have the prescribed signs when they occur. These observations establish the displayed positive-root set. Linear independence of the basis distinguishes the listed roots. For every $i<j$,
$$
(v_i-v_j)+(v_i+v_j)=2v_i.
$$
There are $r-i$ such pairs with first index $i$. Adding the one-coordinate roots when $\gamma=1$ and dividing by two gives the formula. This completes the proof. $\square$

**Proposition 56.** Retain the original full Cartan $\mathfrak h$, full dual basis $(e_j)_{j\in J}$, compact inclusion $\iota_c$, and original positive system of Proposition 54. Put
$$
r=|J|=a+b+\epsilon\delta,\qquad \gamma=(\epsilon+\delta)\bmod2.
$$
Let $H_c$ be the original compact positive element, and define the real coordinate heights and signs by
$$
h_j=\operatorname{Re}e_j(\iota_c H_c),\qquad
\sigma_j=\begin{cases}-1,&h_j<0,\\1,&h_j\geq0,\end{cases}
\qquad b_j=\sigma_j e_j.
$$
There exists a bijection $f:\{1,\ldots,r\}\to J$ such that $|h_{f(i)}|>|h_{f(j)}|$ for every $1\leq i<j\leq r$. These absolute heights are all positive in mixed parity. If $\rho_{\mathrm{full}}$ is half the sum of the actual full positive roots and $\rho_{\mathrm{res}}$ is half the sum of their compact restrictions counted with multiplicity, then
$$
\rho_{\mathrm{full}}=\sum_{i=1}^r\left(r-i+\frac\gamma2\right)b_{f(i)},\qquad
\rho_{\mathrm{res}}=\sum_{i=1}^r\left(r-i+\frac\gamma2\right)(b_{f(i)}\circ\iota_c).
$$
In odd--odd signature the coefficient of $\rho_{\mathrm{full}}$ on the additional dual-basis coordinate is zero. On plane indices, $b_j\circ\iota_c=\sigma_j e_j^c$, where $e_j^c$ is the original compact coordinate functional; on the additional index this restriction is zero.

**Proof.** Suppose $i\ne j$ and $|h_i|=|h_j|$. Then either $h_i=h_j$ or $h_i=-h_j$. Proposition 54 supplies respectively the full root $e_i-e_j$ or $e_i+e_j$. That root has zero real value on $\iota_c H_c$, contradicting Proposition 50. Thus the absolute heights are distinct. A finite ordering gives $f$. In mixed parity each $e_j$ is a full root, so no height is zero.

Changing coordinate signs preserves the full root set. The basis $(b_j)$ has heights $|h_j|$. Proposition 50 identifies the original full positive roots with roots of positive real value on $\iota_c H_c$. Proposition 55 therefore computes their actual half-sum. Restriction through $\iota_c$ is linear, giving the second formula while retaining each full-root occurrence.

In odd--odd signature the additional coordinate has height zero by Proposition 54. It is consequently last in the strict order of absolute heights. Since $\gamma=0$, its half-sum coefficient is $r-r=0$. The restriction identities follow from Proposition 54 and the definition of $b_j$. This completes the proof. $\square$

**Definition.** Write $\mathfrak k_0$ for the original real compact Lie algebra and $\mathfrak t$ for the constructed complex compact Cartan. Let $q_c:\mathfrak t\to\mathbb C^{I\sqcup K}$ be its coordinate isomorphism. For $t\in\mathbb R^{I\sqcup K}$, define $R(t)\in\mathfrak k_0$ to be the direct sum of the real plane rotations
$$
\begin{pmatrix}0&-t_p\\t_p&0\end{pmatrix}\qquad(p\in I\sqcup K),
$$
with zero entries on the unpaired axes. A vector $T\in\mathfrak t$ is called purely imaginary if its ambient image is $\mathrm i\otimes Y$ for some $Y\in\mathfrak k_0$. A complex linear compact weight $\mu\in\mathfrak t^*$ is real if $\mu(T)\in\mathbb R$ for every such $T$. This is the original real-weight condition in the bottom-layer datum.

**Proposition 57.** For every $u\in\mathbb C^{I\sqcup K}$, the ambient image of the original compact Cartan element $q_c^{-1}(u)$ is
$$
\mathrm i\otimes R(\operatorname{Re}u)-1\otimes R(\operatorname{Im}u).
$$
Consequently, for every $T\in\mathfrak t$, the vector $T$ is purely imaginary if and only if all coordinates of $q_c(T)$ are real.

**Proof.** The paired complexification sends $\mathrm i\otimes R(t)$ to the paired diagonal with plane coordinates $t$. The original compact coordinate map gives the same diagonal for $q_c^{-1}(t)$. Injectivity of the paired complexification proves equality for real $t$. Complex linearity and $u=\operatorname{Re}u+\mathrm i\operatorname{Im}u$ give the displayed decomposition.

Apply the real-part linear map of the complexification to this identity. If the ambient vector is $\mathrm i\otimes Y$, its real part is zero. Hence $R(\operatorname{Im}u)=0$. The indicated matrix entries of $R(t)$ recover every $t_p$, so $R$ is injective and $\operatorname{Im}u=0$. Conversely, real coordinates give exactly $\mathrm i\otimes R(u)$, with $R(u)\in\mathfrak k_0$. This completes the proof. $\square$

**Proposition 58.** Let $(e_p^c)_{p\in I\sqcup K}$ be the constructed original compact dual basis. For every $\mu\in\mathfrak t^*$, write
$$
\mu=\sum_p a_p e_p^c,\qquad a_p\in\mathbb C.
$$
Then $\mu$ is real in the original sense if and only if every $a_p$ is real. The real linear map
$$
W:\mathbb R^{I\sqcup K}\longrightarrow\mathfrak t^*,\qquad
W(t)=\sum_p t_p e_p^c
$$
is injective, and its image is exactly the original real compact-weight space.

**Proof.** The primal coordinate basis has real coordinate vectors, so Proposition 57 makes each primal vector purely imaginary. Evaluating a real weight on the primal basis shows that every $a_p$ is real. Conversely, if all $a_p$ are real and $T$ is purely imaginary, Proposition 57 makes every $q_c(T)_p$ real. Thus
$$
\mu(T)=\sum_p a_p q_c(T)_p\in\mathbb R.
$$
The weight is therefore real. The asserted image characterization follows. Linear independence of the compact dual basis makes $W$ injective. This completes the proof. $\square$

**Proposition 59.** Let $B_c$ be the prescribed real symmetric positive definite bilinear form on the compact dual and let $F$ be the prescribed complex invariant form on the original full Cartan dual. Let $\pi_c$ be the original compact projection and $\iota_c$ the original compact inclusion. Then
$$
B_{\mathrm{coord}}(t,s)=B_c(W(t),W(s))
$$
is a real symmetric positive definite bilinear form, and for every pair of real coordinate vectors $t,s$,
$$
B_{\mathrm{coord}}(t,s)
=\operatorname{Re}F\bigl(W(t)\circ\pi_c,W(s)\circ\pi_c\bigr).
$$
For every plane index $p$, the compact dual-basis functional extends as
$$
e_p^c\circ\pi_c=e_p,
$$
where $e_p$ is the corresponding original full dual-basis functional. Consequently
$$
B_c(e_p^c,e_q^c)=\operatorname{Re}F(e_p,e_q)
$$
for every pair of plane indices $p,q$. Every full weight with zero additional-coordinate coefficients equals the extension of its compact restriction. In particular,
$$
\rho_{\mathrm{full}}=\rho_{\mathrm{res}}\circ\pi_c.
$$

**Proof.** Bilinearity and symmetry pass through the real linear map $W$. If $t\ne0$, Proposition 58 gives $W(t)\ne0$, so positive definiteness of $B_c$ gives $B_{\mathrm{coord}}(t,t)>0$. Proposition 58 also makes both weights in the displayed form comparison real. The prescribed form agreement in the original bottom-layer datum therefore applies.

In the normalized full coordinates, $\pi_c$ retains precisely the plane coordinates. Evaluation on these coordinates proves $e_p^c\circ\pi_c=e_p$. Each $e_p^c$ is real by Proposition 58, so the preceding form comparison gives the asserted basis equality.

The map on full weights given by $\nu\mapsto(\nu\circ\iota_c)\circ\pi_c$ fixes every plane dual-basis vector. A full weight with zero additional coefficients is a linear combination of these vectors, so this map fixes the full weight. Proposition 56 gives the required vanishing for $\rho_{\mathrm{full}}$, while restriction of the full half-sum is $\rho_{\mathrm{res}}$. This proves the final identity. $\square$

**Proposition 60.** Let $V$ be a complex vector space with finite basis $(e_i)_{i\in J}$, let $e_i^*$ be its coordinate functionals, and let $\Phi\subset V$ be the full orthogonal root set of Proposition 54. Suppose $\Phi$ spans $V$ and is endowed with its actual root-system coroot functionals. For every $i\ne j$, the functionals of the indicated roots are
$$
(e_i)^\vee=2e_i^*,\qquad
(e_i-e_j)^\vee=e_i^*-e_j^*,\qquad
(e_i+e_j)^\vee=e_i^*+e_j^*.
$$
The first formula applies when $e_i$ is a root. For every symmetric complex bilinear form $F$ invariant under the actual root reflections, every $x\in V$ and every $\alpha\in\Phi$,
$$
2F(x,\alpha)=\alpha^\vee(x)F(\alpha,\alpha).
$$

**Proof.** The candidate reflections respectively negate one coordinate, interchange two coordinates, or interchange and negate two coordinates. Each preserves the full orthogonal root set. Each candidate functional evaluates to two on its root.

For completeness, two normalized functionals $f,g$ on one root $\alpha$ give reflections whose product is $x\mapsto x+(f-g)(x)\alpha$. Since $(f-g)(\alpha)=0$, its $m$th power is $x\mapsto x+m(f-g)(x)\alpha$. Both reflections permute the finite spanning root set, so their product has finite order on $V$. Characteristic zero and $\alpha\ne0$ imply $f=g$. Apply this uniqueness to the actual coroot functional and each candidate. Finally, invariance gives $F(s_\alpha x,-\alpha)=F(x,\alpha)$; expanding $s_\alpha x=x-\alpha^\vee(x)\alpha$ proves the displayed identity. $\square$

**Proposition 61.** Under Proposition 60, all diagonal entries $F(e_i,e_i)$ are equal. If one-coordinate roots occur, or if $|J|\geq3$, then $F(e_i,e_j)=0$ whenever $i\ne j$. In type $D_2$ the Gram matrix has the form
$$
\begin{pmatrix}c&d\\d&c\end{pmatrix},\qquad c,d\in\mathbb C.
$$

**Proof.** Apply Proposition 60 to the root $e_i-e_j$ and the vector $e_i$. Symmetry and expansion give $F(e_i,e_i)=F(e_j,e_j)$. If $e_j$ is a root, applying the short-root formula at $e_i$, with $i\ne j$, gives $2F(e_i,e_j)=0$.

Otherwise choose a third index $k$. The roots $e_j-e_k$ and $e_j+e_k$, evaluated at $e_i$, give
$$
F(e_i,e_j)-F(e_i,e_k)=0,\qquad
F(e_i,e_j)+F(e_i,e_k)=0.
$$
Hence $F(e_i,e_j)=0$. In dimension two symmetry and equality of the diagonals give precisely the stated matrix form. This completes the proof. $\square$

**Proposition 62.** Retain the actual original compact weight form $B_c$ and coordinate map $W$ of Propositions 58--59. Outside the case $\epsilon=\delta=0$, $a+b=2$, there exists $c>0$ such that
$$
B_c(e_p^c,e_q^c)=c\,\delta_{pq}\qquad(p,q\in I\sqcup K),
$$
where $\delta_{pq}=1$ for $p=q$ and $\delta_{pq}=0$ otherwise. Thus, in any enumeration of the plane coordinates,
$$
B_{\mathrm{coord}}(t,s)=c\sum_p t_p s_p.
$$
In the exceptional even--even case, the coordinate Gram matrix is
$$
\begin{pmatrix}c&d\\d&c\end{pmatrix},\qquad c+d>0,\quad c-d>0.
$$

**Proof.** Proposition 59 identifies the compact Gram entries with the real parts of the full invariant Gram entries. Proposition 61 therefore gives equal compact diagonal entries and zero off-diagonal entries in mixed parity and in full rank at least three. Positive definiteness makes their common real diagonal positive. Compact rank at most one has the same scalar description; in compact rank zero any positive scalar suffices. The only remaining case is even--even full rank two. In particular, odd--odd full rank two has compact rank one and already belongs to the scalar case.

In the exceptional case, symmetry and equality of the diagonals give the displayed real matrix. Evaluating the positive form on the nonzero coordinate vectors $(1,1)$ and $(1,-1)$ gives $c+d>0$ and $c-d>0$. The formula for arbitrary coordinate vectors follows from bilinearity and the finite basis expansion. This completes the proof. $\square$

**Proposition 63.** Let $B_{\mathrm{coord}}$ be the actual original coordinate form of Proposition 62. In the scalar case, Euclidean chamber projections are also projections for $B_{\mathrm{coord}}$. In the exceptional type-$D_2$ case, the same assertion holds for the standard chamber determined by the positive roots $e_0-e_1,e_0+e_1$. Here a projection for $B_{\mathrm{coord}}$ means minimization of $B_{\mathrm{coord}}(\nu-x,\nu-x)$ over the cone on which its pairings with the specified positive roots are nonnegative.

**Proof.** In the scalar case all root pairings and squared distances are multiplied by the same $c>0$. The chamber inequalities and the minimizing points are therefore unchanged. This argument applies to every finite set of specified positive roots.

In type $D_2$, put $u=x_0+x_1$ and $v=x_0-x_1$. For the exceptional matrix in Proposition 62,
$$
B_{\mathrm{coord}}(x,e_0+e_1)=(c+d)u,\qquad
B_{\mathrm{coord}}(x,e_0-e_1)=(c-d)v,
$$
and
$$
B_{\mathrm{coord}}(x,x)=\frac{c+d}{2}u^2+\frac{c-d}{2}v^2.
$$
Both coefficients are positive. The chamber is therefore $u,v\geq0$, and the two distance terms are minimized independently by truncating the corresponding source coordinates at zero. These are also the Euclidean minimizing coordinates. This completes the proof. $\square$

**Proposition 64.** Let $T$ be the original compact Cartan, let $V$ be its real compact-weight space, and let $W:\mathbb R^{I\sqcup K}\to V$ be the real-linear coordinate isomorphism of Proposition 58. Write $B_c$ for the original positive weight form and put $B(x,y)=B_c(Wx,Wy)$. For each full root $\alpha$, there is a unique real coordinate vector $\beta_\alpha$ such that $W\beta_\alpha=\alpha|_T$. Fix the original positive full roots $\Phi^+$, and define
$$
R=\{\beta_\alpha:\alpha\in\Phi^+\},\qquad
\rho_R=\frac12\sum_{\alpha\in\Phi^+}\beta_\alpha,\qquad
\mathcal C_R=\{x:B(x,r)\geq0\text{ for every }r\in R\}.
$$
Then $W\rho_R=\rho|_T$. For every $u,v\in\mathbb R^{I\sqcup K}$, the weight $Wv$ is the original chamber projection of $Wu$ if and only if $v\in\mathcal C_R$ and
$$
B(u-v,u-v)\leq B(u-z,u-z)\qquad(z\in\mathcal C_R).
$$
Consequently this equivalence applies to the original defining projection of $\lambda_a$ after subtracting $\rho_R$ from the coordinate vector of $\mu+2\rho_c$.

**Proof.** Every restricted full root is a real compact weight: its coordinates are integer combinations of the compact coordinate weights because a full coordinate weight restricts either to a compact coordinate weight or to zero. Proposition 58 gives existence and uniqueness of $\beta_\alpha$. Linearity of $W$ proves the half-sum identity, with the sum indexed by full roots. The chamber inequalities correspond term by term. Every real competitor in the original projection is $Wz$ for a unique real coordinate vector $z$, and its squared distance is $B(u-z,u-z)$. This proves both implications. $\square$

**Proposition 65.** Retain the original full Cartan and normalized basis of Proposition 54. There is an enumeration $(b_1,\ldots,b_r)$ of signed full coordinate weights whose real evaluations on the original regular positive element are nonnegative and strictly decreasing. In mixed parity all these evaluations are positive. In this same enumeration, the actual positive full roots are
$$
\{b_i-b_j,b_i+b_j:1\leq i<j\leq r\},
$$
together with $\{b_i:1\leq i\leq r\}$ in mixed parity. The full positive half-sum is
$$
\rho=\sum_{i=1}^r(r-i+\gamma/2)b_i,\qquad
\gamma=(\epsilon+\delta)\bmod2,
$$
and its compact restriction is the restriction of this same sum, with every full-root contribution retained.

**Proof.** Change the sign of each basis weight with negative real evaluation. Regularity on every difference and sum root makes the resulting absolute evaluations pairwise distinct. Enumerate these evaluations in decreasing order. A difference is positive precisely in the displayed order, and every displayed sum is positive; a zero final evaluation is allowed when no one-coordinate roots occur. The short roots force positivity of every evaluation in mixed parity. Proposition 55 gives the two half-sums in this same enumeration. $\square$

**Proposition 66.** Put $n=a+b$, and let $(e_p)_{p\in I\sqcup K}$ be the original compact coordinate weights. The set of distinct nonzero restrictions of the actual full roots is
$$
\{e_p-e_q,e_p+e_q,-(e_p+e_q):p\ne q\},
$$
together with $\{\pm e_p:p\in I\sqcup K\}$ if $\epsilon+\delta>0$. Thus the restricted set has the long orthogonal roots in even--even signature and also the short orthogonal roots in every other parity.

**Proof.** The full coordinate indices are $(I\sqcup K)\sqcup(E\times F)$, where $|E|=\epsilon$ and $|F|=\delta$. Full plane weights restrict to $e_p$, and weights indexed by $E\times F$ restrict to zero. There is at most one index in $E\times F$. Restricting a full root therefore gives a displayed long root or a short root; nonvanishing excludes zero. Every long root has its full plane-root preimage. A short root lifts to a full short root in mixed parity, and to the sum or difference of a plane weight and the additional weight in odd--odd signature. No short root occurs in even--even signature. $\square$

**Proposition 67.** The original positive restricted-root set admits signed compact coordinates in which it is precisely the standard positive long orthogonal roots, together with the standard positive short roots when $\epsilon+\delta>0$. The actual real coordinate form in these signed coordinates is a positive scalar coordinate form outside the exceptional even--even rank-two case. In that exceptional case its diagonal Gram entries remain equal, and the positive-long-root chamber projection is the Euclidean chamber projection.

**Proof.** Apply the sign and order construction of Proposition 65 to the restricted set in Proposition 66 and the original compact positive element. Positivity of a restricted root is equivalent to positivity of its evaluation on that element. This identifies the positive set in the complex compact weights. Under $W$, the corresponding signed real coordinate basis maps to the signed complex coordinate basis; sums, differences and the one-coordinate roots correspond exactly. Injectivity of $W$ gives equality of the real positive-root sets. Changing a basis vector to its negative preserves every diagonal Gram entry and preserves a scalar diagonal Gram matrix. Proposition 63 therefore applies in the scalar case and, using the equal diagonal entries, in the exceptional rank-two case. $\square$

**Proposition 68.** Let $\alpha\in\mathbb N^a$ and $\beta\in\mathbb N^b$ be weakly decreasing, and suppose $r=a+b\geq1$. Form the multiset
$$
S=\{\alpha_i+2(a-i)+\epsilon\}_{i=1}^a\sqcup
  \{\beta_j+2(b-j)+\delta\}_{j=1}^b.
$$
Enumerate its occurrences as $b_1\geq\cdots\geq b_r$. For arbitrary $\kappa,t\in\mathbb R$, define
$$
c_i=\max\left(0,b_i+t-\kappa-n_<(b_i)-\frac{m(b_i)-1}{2}\right),
$$
where $m(B)$ is the multiplicity of $B$ in $S$ and $n_<(B)$ counts smaller occurrences. In any real coordinate basis $(u_i)_{i=1}^r$, the vector $\sum_i c_i u_i$ is the Euclidean projection of
$$
\sum_{i=1}^r\bigl(b_i+t-(r-i+\kappa)\bigr)u_i
$$
onto the chamber $x_1\geq\cdots\geq x_r\geq0$.

**Proof.** Apply the content projection of Proposition 1 with parameter $\kappa-t$. Its source coordinates are exactly $b_i+t-(r-i+\kappa)$, and its target coordinates are the displayed $c_i$. The inequalities defining this chamber are exactly those of the positive short and long orthogonal roots. The squared-distance inequality in Proposition 1 therefore proves the asserted chamber projection. $\square$

**Proposition 69.** Retain the original compact and full Cartans and their normalized coordinate bases. Put $n=a+b$ and $\kappa=(\epsilon+\delta)/2$. Change the signs of the compact coordinate weights so that their evaluations on the original regular positive element are nonnegative, and enumerate the resulting weights as $b_1,\ldots,b_n$ in strictly decreasing evaluation order. When $\epsilon+\delta>0$, every such evaluation is positive. Then the original positive full-root half-sum restricts to
$$
\rho|_{\mathfrak t}=\sum_{i=1}^n(n-i+\kappa)b_i.
$$
This formula uses the multiplicities of the full roots under compact restriction.

**Proof.** Let $J$ be the set of additional full-coordinate indices and put $m=|J|=\epsilon\delta$ and $\gamma=(\epsilon+\delta)\bmod2$. Append the indices in $J$ to the chosen compact order. Every additional coordinate has evaluation zero, whereas every compact evaluation is positive when $J$ is nonempty. There is at most one additional index. The resulting full order therefore satisfies the hypotheses of Proposition 65. The full coefficient at the $i$th compact coordinate is $n+m-i+\gamma/2$. All additional coordinate weights restrict to zero. Thus restriction gives the displayed formula because
$$
m+\gamma/2=(\epsilon+\delta)/2.
$$
The last identity follows in each of the four parity cases. Restriction is applied to the sum indexed by full roots, so equal compact restrictions retain their multiplicities. $\square$

**Proposition 70.** Let $e_p$ be the original compact coordinate weights and let $W$ be their real coordinate map. Suppose the coordinates of a compact weight $\mu$ are
$$
(A_1+t,\ldots,A_a+t\mid B_1+t,\ldots,B_b+t),
$$
where $A_i,B_j\in\mathbb N$ and $t\in\mathbb R$. Define the integer sites
$$
q_i=A_i+2(a-i)+\epsilon,\qquad
q'_j=B_j+2(b-j)+\delta.
$$
Under the original standard compact positive-system choice,
$$
\mu+2\rho_c=W\bigl((q_i+t)_i\mid(q'_j+t)_j\bigr).
$$
For any signed real coordinate basis $r_i=s_i\delta_{f(i)}$, where $s_i\in\{1,-1\}$, $f$ is a coordinate enumeration and $\delta_p$ is the ordinary coordinate basis, the coefficient of a real vector $x$ at $r_i$ is $s_i x_{f(i)}$.

**Proof.** Proposition 45 computes each original shifted-weight coefficient. Substituting $A_i+t$ and $B_j+t$ gives the displayed sites. The coordinate map $W$ has exactly these coefficients, so injectivity of the coordinate representation gives the weight identity. Changing a basis vector by a sign multiplies its coordinate functional by the same sign, which proves the last assertion. $\square$

**Proposition 71.** There exists a single signed compact coordinate enumeration for which both the original positive-coordinate root set of Proposition 64 and the original multiplicity-weighted half-sum have their stated orthogonal formulas. More precisely, for its real basis $(r_i)_{i=1}^n$ the positive-coordinate root set is
$$
\{r_i-r_j,r_i+r_j:i<j\},
$$
together with $\{r_i:1\leq i\leq n\}$ when $\epsilon+\delta>0$, and the half-sum coordinate vector is
$$
\rho_R=\sum_{i=1}^n(n-i+\kappa)r_i.
$$

**Proof.** Choose the compact order by the original regular positive element, as in Proposition 67. The real and complex signed basis vectors correspond under $W$. Proposition 69 applies to this prescribed order and gives the half-sum in exactly the same basis. Proposition 64 and injectivity of $W$ then identify its real coordinate vector with the displayed sum. $\square$

**Proposition 72.** Let two weakly decreasing nonnegative integer rows have the sites of Proposition 70, let $S$ be their multiset, and suppose $n=a+b>0$. Write $q_p$ for the site at a coordinate $p$. Let $t,\kappa\geq0$ and set $v_p=q_p+t$. Choose any signed coordinate enumeration $r_i=s_i\delta_{f(i)}$ and define
$$
R=\{r_i:1\leq i\leq n\}\cup\{r_i-r_j,r_i+r_j:i<j\},\qquad
\rho_R=\sum_{i=1}^n(n-i+\kappa)r_i.
$$
Suppose a symmetric positive form $B$ satisfies $B(r_i,r_j)=c\delta_{ij}$ for some $c>0$, and suppose $B(v,\gamma)\geq0$ for every $\gamma\in R$. The $B$-orthogonal projection of $v-\rho_R$ onto the chamber defined by $R$ has its ordinary coordinate at $p$ equal to
$$
\max\left(0,q_p+t-\kappa-n_<(q_p)-\frac{m(q_p)-1}{2}\right),
$$
where $n_<$ and $m$ count occurrences in $S$.

**Proof.** The chamber inequalities say that the signed coefficients $s_i v_{f(i)}$ are decreasing and nonnegative. Since every $v_p$ is nonnegative, a negative sign forces $v_{f(i)}=0$. Thus the signed source coefficients are exactly $v_{f(i)}$, and the integer sites $q_{f(i)}$ are decreasing. Apply Proposition 68 in the basis $(r_i)$. If a sign is negative, $q_{f(i)}+t=0$ forces both $q_{f(i)}=0$ and $t=0$. The content at that site is zero because $\kappa\geq0$. Hence the projected coefficients also agree in the signed and ordinary coordinates. Multiplying the Euclidean form by $c>0$ preserves the distance minimizers. This proves the assertion. $\square$

**Proposition 73.** Retain the original orthogonal Cartan datum and the standard compact positive-system choice. Suppose $\epsilon+\delta>0$. Let $\mu$ have compact coordinates as in Proposition 70, where both integer rows are weakly decreasing and $t\geq0$. Choose the original positive full roots so that $\mu+2\rho_c$ is dominant. Then, at every ordinary compact site $q_p+t$, the corresponding coordinate of the original $\lambda_a(\mu)$ is
$$
\max\left(0,q_p+t-\frac{\epsilon+\delta}{2}
  -n_<(q_p)-\frac{m(q_p)-1}{2}\right).
$$
The formula holds in every compact rank in mixed and odd--odd signature. The resulting compact weight extends by zero on the additional odd--odd coordinate.

**Proof.** Suppose first that $a+b>0$. Proposition 71 supplies one signed basis for the actual chamber and multiplicity-weighted half-sum. Short roots occur because $\epsilon+\delta>0$. Proposition 62 therefore gives a positive scalar coordinate form in this basis; its possible even--even rank-two exception does not occur. Proposition 70 gives the actual shifted source. The original dominance hypothesis is exactly the chamber hypothesis in Proposition 72, by Proposition 64. Apply that proposition with $\kappa=(\epsilon+\delta)/2$ and then use the projection equivalence in Proposition 64. This proves the original defining assertion for $\lambda_a$ without an additional coordinate-projection assumption.

If $a+b=0$, the compact-weight space is zero. Its chamber and every projection consist of the zero vector, so the assertion holds. Finally, every compact weight extends with zero additional coefficients by Proposition 50. $\square$

**Proposition 74.** Let $(e_1,\ldots,e_n)$ be a real coordinate basis, where $n\geq1$, and put
$$
R_D^+=\{e_i-e_j,e_i+e_j:1\leq i<j\leq n\},\qquad
\rho_D=\sum_{i=1}^n(n-i)e_i.
$$
Replacing $e_n$ by $-e_n$ preserves both $R_D^+$ and $\rho_D$. Consequently every signed coordinate enumeration $e_i=s_i\delta_{f(i)}$, with $s_i\in\{1,-1\}$, admits another choice of signs having the same positive-long-root set and half-sum and satisfying $e_n=\delta_{f(n)}$.

**Proof.** A positive long root involving $e_n$ is $e_i-e_n$ or $e_i+e_n$, with $i<n$. Negating $e_n$ interchanges these two roots. Every other positive long root is fixed. The coefficient of $e_n$ in $\rho_D$ is zero. Change the final sign precisely when it is negative. This proves all assertions, including the root-free case $n=1$. $\square$

**Proposition 75.** Let $B$ be the original positive compact weight form expressed in any signed coordinate enumeration $(e_i)_{i=1}^n$. Then
$$
B(x,\gamma)\geq0\quad(\gamma\in R_D^+)
\quad\Longrightarrow\quad
|x_j|\leq x_i\quad(i<j),
$$
where $x_i$ is the coefficient of $x$ at $e_i$. Every Euclidean projection onto this positive-long-root chamber is also the $B$-orthogonal projection.

**Proof.** Outside the even--even rank-two exception, $B$ is a positive scalar coordinate form by Proposition 67. Dividing each root inequality by that scalar gives $x_i-x_j\geq0$ and $x_i+x_j\geq0$, which are equivalent to $|x_j|\leq x_i$. Multiplication of squared distances by a positive scalar preserves their minimizers.

In rank two, write the Gram matrix as $\left(\begin{smallmatrix}c&d\\d&c\end{smallmatrix}\right)$. Its two coefficients $c+d$ and $c-d$ are positive. The positive sum and difference root inequalities are therefore exactly $x_1+x_2\geq0$ and $x_1-x_2\geq0$. Proposition 63 expresses squared distances as the sum of two independently weighted positive squares, and proves that their minimizers agree with the Euclidean minimizers. Changing coordinate signs preserves equality of the diagonal entries and positivity. $\square$

**Proposition 76.** Retain the original Cartan datum in even--even signature. Suppose the compact coordinates of $\mu$ are
$$
(A_1+t,\ldots,A_a+t\mid B_1+t,\ldots,B_b+t),
$$
where $A_i,B_j\in\mathbb N$, both integer rows are weakly decreasing, and $t\geq0$. Use the standard positive compact roots, and choose the original positive full roots so that $\mu+2\rho_c$ is dominant. The ordinary compact coordinate of the original $\lambda_a(\mu)$ at the site $q_p+t$ is
$$
\max\left(0,q_p+t-n_<(q_p)-\frac{m(q_p)-1}{2}\right).
$$
Here the integer sites are $q_i=A_i+2(a-i)$ and $q'_j=B_j+2(b-j)$; $n_<$ and $m$ count smaller sites and site multiplicities in their multiset. The assertion holds in every compact rank.

**Proof.** Suppose first that $n=a+b>0$. Proposition 71 gives a signed enumeration for the original positive-long-root set and half-sum. By Proposition 74, take the final sign to be positive without changing either. The final signed source coefficient is now nonnegative. Proposition 75 gives $|x_j|\leq x_i$ for every $i<j$, so every earlier coefficient is also nonnegative. Proposition 70 then shows that the signed source coefficients equal the original nonnegative sites plus $t$. They are decreasing, since $x_j\leq|x_j|\leq x_i$.

Apply the even--even projection in Proposition 1 to this ordered source. A negative basis sign can occur only at a zero source coefficient, which forces the integer site and $t$ both to be zero. Its content is zero, so the projected vector has the stated ordinary coordinates. Proposition 75 transfers the Euclidean minimizer to the original form, including its rank-two exception. Proposition 64 identifies this with the original defining projection for $\lambda_a$. When $n=0$, the compact-weight space is zero and the assertion follows from its unique projection. $\square$

**Proposition 77.** Retain the original orthogonal Cartan datum and standard compact positive-system choice. Let $P=2a+\epsilon$ and $Q=2b+\delta$, where $\epsilon,\delta\in\{0,1\}$. Let $\mu$ have weakly decreasing compact rows
$$
(A_1+t,\ldots,A_a+t\mid B_1+t,\ldots,B_b+t),
$$
with $A_i,B_j\in\mathbb N$ and $t\geq0$. Choose the original positive full roots to make $\mu+2\rho_c$ dominant. Form the multiset of actual real compact sites
$$
S=\{A_i+t+2(a-i)+\epsilon\}_{i=1}^a\sqcup
  \{B_j+t+2(b-j)+\delta\}_{j=1}^b.
$$
For $B\in S$, let $m(B)$ be its multiplicity and let $n_<(B)$ count the sites strictly smaller than $B$, with multiplicity. Then the corresponding ordinary compact coordinate of the original parameter is
$$
\lambda_a(\mu)_B=
\max\left(0,B-\frac{\epsilon+\delta}{2}-n_<(B)-\frac{m(B)-1}{2}\right).
$$
This formula holds in every parity and every compact rank. The additional odd--odd full coordinate is zero under compact extension. In particular, the integral and genuine half-integral cases correspond to $t=0$ and $t=1/2$.

**Proof.** Proposition 73 proves the assertion when $\epsilon+\delta>0$. Otherwise both parities are zero and Proposition 76 applies. Translation of every integer site by $t$ preserves multiplicities and the numbers of smaller sites, and replaces the integer-site parameter $\kappa$ by $\kappa-t$. Thus these two results give precisely the displayed formula in the actual real sites. The additional full-coordinate assertion is the zero-extension statement of Proposition 50. $\square$

**Proposition 78.** Let $L,R$ be finite sets with involutions $l\mapsto\bar l$ and $r\mapsto\bar r$. Let $a:L\to\mathbb R$ and $b:R\to\mathbb R$ satisfy $a(\bar l)=-a(l)$ and $b(\bar r)=-b(r)$. Put
$$
\mathcal R(a,b)=\{(l,r)\in L\times R:b(r)<a(l)\}.
$$
On the coordinate space indexed by $L\sqcup R$, use the symmetric form pairing each coordinate with its image under the respective involution. Let $N$ be the space of matrices $M$ satisfying
$$
M_{\bar v,\bar u}=-M_{u,v},\qquad
M_{u,v}=0\ \text{unless the grading at }u\text{ exceeds that at }v,
$$
and having both diagonal row blocks zero. Restriction to entries $M_{l,r}$ gives a complex linear isomorphism $N\simeq\mathbb C^{\mathcal R(a,b)}$. For antisymmetric diagonal coordinates $d:L\to\mathbb C$, $e:R\to\mathbb C$, the adjoint action of $\operatorname{diag}(d,e)$ on $N$ has trace
$$
\sum_{(l,r)\in\mathcal R(a,b)}(d(l)-e(r)).
$$

**Proof.** An upper-right entry determines the lower-left entry by $M_{\bar r,\bar l}=-M_{l,r}$. The grading inequalities agree because the grading functions are antisymmetric. Thus arbitrary values on $\mathcal R(a,b)$ extend uniquely to $N$, by zero outside the permitted upper-right entries and by the preceding skew relation on the lower-left block. The commutator with the diagonal matrix multiplies each independent entry by $d(l)-e(r)$. Summing these diagonal coefficients proves the trace formula. $\square$

**Proposition 79.** Retain the original Cartan datum of Proposition 77, with $\mathfrak g_0=\mathfrak{so}(2a+\epsilon,2b+\delta)$. Let $\mathfrak q=\mathfrak l+\mathfrak u$ be a $\theta$-stable parabolic whose compact grading is specified by nonnegative plane coordinates $A_i,B_j$. Let $T$ be a compact Cartan element with real plane coordinates $A'_i,B'_j$ in the normalization $i$ times the real plane rotation. Define the signed row functions
$$
w_A=(0^{\epsilon},(A_i)_{i=1}^a,(-A_i)_{i=1}^a),\qquad
w_B=(0^{\delta},(B_j)_{j=1}^b,(-B_j)_{j=1}^b),
$$
and define $w_{A'},w_{B'}$ in the same way. The original noncompact determinant weight, namely the trace of $\operatorname{ad}(T)$ on $\mathfrak u\cap\mathfrak p$, is
$$
2\rho(\mathfrak u\cap\mathfrak p)(T)=
\sum_{w_B(v)<w_A(u)}\bigl(w_{A'}(u)-w_{B'}(v)\bigr).
$$

**Proof.** The proved signature complexification identifies the real plane rotations with paired diagonal matrices and the Cartan involution with the two row signs. The sum of the positive grading eigenspaces is exactly the matrix space with entries supported on strictly positive grading differences. Its intersection with the negative Cartan eigenspace has both diagonal row blocks zero. Proposition 78 therefore applies. The original rational Levi action on the noncompact radical is its adjoint action, by the tangent compatibility of the original bottom-layer Cartan. The constructed coordinate isomorphism intertwines these actions, so their traces agree. $\square$

**Proposition 80.** Retain Proposition 79. Let a positive grading level contain $r$ first-row coordinates and $s$ second-row coordinates. Let $r_<,r_>,s_<,s_>$ denote the numbers of coordinates in the respective rows with grading strictly below and strictly above this level. On the normalized coordinate planes in this level, the original noncompact determinant weight has coefficients
$$
2s_<+s+\delta\quad\text{on the first row},\qquad
2r_<+r+\epsilon\quad\text{on the second row}.
$$
If $Z$ is the prescribed original Levi datum with ambient lowest weight $(\alpha\mid\beta)$, its prescribed lowest weight consequently has coordinates
$$
\xi_i^{\mathrm O}=\alpha_i-(2s_<+s+\delta),\qquad
\xi_j^{\mathrm O}=\beta_j-(2r_<+r+\epsilon)
$$
on that level.

**Proof.** For a first-row coordinate of positive grading $x$, Proposition 79 gives the number of signed opposite-row coordinates below $x$ minus the number below $-x$. Nonnegativity of the opposite grading gives these two numbers as
$$
\delta+s_<+b,\qquad s_>,
$$
respectively. Their difference is $\delta+2s_<+s$, since $b=s_<+s+s_>$. Interchanging the rows gives the other coefficient. The defining identity for the prescribed original datum is $\mu=\xi^{\mathrm O}+2\rho(\mathfrak u\cap\mathfrak p)$. Evaluation on each normalized plane proves the stated lowest-weight formulas. $\square$

**Proposition 81.** Let $I,K$ be finite sets, let $A:I\to\mathbb R$, $B:K\to\mathbb R$, and consider $\mathfrak{gl}(\mathbb C^{I\sqcup K})$. Put $S=\operatorname{diag}(1_I,-1_K)$ and $\theta(M)=SMS$. The intersection of the positive adjoint grading eigenspaces for $\operatorname{diag}(A,B)$ with the negative eigenspace of $\theta$ consists exactly of matrices with zero diagonal row blocks and off-diagonal support
$$
M_{i,j}=0\ \text{unless }B_j<A_i,\qquad
M_{j,i}=0\ \text{unless }A_i<B_j.
$$
For complex diagonal coordinates $d:I\to\mathbb C$, $e:K\to\mathbb C$, the trace of the diagonal adjoint action on this noncompact unitary nilradical is
$$
\sum_{B_j<A_i}(d_i-e_j)+\sum_{A_i<B_j}(e_j-d_i).
$$

**Proof.** A matrix unit in position $(u,v)$ is an adjoint grading eigenvector with eigenvalue equal to the grading at $u$ minus that at $v$. Every matrix is the sum of its matrix entries times these units. Hence the sum of the positive eigenspaces consists precisely of matrices supported on positive grading differences. The negative Cartan eigenspace imposes the two zero diagonal row blocks. The remaining entries are independent coordinates. The diagonal adjoint action multiplies their upper-right and lower-left entries by $d_i-e_j$ and $e_j-d_i$, respectively. Taking the trace gives the formula. $\square$

**Proposition 82.** Retain the nonnegative orthogonal grading and row weights of Proposition 80. Apply Proposition 81 to its two plane index sets, of cardinalities $a$ and $b$. For a positive grading level containing $r$ first-row and $s$ second-row coordinates, the unitary noncompact determinant weight has coefficients
$$
s_<-s_>,\qquad r_<-r_>
$$
on its first and second rows. Put
$$
\eta_i=\alpha_i+a-1+\epsilon,\qquad
\eta_j=\beta_j+b-1+\delta.
$$
Subtracting the unitary noncompact determinant weight from $\eta$, and subtracting the orthogonal noncompact determinant weight from $(\alpha\mid\beta)$, gives a common difference
$$
(a+b-1+\epsilon+\delta)\mathbf1
$$
on both rows of the level.

**Proof.** Evaluate Proposition 81 on a single coordinate plane. The upper-right and lower-left entries contribute the numbers of opposite-row coordinates strictly below and strictly above the chosen level, with opposite signs. This gives the two stated coefficients. The lower, equal and upper grading subsets partition each row. Thus
$$
(\alpha_i+a-1+\epsilon-s_<+s_>)-
(\alpha_i-2s_<-s-\delta)=a+b-1+\epsilon+\delta.
$$
The second row follows from $a=r_<+r+r_>$ by the same subtraction. $\square$

**Proposition 83.** The assertions of Propositions 80 and 82 hold in the original compact dual basis used for the contents formula in Proposition 77. In particular, the orthogonal weights in these comparisons are the coordinates of the prescribed original Levi lowest weight.

**Proof.** Let $q$ be the proved complex linear isomorphism from the original standard compact Cartan onto its plane coordinate functions. For a plane index $p$, let $T_p=q^{-1}(\mathbf1_p)$, where $\mathbf1_p$ is one at $p$ and zero elsewhere. The original signature complexification identifies $T_p$ with $i$ times the corresponding real rotation; this follows from the already proved real-coordinate ambient formula. For every compact weight $\nu$, the coefficient of $\nu$ in the original compact dual basis at $p$ is $\nu(T_p)$, by duality. Apply Propositions 80 and 82 to these actual elements $T_p$. This proves both original coordinate formulas and the common translation, without a separately assumed identification of coordinate planes. $\square$

**Proposition 84.** Let $\mathfrak g_0$ be the original real semisimple Lie algebra, let $\theta$ be its Cartan involution, and write $\mathfrak g=\mathfrak g_0\otimes_{\mathbb R}\mathbb C$. Let $\mathfrak q=\mathfrak l+\mathfrak u$ be an original $\theta$-stable parabolic with grading $H=iT$, where $T\in\mathfrak g_0$ and $\theta T=T$. Extend $\theta$ complex linearly to $\mathfrak g$. Define
$$
\rho_{\mathfrak u}^{\mathfrak l}(X)=\frac12\operatorname{tr}
  \bigl(\operatorname{ad}(X)|_{\mathfrak u}\bigr)\qquad(X\in\mathfrak l).
$$
Then $\rho_{\mathfrak u}^{\mathfrak l}(\theta X)=\rho_{\mathfrak u}^{\mathfrak l}(X)$ for every $X\in\mathfrak l$. In particular,
$$
\theta X=-X\quad\Longrightarrow\quad\rho_{\mathfrak u}^{\mathfrak l}(X)=0.
$$
On the original full Cartan subalgebra, this character agrees with the original root half-sum $\rho(\mathfrak u)$. Thus for every Cartan weight $\lambda$ and every Cartan element $X$ satisfying $\theta X=-X$,
$$
(\lambda-\rho(\mathfrak u))(X)=\lambda(X).
$$

**Proof.** Since $\theta H=H$, the automorphism $\theta$ commutes with $\operatorname{ad}(H)$ and preserves each grading eigenspace. Hence $\theta$ preserves both its positive eigenspace sum $\mathfrak u$ and its zero eigenspace $\mathfrak l$. Its restriction $E$ to $\mathfrak u$ is a complex linear involution. For every $X\in\mathfrak l$,
$$
E\bigl(\operatorname{ad}(X)|_{\mathfrak u}\bigr)E^{-1}
=\operatorname{ad}(\theta X)|_{\mathfrak u}.
$$
Trace invariance under conjugation proves the first assertion. If $\theta X=-X$, linearity gives $\rho_{\mathfrak u}^{\mathfrak l}(X)=-\rho_{\mathfrak u}^{\mathfrak l}(X)$, and the common value is zero. The original normalization theorem identifies this half-trace with the original root half-sum on the Cartan. Subtracting its zero value proves the final formula. $\square$

**Proposition 85.** Let $J$ be a finite coordinate set, let $r:J\to J$ be an involution, and let $t:J\to\mathbb R$ satisfy $t_{r(j)}=-t_j$ for every $j\in J$. For $s\in\operatorname{GL}(\mathbb C^J)$, put
$$
D(t)=\operatorname{diag}(e^{t_j})_{j\in J},\qquad
A_s(t)=sD(t)s^{-1},\qquad
X_s(t)=s\operatorname{diag}(t_j)_{j\in J}s^{-1}.
$$
Then $\det A_s(t)=1$ and $\operatorname{tr}X_s(t)=0$. Suppose also that $H,G$ are Hermitian matrices satisfying $s^*Hs=G$ and $G_{ij}=0$ whenever $j\ne r(i)$. Then $A_s(t)^*HA_s(t)=H$.

For the original unitary block induction coordinates, take $s$ to be the prescribed split basis and take $r$ to exchange the reversed coordinates within each block. The original split Gram matrix has precisely the required support. Consequently $A_s(t)$ is an actual element of the prescribed unitary real group, and every integral determinant power is trivial on these positive split torus elements.

**Proof.** Reindexing by $r$ gives $\sum_jt_j=-\sum_jt_j$, so $\sum_jt_j=0$. Therefore
$$
\det A_s(t)=\prod_je^{t_j}=e^{\sum_jt_j}=1,\qquad
\operatorname{tr}X_s(t)=\sum_jt_j=0.
$$
The $(i,j)$ entry of $D(t)^*GD(t)$ is $e^{t_i+t_j}G_{ij}$. It vanishes when $j\ne r(i)$ and equals $G_{ij}$ when $j=r(i)$. Thus $D(t)^*GD(t)=G$, and conjugating by $s$ proves the form identity. In the original split Gram matrix, a nonzero $(i,j)$ entry requires that $i,j$ lie in the same block and that their positions sum to the block size minus one. These conditions say exactly $j=r(i)$. The prescribed Gram identity for the original split basis therefore applies. Finally $1^n=1$ for every $n\in\mathbb Z$. $\square$

**Proposition 86.** Let $E$ be an actual finite-dimensional representation of an algebraic pair, and let $\chi_n$ be its determinant character to the power $n\in\mathbb N$. Let $b$ be a basis of $E$ and suppose that the matrix of the infinitesimal action of a Lie algebra element $Y$ is $X_s(t)$ as in Proposition 85. Then
$$
d\chi_n(Y)=0.
$$
For every representation $W$ of the same pair, the infinitesimal operators on $W$ and $W\otimes\chi_n$ agree at $Y$.

Retain the original parabolic of Proposition 84. Suppose $Y$ belongs to its original full Cartan, satisfies $\theta Y=-Y$, and has the preceding split matrix in an actual finite-dimensional Levi representation. For every original Cartan weight $\lambda$,
$$
\bigl(\lambda-\rho(\mathfrak u)+d\chi_n\bigr)(Y)=\lambda(Y).
$$

**Proof.** The constructed determinant character has differential $n$ times the trace of the original infinitesimal representation. Proposition 85 makes that trace zero. Twisting adds the scalar $d\chi_n(Y)$ to the infinitesimal operator, so that operator is unchanged. Proposition 84 gives $\rho(\mathfrak u)(Y)=0$, and the final identity follows by evaluating the sum of the three linear functionals at $Y$. $\square$

**Proposition 87.** Retain the original signature Cartan datum with $\mathfrak g_0=\mathfrak{so}(2a+\epsilon,2b+\delta)$. Let $R$ be the real plane rotation specified by grading coordinates $(A\mid B)$, and suppose that the original parabolic grading is $iR$. Every real orthogonal matrix Lie algebra element $Y$ commuting with $R$ defines an actual element $Y_{\mathfrak l}=1\otimes Y$ of the original Levi subalgebra. If $Y^\mathsf T=Y$, then
$$
\theta Y_{\mathfrak l}=-Y_{\mathfrak l},\qquad
\rho_{\mathfrak u}^{\mathfrak l}(Y_{\mathfrak l})=0.
$$
Moreover the realification of every self-adjoint complex matrix is a symmetric real matrix.

**Proof.** The equation $[R,Y]=0$ gives $[iR,1\otimes Y]=0$. Thus $1\otimes Y$ lies in the zero adjoint grading eigenspace, which is the original Levi subalgebra. The original signature Cartan involution is negative transpose on its real orthogonal Lie algebra. Symmetry of $Y$ therefore gives $\theta Y=-Y$, and complex linear extension gives the asserted identity for $Y_{\mathfrak l}$. Proposition 84 proves the half-trace vanishing. Finally realification carries conjugate transpose to real transpose. Hence a self-adjoint complex matrix has symmetric realification. $\square$

**Proposition 88.** Retain the original signature grading of Proposition 87, with all plane grading coordinates nonnegative. For each positive grading value $v$, let $J_v$ be the set of planes of grading $v$, and let $H_v$ be the diagonal Hermitian form with entry $1$ on first-row planes and $-1$ on second-row planes. Let
$$
X_v\in\mathfrak u(H_v)=\{X:X^*H_v+H_vX=0\}\qquad(v>0)
$$
satisfy $X_v^*=X_v$. The realifications of the $X_v$, extended by zero on the residual orthogonal summand and expressed in the original plane order, give an actual element $Y_{\mathfrak l}$ of the original Levi. This element satisfies
$$
\rho_{\mathfrak u}^{\mathfrak l}(Y_{\mathfrak l})=0.
$$

**Proof.** The proved orthogonal rotation-centralizer decomposition sends the zero residual element and the family $(X_v)$ to a real block matrix with positive part the realification of $\operatorname{diag}(X_v)_v$. Reindexing by the original signature-plane bijection preserves the orthogonal-form equation and the rotation-centralizer equation. This constructs the claimed original real centralizer element, and Proposition 87 places its complexification in the original Levi. The block diagonal complex matrix is self-adjoint because every $X_v$ is self-adjoint. Its realification is symmetric by Proposition 87. Reindexing preserves transpose, so the original real centralizer matrix remains symmetric. The vanishing assertion now follows from Proposition 87. $\square$

**Proposition 89.** Let $B$ be a finite set. For every $b\in B$, let $V_b$ be a finite-dimensional complex coordinate space with a nondegenerate Hermitian form $H_b$ having a real matrix. Let $c_b>0$ be pairwise distinct real numbers. On the underlying real space of $V=\bigoplus_{b\in B}V_b$, let $R$ act as multiplication by $ic_b$ on $V_b$. The realification homomorphism gives an isomorphism of topological groups
$$
\prod_{b\in B}\mathrm U(H_b)\ \simeq\
Z_{\mathrm O(\operatorname{Re}H)}(R),\qquad H=\bigoplus_{b\in B}H_b.
$$
All groups carry their matrix-entry topologies. The same conclusion holds for the single weighted-rotation comparison before separating the distinct positive levels.

**Proof.** The preceding matrix centralizer results prove bijectivity of the realification and block-diagonal homomorphisms. If $X=A+iB$, its realification has blocks $\left(\begin{smallmatrix}A&-B\\B&A\end{smallmatrix}\right)$. Thus realification is continuous, and its inverse on the rotation centralizer recovers $A$ and $B$ from the upper-left and lower-left blocks. These inverse coordinate operations are continuous. The inverse of the block-diagonal homomorphism extracts its diagonal blocks, again continuously. The topology of the unit group is detected by the matrix and its inverse; each map preserves inversion. Consequently the matrix-entry continuity proves continuity into the relevant unit subgroups in both directions. Composition gives the stated topological group isomorphism. $\square$

**Proposition 90.** Retain Proposition 89, and let $V_0$ be a finite-dimensional real coordinate space with a nondegenerate symmetric form $H_0$. Extend $R$ by zero on $V_0$, and put
$$
C=Z_{\mathrm O(H_0\oplus\operatorname{Re}H)}(R),\qquad
C^{\mathrm{sp}}=C\cap\mathrm{SO}(H_0\oplus\operatorname{Re}H).
$$
The previously constructed block homomorphisms are isomorphisms of topological groups
$$
\mathrm O(H_0)\times\prod_b\mathrm U(H_b)\simeq C,\qquad
\mathrm{SO}(H_0)\times\prod_b\mathrm U(H_b)\simeq C^{\mathrm{sp}}.
$$
For a topological group $G$, write $G^\circ$ for the connected component of its identity. These isomorphisms identify
$$
C^\circ\simeq\mathrm O(H_0)^\circ\times\prod_b\mathrm U(H_b)^\circ,
\qquad
(C^{\mathrm{sp}})^\circ\simeq\mathrm{SO}(H_0)^\circ\times\prod_b\mathrm U(H_b)^\circ.
$$

**Proof.** The forward maps assemble the zero block and the realifications of the positive blocks. Their inverse maps recover the zero block and then the real and imaginary diagonal blocks of the positive part. Every operation is continuous by Proposition 89 and by continuity of finite matrix coordinate projections. The determinant-one assertion uses the previously proved fact that each positive unitary realification has real determinant one, so the determinant condition is exactly the determinant-one condition on the zero block. Finally a homeomorphism preserves connected components. The connected component of a point in a finite product is the product of the corresponding connected components. Applying these two facts at the identities proves both formulas. $\square$

**Proposition 91.** Let $P=2a+\epsilon$ and $Q=2b+\delta$ as in Proposition 77. Let $R$ be the original real signature rotation with nonnegative plane grading coordinates $(A\mid B)$. Let $H_0$ be its zero-space orthogonal form and let $H_v$ be the Hermitian signature form on the planes of each distinct positive grading value $v$. The original signature-matrix centralizer isomorphism
$$
\mathrm O(H_0)\times\prod_{v>0}\mathrm U(H_v)
\simeq Z_{\mathrm O(P,Q)}(R)
$$
is an isomorphism of topological groups. Under this same isomorphism, an element belongs to the identity component of the centralizer if and only if its zero component belongs to $\mathrm O(H_0)^\circ$ and every positive component belongs to $\mathrm U(H_v)^\circ$.

**Proof.** The original coordinate bijection simultaneously identifies the signature form and rotation with the block forms of Proposition 90. Reindexing matrix entries by a coordinate bijection is continuous, and its inverse reindexes by the inverse bijection and is continuous as well. Thus the original algebraic centralizer isomorphism is the composition of the topological block isomorphism in Proposition 90 and a topological reindexing isomorphism. Its underlying group map is the original one. The connected-component assertion follows from Proposition 90. $\square$

**Proposition 92.** For every finite complex coordinate space $V$, the compact unitary group $\mathrm U(V)$ is path connected.

**Proof.** Let $U\in\mathrm U(V)$. The spectral theorem gives a skew-Hermitian matrix $L$ with $e^L=U$: choose real arguments of the finitely many unitary eigenvalues and conjugate their imaginary diagonal logarithms by a unitary diagonalizing matrix. The curve
$$
[0,1]\longrightarrow\mathrm U(V),\qquad t\longmapsto e^{tL}
$$
is continuous and joins the identity to $U$. It lies in the unitary group because $(tL)^*=-tL$. Given two unitary matrices, concatenate the reverse of the path to the first with the path to the second. The zero-dimensional case is included. $\square$

**Proposition 93.** Let $V$ be a finite-dimensional complex coordinate space with its standard positive Hermitian inner product. Write $A^*$ for the adjoint of an endomorphism $A$ of $V$. Let $H=H^*$ satisfy $H^2=1$, and define
$$
\mathrm U(H)=\{g\in\mathrm{GL}_{\mathbb C}(V):g^*Hg=H\}.
$$
If $p\in\mathrm U(H)$ is positive self-adjoint, its positive square root belongs to $\mathrm U(H)$. Every $g\in\mathrm U(H)$ admits a decomposition $g=kp$, where $p$ is positive self-adjoint and belongs to $\mathrm U(H)$, and $k\in\mathrm U(H)\cap\mathrm U(V)$.

**Proof.** An invertible positive self-adjoint matrix is positive definite. If $p\in\mathrm U(H)$ is self-adjoint, then $pHp=H$, and therefore $HpH=p^{-1}$. Conjugation by $H$ preserves positivity, since $H^*=H=H^{-1}$. The positive square roots satisfy
$$
H p^{1/2}H=(HpH)^{1/2}=(p^{-1})^{1/2}=(p^{1/2})^{-1}.
$$
The first equality follows from uniqueness of the positive square root: the square of $Hp^{1/2}H$ is $HpH$. The last equality follows by the same uniqueness argument applied to the positive inverse of $p^{1/2}$. Multiplication gives $p^{1/2}Hp^{1/2}=H$, proving the first assertion.

For $g\in\mathrm U(H)$, the identity $g^*Hg=H$ also gives $gHg^*=H$. Thus $g^*\in\mathrm U(H)$ and $g^*g\in\mathrm U(H)$. Set $p=(g^*g)^{1/2}$ and $k=gp^{-1}$. The first assertion places both $p$ and $k$ in $\mathrm U(H)$. Moreover
$$
k^*k=p^{-1}g^*gp^{-1}=p^{-1}p^2p^{-1}=1,
$$
so $k\in\mathrm U(V)$. This proves the decomposition. $\square$

**Proposition 94.** Under the hypotheses of Proposition 93, every positive self-adjoint element $p\in\mathrm U(H)$ can be joined to the identity by a continuous path in $\mathrm U(H)$.

**Proof.** Put $q=p^{1/2}\in\mathrm U(H)$ and, for $0\leq t\leq1$, define
$$
a_t=(1-t)1+tq,\qquad b_t=Ha_tH=(1-t)1+tq^{-1},\qquad f_t=a_tb_t^{-1}.
$$
Both $a_t$ and $b_t$ are positive definite and hence invertible. Since $q$ commutes with $q^{-1}$, the matrices $a_t$ and $b_t$ commute. Both matrices are self-adjoint, so $f_t^*=b_t^{-1}a_t=f_t$. The identities $b_t=Ha_tH$ and $H^2=1$ give $f_tHf_t=H$. Consequently $f_t\in\mathrm U(H)$. Matrix multiplication and inversion on invertible matrices are continuous, so $t\mapsto f_t$ is continuous. Finally $f_0=1$ and $f_1=q(q^{-1})^{-1}=q^2=p$. $\square$

**Proposition 95.** Under the hypotheses of Proposition 93, the group $\mathrm U(H)$ is path connected. In particular, this holds for every indefinite unitary group $\mathrm U(r,s)$, including $r=0$, $s=0$ and $r=s=0$.

**Proof.** First let $k\in\mathrm U(H)\cap\mathrm U(V)$. Since $k^{-1}=k^*$, the equation $k^*Hk=H$ implies $kH=Hk$. Write the spectral decomposition as $k=\sum_{\zeta}\zeta E_{\zeta}$, where $\zeta$ ranges over the finitely many eigenvalues and $E_{\zeta}$ is the orthogonal projection onto the corresponding eigenspace. Each eigenvalue has modulus one. Choose real arguments $\theta_{\zeta}$ with $e^{i\theta_{\zeta}}=\zeta$ and put $L=\sum_{\zeta}i\theta_{\zeta}E_{\zeta}$. Then $L^*=-L$ and $e^L=k$. Commutation of $k$ and $H$ implies that every eigenspace is $H$-invariant. Since $H$ is self-adjoint, its orthogonal complement is also $H$-invariant. Thus each $E_{\zeta}$ commutes with $H$, and $LH=HL$.

The continuous path $t\mapsto e^{tL}$ lies in $\mathrm U(V)$ because $L^*=-L$, and it commutes with $H$. It therefore lies in $\mathrm U(H)$ and joins $1$ to $k$. For arbitrary $g\in\mathrm U(H)$, write $g=kp$ as in Proposition 93. Multiply the path to $k$ pointwise by the path to $p$ supplied by Proposition 94. This joins $1$ to $g$. Reversing one such path and concatenating with another joins any two elements. For $H=\operatorname{diag}(1_r,-1_s)$ this is the assertion for $\mathrm U(r,s)$. The argument also includes the zero-dimensional space. $\square$

**Proposition 96.** Retain the original signature coordinates and notation of Proposition 91. Under the original topological group isomorphism
$$
\mathrm O(H_0)\times\prod_{v>0}\mathrm U(H_v)\simeq C,
\qquad C=Z_{\mathrm O(P,Q)}(R),
$$
one has
$$
C^\circ\simeq\mathrm O(H_0)^\circ\times\prod_{v>0}\mathrm U(H_v).
$$
In particular, the image of $\{1\}\times\prod_{v>0}\mathrm U(H_v)$ lies in the identity component of the original orthogonal matrix group.

**Proof.** Each $H_v$ is diagonal with entries $1$ or $-1$, so it is Hermitian and satisfies $H_v^2=1$. Proposition 95 proves that every factor $\mathrm U(H_v)$ is path connected and hence connected. Substituting $\mathrm U(H_v)^\circ=\mathrm U(H_v)$ in the component formula of Proposition 91 proves the displayed equality. The identity of $\mathrm O(H_0)$ belongs to its identity component, so every element with identity zero factor belongs to $C^\circ$. The inclusion $C\to\mathrm O(P,Q)$ is continuous and preserves the identity. It therefore maps $C^\circ$ into the identity component of $\mathrm O(P,Q)$. This proves the final assertion. $\square$

**Proposition 97.** Let $V$ be a finite-dimensional complex coordinate space. Let $H$ be a real Hermitian matrix on $V$ satisfying $H^2=1$, and define
$$
\sigma_H(T)=-HT^*H,\qquad
\mathfrak u(H)=\{X\in\operatorname{End}_{\mathbb C}(V):X^*H+HX=0\}.
$$
The map $\sigma_H$ is a conjugate-linear involution preserving Lie brackets, and its fixed subspace is exactly $\mathfrak u(H)$. Every $T\in\operatorname{End}_{\mathbb C}(V)$ has a unique expression $T=X+iY$ with $X,Y\in\mathfrak u(H)$, namely
$$
X=\frac{T+\sigma_H(T)}2,\qquad
Y=\frac{T-\sigma_H(T)}{2i}.
$$

**Proof.** Adjoint reverses products and conjugates scalars. Using $H^*=H$ and $H^2=1$, one obtains $\sigma_H^2(T)=T$ and
$$
\sigma_H([S,T])=[\sigma_H(S),\sigma_H(T)]
$$
for all $S,T$. Multiplication by $H$ shows that $-HT^*H=T$ is equivalent to $T^*H+HT=0$. Applying $\sigma_H$ to the displayed expressions for $X$ and $Y$ shows that both are fixed by $\sigma_H$; direct substitution gives $T=X+iY$. If $X+iY=0$ with $X,Y$ fixed, applying $\sigma_H$ gives $X-iY=0$. Adding and subtracting yield $X=Y=0$. This proves uniqueness. $\square$

**Proposition 98.** Under the hypotheses of Proposition 97, scalar multiplication induces a complex Lie algebra isomorphism
$$
\Psi_H:\mathbb C\otimes_{\mathbb R}\mathfrak u(H)
\overset{\sim}{\longrightarrow}\operatorname{End}_{\mathbb C}(V),
\qquad z\otimes X\longmapsto zX.
$$
Let $\kappa$ be the conjugation on the tensor product defined by $\kappa(z\otimes X)=\overline z\otimes X$. Then $\Psi_H\circ\kappa=\sigma_H\circ\Psi_H$. These assertions apply to every actual positive-level signature form in Proposition 91, without rank restrictions.

**Proof.** The scalar multiplication map is complex linear. On pure tensors its bracket identity is
$$
\Psi_H([z\otimes X,w\otimes Y])=zw[X,Y]=[zX,wY].
$$
Every tensor can be written as $1\otimes X+i\otimes Y$ with $X,Y\in\mathfrak u(H)$. Proposition 97 proves both surjectivity and triviality of the kernel of $\Psi_H$. Since $\sigma_H(X)=X$ for $X\in\mathfrak u(H)$, the conjugation identity holds on pure tensors and hence on their sums. Each actual positive-level form is a real diagonal matrix with entries $1$ or $-1$, so it satisfies the required Hermitian and involution identities. $\square$

**Proposition 99.** Let $\mathfrak g_0=\mathfrak{so}(P,Q)$ in the original signature coordinates, and let $\mathfrak q\subset\mathbb C\otimes_{\mathbb R}\mathfrak g_0$ be the original chosen $\theta$-stable parabolic. Suppose its grading element is $i\otimes R$, where $R$ is the nonnegative compact rotation of Proposition 91. Write $\mathfrak l$ for its original Levi algebra. For a positive rotation level $v$, let $H_v$ be the corresponding Hermitian signature form and let
$$
\iota_v:\mathfrak u(H_v)\longrightarrow\mathfrak l
$$
be the original real centralizer inclusion, with zero residual component and zero components at every other positive level. There is a complex Lie algebra homomorphism
$$
j_v:\operatorname{End}_{\mathbb C}(V_v)\longrightarrow\mathfrak l
$$
such that $j_v(X)=\iota_v(X)$ for every $X\in\mathfrak u(H_v)$. If $Z$ is a module for the original Levi Harish-Chandra pair and $d\pi:\mathfrak l\to\operatorname{End}_{\mathbb C}(Z)$ is its Lie action, then
$$
a_v(T)=d\pi(j_v(T))
$$
is a complex Lie algebra action on the same vector space, and $a_v(X)=d\pi(\iota_v(X))$ for every real unitary element $X$.

**Proof.** The original realification and coordinate-reindexing homomorphisms give a real Lie algebra homomorphism from the product of positive unitary algebras into the original real rotation centralizer. Inclusion of the $v$-factor is also a Lie algebra homomorphism. Proposition 87 places its image, after $Y\mapsto1\otimes Y$, in the original Levi algebra. These maps therefore give the stated real Lie algebra homomorphism $\iota_v$. Extend it complex linearly to
$$
\iota_v^{\mathbb C}:\mathbb C\otimes_{\mathbb R}\mathfrak u(H_v)\longrightarrow\mathfrak l,
\qquad z\otimes X\longmapsto z\iota_v(X).
$$
The bracket identity follows on pure tensors and then by bilinearity. Define $j_v=\iota_v^{\mathbb C}\circ\Psi_{H_v}^{-1}$. Since $\Psi_{H_v}(1\otimes X)=X$, this gives $j_v(X)=\iota_v(X)$. Composition with the original action $d\pi$ proves all assertions about $a_v$. $\square$

**Proposition 100.** Retain Proposition 99, and write $\kappa_{\mathfrak l}$ for the restriction to $\mathfrak l$ of conjugation relative to the original real algebra $\mathfrak g_0$. Then
$$
\kappa_{\mathfrak l}(j_v(T))=j_v(\sigma_{H_v}(T))
$$
for every $T\in\operatorname{End}_{\mathbb C}(V_v)$. If $\mathcal H$ is an invariant Hermitian form on the original Levi module $Z$, then
$$
\mathcal H(a_v(T)x,y)=\mathcal H(x,-a_v(\sigma_{H_v}(T))y)
$$
for all $T$ and all $x,y\in Z$. Finally, let $\mathfrak u$ be the nilradical of the original parabolic and define its half-trace character by
$$
\rho_{\mathfrak u}(Y)=\tfrac12\operatorname{tr}(\operatorname{ad}(Y)|_{\mathfrak u}),\qquad Y\in\mathfrak l.
$$
If the original Cartan involution is the standard signature Cartan involution and $X\in\mathfrak u(H_v)$ satisfies $X^*=X$, then $\rho_{\mathfrak u}(j_v(X))=0$.

**Proof.** For real unitary $X$, the element $\iota_v(X)$ has the form $1\otimes Y$ with $Y\in\mathfrak g_0$, so it is fixed by original conjugation. Its complex linear extension consequently commutes with the corresponding conjugate-linear involutions. Proposition 98 then gives the displayed identity for $j_v$. Substitute this identity into infinitesimal invariance of the original Hermitian form to obtain the identity for $a_v$. For the final assertion, $j_v(X)=\iota_v(X)$ is exactly the original image of the family supported at $v$. Its only nonzero unitary component is self-adjoint. Proposition 88 therefore gives the required vanishing of the original half-trace character. $\square$

**Proposition 101.** Let $r,s\geq0$, put $n=r+s$, and define
$$
J=\begin{pmatrix}0&-1_n\\1_n&0\end{pmatrix},\qquad
D=\operatorname{diag}(1_r,-1_s),\qquad \widehat D=\operatorname{diag}(D,D).
$$
Let $K$ be the real algebraic matrix group defined, for each commutative real algebra $A$, by
$$
K(A)=\{g\in\mathrm{GL}_{2n}(A):g^{\mathsf T}g=1,\ g^{\mathsf T}Jg=J,\ g^{\mathsf T}\widehat Dg=\widehat D\}.
$$
Write $L=\mathbb R[K]$. There is an isomorphism of complex coordinate Hopf algebras
$$
\mathbb C\otimes_{\mathbb R}L\simeq
\mathbb C[\mathrm{GL}_r]\otimes_{\mathbb C}\mathbb C[\mathrm{GL}_s].
$$
In the standard complex coordinates on the $i$-eigenspace of $J$, the universal defining matrix is block diagonal, and its two blocks are the standard defining coordinate matrices of $\mathrm{GL}_r$ and $\mathrm{GL}_s$.

**Proof.** The group $K$ is the compact algebraic Levi already constructed from the symplectic form, Euclidean form and signed levels $1,-1$ in Section 4. The proved coordinate Hopf algebra isomorphism for that Levi applies with positive level $1$. Use its standard general linear coordinates on both blocks. The two universal blocks are recovered by the corresponding projections of the universal defining matrix; their reassembly is the original universal matrix. The Hopf isomorphism preserves comultiplication and counit, and its point map identifies all complex points with $\mathrm{GL}_r(\mathbb C)\times\mathrm{GL}_s(\mathbb C)$. This proves the assertions, including the cases of empty blocks. $\square$

**Proposition 102.** Retain Proposition 101, and write $C=\mathbb C\otimes_{\mathbb R}L$. Let $M=(M_{ij})\in\mathrm{GL}_n(C)$ be its universal complex defining matrix. The identities
$$
\Delta(M_{ij})=\sum_k M_{ik}\otimes M_{kj},\qquad
\varepsilon(M_{ij})=\delta_{ij}
$$
construct a rational representation $E$ of $K$ on $\mathbb C^n$. For a real point $f:L\to\mathbb R$, let $U_f$ be its matrix on $E$ and let $g_f$ be its original real $2n$-dimensional matrix. If $\mathcal R$ denotes realification, defined by
$$
\mathcal R(A+iB)=\begin{pmatrix}A&-B\\ B&A\end{pmatrix},
$$
then $\mathcal R(U_f)=g_f$.

**Proof.** The universal matrix comes from the proved bialgebra restriction of the general linear coordinate algebra. Its comultiplication and counit identities therefore give the displayed identities. Define the coaction on the standard basis by $e_j\mapsto\sum_i e_i\otimes M_{ij}$. The two identities give coassociativity and counitality. The resulting coefficient matrix is exactly $M$, so its point matrix is obtained by evaluating $M$.

For a real point, the original matrix $g_f$ is symplectic and orthogonal and hence commutes with $J$. It therefore has the form $\left(\begin{smallmatrix}A&-B\\B&A\end{smallmatrix}\right)$. The original symplectic change of basis has upper block $A+iB$. Evaluation of the universal complex block commutes with this change of basis, so $U_f=A+iB$. Realification gives the asserted equality. $\square$

**Proposition 103.** Under the hypotheses of Propositions 101--102, the map $f\mapsto U_f$ on real points is injective, and its image is exactly
$$
\{U\in\mathrm U(n):UD=DU\}=\mathrm U(r)\times\mathrm U(s).
$$

**Proof.** The original real matrix is orthogonal. Proposition 102 and the realification identity for Hermitian forms imply $U_f^*U_f=1$. Preservation of the signed form gives commutation with its signed rotation, which becomes $U_fD=DU_f$ in complex coordinates.

Conversely, let $U$ be unitary and commute with $D$. Its realification is orthogonal, commutes with $J$, and preserves $J$ and $\widehat D$. Evaluation of the original compact Levi coordinate algebra at this real matrix gives a real point $f$. Proposition 102 gives $U_f=U$. Finally, equality of $U_f$ and $U_h$ gives equality of their realifications. The original real matrix coefficients determine every point of $L$, so $f=h$. Since the eigenvalues $1$ and $-1$ of $D$ are distinct, commutation with $D$ is exactly the block diagonal condition, and unitarity holds separately on the two blocks. $\square$

**Proposition 104.** Retain Propositions 101--102. The rational conjugation action of $K_{\mathbb C}$ on $\operatorname{End}_{\mathbb C}(E)$ and the differential of its defining representation construct the algebraic pair $(\mathfrak{gl}_n(\mathbb C),K_{\mathbb C})$. Its defining pair module has the full matrix Lie action and compact coaction of Proposition 102. For every integer $m\geq0$, the determinant pair character constructed from this module has differential
$$
T\longmapsto m\operatorname{tr}(T)
$$
and takes the value $\det(M(k))^m$ at every complex point $k$ of $K$.

**Proof.** Give the endomorphism space of the actual rational defining representation its conjugation coaction, and transport that coaction to matrices using the standard basis. Define the compact Lie inclusion by differentiating the same defining representation. The full matrix action on $E$ has this differential. Endomorphism evaluation is rational and gives its covariance with the conjugation coaction; hence these operations construct the claimed pair module. Apply the determinant pair-character construction to this actual finite-dimensional pair module. Its infinitesimal character is the trace of its Lie action multiplied by $m$, and that action is the full matrix action. At a complex point the determinant coefficient is the determinant of the evaluated defining matrix. Taking its $m$th power proves the point formula. $\square$

**Proposition 105.** On an actual original positive grading level, let $\ell_i$ be the prescribed corresponding-Levi lowest-weight coordinate. Let $\widehat\ell_i$ be the unitary coefficient obtained from the original compact weight by the row translation and subtraction of the unitary noncompact nilradical trace. Then
$$
\widehat\ell_i-\ell_i=\kappa,\qquad\kappa=a+b-1+\epsilon+\delta.
$$
The positive level contains a compact plane, so $a+b>0$ and the natural-number translation has exactly this value.

**Proof.** Apply the established prescribed original first-row or second-row coefficient formula according to the signature of the plane. The positive-level equation gives strict positivity of its grading coordinate. The two formulas have the same difference $\kappa$. Membership of the level in the image of the original grading coordinates gives a compact plane and hence positive total compact rank. $\square$

**Proposition 106.** Retain the actual original coordinates of Proposition 105. Fix a valid local unitary induction datum whose normalized Levi coefficients are the coordinates $\ell_i$. Let $W$ be its prescribed full one-dimensional inducing coefficient. Let $\widehat W$ be an independently specified one-dimensional coefficient with normalized differential
$$
X\longmapsto\sum_i(\widehat\ell_i+\nu_i+\rho_i)X_{ii},
$$
where $\nu_i$ are the same assigned split exponents and $\rho_i$ are the same normalized Borel half-sum terms as for $W$. Suppose that the actual compact action of $\widehat W$ is its complete diagonal character with exponents $\widehat w_i=m_i\widehat\ell_i$, where $m_i=2$ on paired coordinates, $m_i=1$ on unmatched central coordinates and $m_i=0$ on the remaining coordinates. Then, for the actual ambient character $\chi=\det^\kappa$,
$$
\widehat W\simeq W\otimes\chi|_L
$$
as full inducing pair modules.

**Proof.** Proposition 105 gives $\widehat\ell_i=\ell_i+\kappa$. Thus the normalized differential changes by exactly $\kappa\operatorname{tr}$, with each assigned split exponent retained. Put $w_i=\widehat w_i-m_i\kappa$. The displayed compact-exponent equations give the prescribed full compact exponents of $W$, and $\widehat w_i=w_i+m_i\kappa$ gives the complete translated compact character. The existing full inducing-coefficient theorem of Section 4 now identifies the actual pair modules. The proof imposes no nonzero split-exponent hypothesis. $\square$

**Proposition 107.** Let $V=\mathbb C^n$ and $E=\bigwedge V$. For $d\in V^*$, let $\iota_d$ be contraction by $d$. Then
$$
\bigcap_{d\in V^*}\ker\iota_d=\mathbb C1.
$$
On $V\oplus V^*$ put $Q(v,d)=d(v)$, and let the corresponding Clifford algebra act on $E$ by exterior multiplication plus contraction. The normalizer of $\iota(V^*)$ in the Clifford unit group preserves $\mathbb C1$. Its scalar action is a character $\omega$ with nonzero values, characterized by $\rho(u)1=\omega(u)1$. At a scalar-minus-one element its value is $-1$.

**Proof.** Suppose that every contraction annihilates $x\in E$. The contraction identity shows that right multiplication by $x$ commutes with every contraction. Associativity shows that right multiplication by $x$ also commutes with every exterior multiplication. These operators generate the full endomorphism algebra, so right multiplication by $x$ commutes with scalar projection. Evaluation at $1$ gives $x\in\mathbb C1$. The converse follows because contraction annihilates scalars.

Conjugation by a normalizing Clifford unit carries annihilation operators to annihilation operators, so its exterior action preserves the common kernel. Invertibility gives a nonzero scalar action. Multiplication of the operators gives multiplicativity of this scalar. The Clifford scalar $-1$ acts by $-1$, proving the last assertion. $\square$

**Proposition 108.** Let $d_1,\ldots,d_n\in\mathbb R$, and put
$$
q_d(x,y)=\sum_i d_i(x_i^2+y_i^2).
$$
For the split complex quadratic form $Q(u,v)=\sum_i u_iv_i$, the complex-linear map
$$
\Phi_d(x,y)=(x+iy,D(x-iy)),\qquad D=\operatorname{diag}(d_1,\ldots,d_n),
$$
satisfies $Q(\Phi_d(x,y))=\sum_i d_i(x_i^2+y_i^2)$. It induces a homomorphism from the original real Clifford algebra of $q_d$ into the polarized complex Clifford algebra, and hence a homomorphism from the original real Clifford spin group into its unit group. The inverse image of the annihilator normalizer of Proposition 107 therefore carries the constructed character $\omega_d$.

**Proof.** In each coordinate,
$$
(x_i+iy_i)d_i(x_i-iy_i)=d_i(x_i^2+y_i^2).
$$
Summation gives the quadratic identity. Apply the Clifford universal property after the established real-to-complex Clifford homomorphism. Restrict its homomorphism on units to the original real spin group, take the inverse image of the annihilator normalizer, and compose with its vacuum character. Every group and homomorphism in this construction is thereby specified. $\square$

**Proposition 109.** Under the hypotheses of Proposition 108, suppose that $d_i=1$ or $d_i=-1$ for at least one coordinate $i$. Then the actual Clifford scalar $-1$ belongs to the real polarization subgroup of Proposition 108, and
$$
\omega_d(-1)=-1.
$$

**Proof.** The corresponding original real coordinate vector has quadratic value $1$ or $-1$. Its normalized Clifford products give the scalar $-1$ in the original real spin group. The induced Clifford homomorphism sends this element to the scalar $-1$, which normalizes the annihilator polarization. Proposition 107 gives its character value. $\square$

**Proposition 110.** Retain the forms $q_d,Q$ and the polarization $\Phi_d$ of Proposition 108, and suppose that $d_i^2=1$ for every $i$. Let $\rho_d$ be the vector action of the original real group $\operatorname{Spin}(q_d)$. Let $N_d$ be the inverse image, under its Clifford homomorphism, of the annihilator normalizer of Proposition 107. Then
$$
N_d=\{s\in\operatorname{Spin}(q_d):\rho_d(s)J=J\rho_d(s)\},
\qquad J(x,y)=(-y,x).
$$
There is a homomorphism $\pi_d:N_d\longrightarrow U(D)$, where $D=\operatorname{diag}(d_i)$ and $U(D)=\{A\in\operatorname{GL}_n(\mathbb C):A^*DA=D\}$, whose realification is exactly $\rho_d$. The character $\omega_d$ of Proposition 108 is therefore defined on this actual inverse image of the unitary group and satisfies $\omega_d(-1)=-1$ whenever $n>0$.

**Proof.** The inverse of $\Phi_d$ is
$$
(u,v)\longmapsto\left(\frac{u+Dv}{2},\frac{-i(u-Dv)}2\right).
$$
The original Clifford conjugation identity on real vectors extends complex-linearly to every vector. For a real matrix $M$, preservation of the annihilator polarization implies, by evaluating on $(e_j,ie_j)$, that its four real blocks satisfy $M_{11}=M_{22}$ and $M_{12}=-M_{21}$. These are precisely the equations $MJ=JM$. Conversely these equations express $M$ as the realification of a complex matrix and imply preservation of the annihilator. Apply this comparison to both $s$ and $s^{-1}$ to identify the subgroups.

The original spin vector action preserves $q_d$. Passing to its associated symmetric matrix gives preservation of the doubled real form $\operatorname{diag}(D,D)$. The established realification equivalence now gives the homomorphism to $U(D)$ and its exact defining real matrix. Restrict the constructed character through the subgroup equality; Proposition 109 gives its value at $-1$. $\square$

**Proposition 111.** In the notation of Proposition 110, let $F_d$ be the original Clifford action on $E=\bigwedge\mathbb C^n$. For every $s\in N_d$ and every $x\in E$,
$$
F_d(s)x=\omega_d(s)\bigl(\bigwedge\pi_d(s)\bigr)x.
$$
Here $\bigwedge\pi_d(s)$ denotes the exterior-algebra homomorphism induced by the actual defining matrix $\pi_d(s)$.

**Proof.** The complex coordinate vector $(v/2,-iv/2)$ has polarization $(v,0)$. Realification carries this vector to the corresponding vector for $\pi_d(s)v$. The original Clifford conjugation identity therefore gives
$$
F_d(s)(v\wedge x)=\pi_d(s)v\wedge F_d(s)x.
$$
On the scalar line, $F_d(s)1=\omega_d(s)1$ by the definition of the vacuum character. Induction on exterior monomials, followed by linearity, proves the asserted equality for every $x$. $\square$

**Proposition 112.** Put $E=\bigwedge\mathbb C^n$. Let $e_0,\ldots,e_{n-1}$ be the standard basis, let $c_i$ be contraction by its $i$th coordinate covector, and put
$$
T_n=c_{n-1}\cdots c_0,\qquad t_n=e_0\wedge\cdots\wedge e_{n-1}.
$$
For $n=0$, both products are empty products. Then $T_nc_d=0$ for every contraction $c_d$, and $T_n(t_n)=1$. Define the $E$-valued complex bilinear pairing
$$
B_n(x,y)=T_n(\operatorname{rev}(x)y),
$$
where $\operatorname{rev}$ reverses the order of exterior factors. If $F$ is the polarized Clifford action, then
$$
B_n(F(a)x,y)=B_n(x,F(\operatorname{rev}(a))y).
$$
The original real Spin action preserves $B_n$, and $B_n(1,t_n)=1$.

**Proof.** The coordinate contractions anticommute and have square zero. Moving a coordinate contraction through the product $T_n$ places it next to its identical factor, so $T_nc_i=0$. Every covector is a linear combination of the coordinate covectors, giving $T_nc_d=0$. Successive contraction of the ordered product of the distinct standard basis vectors gives $T_n(t_n)=1$.

Reversal gives self-adjointness of exterior multiplication. Self-adjointness of contraction follows by exterior induction from
$$
c_d(v\wedge x)=d(v)x-v\wedge c_d(x)
$$
and $T_nc_d=0$. The Clifford adjoint identity follows because vectors act by the sum of exterior multiplication and contraction. The homomorphism from the original real Clifford algebra commutes with reversal, and reversal of an actual Spin element is its inverse. The adjoint identity therefore gives Spin invariance. The final equality follows from $T_n(t_n)=1$. $\square$

**Proposition 113.** For the actual original unitary Spin pullback $N_d$ and projection $\pi_d$ of Proposition 110,
$$
\omega_d(s)^2\det\pi_d(s)=1\qquad(s\in N_d).
$$
Consequently the constructed character $\eta_d=\omega_d^{-1}$ satisfies
$$
\eta_d(s)^2=\det\pi_d(s),\qquad |\eta_d(s)|=1.
$$
Its value at the actual scalar $-1$ is $-1$ whenever that element is present.

**Proof.** The exterior-algebra homomorphism induced by a matrix $A$ acts on $t_n$ by $\det A$; this follows from the defining alternating property of the determinant. Apply Spin invariance of $B_n$ to $1,t_n$. Proposition 111 and bilinearity give
$$
1=B_n(F_d(s)1,F_d(s)t_n)=\omega_d(s)^2\det\pi_d(s).
$$
The vacuum character has nonzero values, so its inverse has the asserted square. Preservation of the nonsingular Hermitian form gives $|\det\pi_d(s)|=1$. Taking absolute values proves $|\eta_d(s)|=1$. The assertion at $-1$ follows from Proposition 109 and inversion. $\square$

**Proposition 114.** Equip the original real Clifford algebra with its finite-dimensional module topology. Then $\omega_d$ and $\eta_d$ are continuous. Fix an invertible complex matrix $S$ and an involution $r$ of the coordinate indices. In the ordinary unitary group, let
$$
A^+=\left\{S\operatorname{diag}(e^{t_i})S^{-1}:t_i\in\mathbb R,\ t_{r(i)}=-t_i\right\}\cap U(D),
\qquad \widetilde A^+=\pi_d^{-1}(A^+).
$$
The character $\eta_d$ is identically one on the identity component of $\widetilde A^+$.

**Proof.** The vacuum scalar is the composition of the original real Clifford homomorphism, the exterior action evaluated at $1$, and the exterior augmentation. This composition is a real-linear functional on the original finite-dimensional real Clifford algebra, and hence is continuous. Its restriction is $\omega_d$. Since $\omega_d$ never vanishes, its reciprocal $\eta_d$ is continuous.

The displayed set $A^+$ is a subgroup: addition and negation of the parameters give multiplication and inversion. The paired exponents sum to zero, so its determinant is one. Proposition 113 therefore gives $\eta_d(s)^2=1$ on $\widetilde A^+$. A continuous function from its identity component to the discrete set $\{1,-1\}$ is constant. Its value at the identity is one. $\square$

**Proposition 115.** For every coordinate $i$, there is a continuous one-parameter subgroup $r_i:\mathbb R\longrightarrow N_d$ in the original real Spin group with Clifford expression
$$
r_i(t)=\cos t+\sin t\,d_i^{-1}b_i a_i,
\qquad a_i=\iota(e_i,0),\quad b_i=\iota(0,e_i).
$$
Here $\iota$ is the inclusion of the original real quadratic space in its Clifford algebra. These subgroups satisfy
$$
\eta_d(r_i(t))=e^{it},\qquad r_i(\pi)=-1.
$$
For $t=(t_0,\ldots,t_{n-1})\in\mathbb R^n$, put $R(t)=r_0(t_0)\cdots r_{n-1}(t_{n-1})$, with the factors in the displayed order. Then
$$
\eta_d(R(t))=\exp\left(i\sum_jt_j\right).
$$

**Proof.** Apply the established circular-subgroup construction to the original real coordinate vectors, which are orthogonal and have common quadratic value $d_i$. In the polarized exterior action, $d_i^{-1}b_i a_i$ acts on the vacuum by $-i$. Thus $r_i(t)$ acts on the vacuum by $e^{-it}$. The same statement for $-t$ shows that the element and its inverse preserve the vacuum line. Original Clifford conjugation then shows preservation of the annihilator polarization, so the circle lies in the actual subgroup $N_d$. The defining vacuum action gives $\omega_d(r_i(t))=e^{-it}$, hence $\eta_d(r_i(t))=e^{it}$. At $t=\pi$, the original Clifford expression is $-1$. Multiplicativity of the character gives its value on the ordered products. $\square$

**Proposition 116.** Let $L\leq N_d$ be an actual inducing subgroup. Let $A\leq\mathbb R^n$ be a real linear subspace of allowed compact angular parameters, and suppose that $R(t)\in L$ for every $t\in A$. Let $\psi:L\longrightarrow\mathbb C^\times$ be a character with prescribed genuine compact weights $m_i+\tfrac12$, where $m_i\in\mathbb Z$; explicitly, suppose that
$$
\psi(R(t))=\exp\left(i\sum_i(2m_i+1)t_i\right)\qquad(t\in A).
$$
Then $\psi_0=\psi\,\eta_d^{-1}|_L$ has the full compact angular character
$$
\psi_0(R(t))=\exp\left(2i\sum_i m_it_i\right)\qquad(t\in A).
$$
For every connected positive split lift of Proposition 114 and every element $s$ of that lift which belongs to $L$, one has $\psi_0(s)=\psi(s)$.

**Proof.** Divide the displayed original compact character by the character in Proposition 115 and combine the exponentials. Proposition 114 gives $\eta_d(s)=1$ on the connected positive split lift, proving the second assertion for the complete split character. $\square$

**Proposition 117.** Retain the original positive-level coordinates and the actual base coefficient $W$ of Propositions 105--106, together with the actual ambient determinant character of exponent $N=a+b-1+\epsilon+\delta$. Then there exists an auxiliary coefficient $\widehat W$ of dimension one with normalized Lie action
$$
X\longmapsto\sum_i(\widehat\ell_i+\nu_i+\rho_i)X_{ii},
$$
and with complete compact character
$$
k\longmapsto\prod_i a_i(k)^{\widehat w_i},\qquad
\widehat w_i=m_i\widehat\ell_i\in\mathbb Z.
$$
Here $a_i$ are the actual compact split-Cartan coordinates, $m_i$ is two on a paired coordinate, one on an unmatched central coordinate, and zero on the remaining coordinates. The parameters $\nu_i$ and the normalization terms $\rho_i$ are exactly those of $W$. Moreover,
$$
\widehat W\simeq W\otimes\det^N|_L.
$$
No auxiliary coefficient or auxiliary action formula is assumed in this existence assertion.

**Proof.** Construct $\widehat W$ by twisting the actual base coefficient by the restriction of the constructed ambient determinant character. The established character-translation theorem gives its complete translated inducing character. Proposition 105 identifies every translated Levi coefficient with the independently calculated original coordinate $\widehat\ell_i$. Substitute these equalities into the full normalized differential; the assigned split exponents and half-sum terms remain unchanged. The translated compact exponents have multiplicities two, one and zero in the three stated cases, giving the displayed complete compact character. The asserted isomorphism follows from the construction. Proposition 106 also identifies every independently specified coefficient satisfying these full prescribed formulas with this constructed coefficient. $\square$

**Proposition 118.** Let $V=\mathbb C^n$, let $Q(u,v)=\sum_i u_iv_i$ on $V\oplus V$, and let $E=\bigwedge V$. The polarized action gives an algebra isomorphism
$$
\Gamma:\operatorname{Cl}(Q)\xrightarrow{\sim}\operatorname{End}_{\mathbb C}(E).
$$
For every $A\in\operatorname{GL}(V)$ and $z\in\mathbb C^\times$, there is a Clifford unit $s(A,z)$ with
$$
\Gamma(s(A,z))x=z^{-1}(\bigwedge A)x\qquad(x\in E).
$$
It satisfies $s(A,z)\iota(u,0)=\iota(Au,0)s(A,z)$. If $v'$ is defined by
$$
\sum_i v'_iu_i=\sum_i v_i(A^{-1}u)_i\qquad(u\in V),
$$
then $s(A,z)\iota(0,v)=\iota(0,v')s(A,z)$.

**Proof.** Exterior multiplication and coordinate contraction generate the full endomorphism algebra. Apply the established Clifford exterior-action isomorphism. The inverse image under this isomorphism of $z^{-1}\bigwedge A$ is a unit, since its inverse is $z\bigwedge A^{-1}$. Naturality of exterior multiplication and contraction gives both intertwining identities. $\square$

**Proposition 119.** For the Clifford unit of Proposition 118,
$$
\operatorname{rev}(s(A,z))s(A,z)
=z^{-2}\det(A)\,1.
$$
In particular this reverse norm is one whenever $z^2=\det A$.

**Proof.** The two intertwining identities show that the reverse norm commutes with every vector generator. The Clifford algebra is isomorphic to the full endomorphism algebra by Proposition 118, so its center consists of scalars. Write the reverse norm as $c1$. In the pairing of Proposition 112, apply Clifford adjointness to $1$ and the top exterior vector. The two exterior eigenvalues are $z^{-1}$ and $z^{-1}\det A$, respectively. Since the pairing of $1$ with the top vector is one, $c=z^{-2}\det A$. $\square$

**Proposition 120.** The split form $Q$ of Proposition 118 is nondegenerate. The unit $s(A,z)$ belongs to the even Clifford algebra and normalizes the entire vector subspace $\iota(V\oplus V)$. If $n>0$ and $z^2=\det A$, then
$$
s(A,z)\in\operatorname{Spin}(Q)
$$
for the existing Clifford definition of the Spin group.

**Proof.** The polar form is $\sum_i(u_iv'_i+u'_iv_i)$, whose radical is zero by evaluation on the coordinate vectors. The operator $\bigwedge A$ commutes with exterior parity. Under $\Gamma$, the Clifford grade involution is conjugation by exterior parity; injectivity of $\Gamma$ therefore gives evenness. The two intertwining identities in Proposition 118 give the full vector normalization, in both directions, since both $A$ and its dual transformation are invertible. Proposition 119 supplies reverse norm one. Apply the established even-normalizer characterization of the native Spin group over a nondegenerate, nonzero quadratic space. $\square$

**Proposition 121.** Let $I$ be a finite set, let $w_i\in\mathbb R$, and put $q_w(x)=\sum_iw_ix_i^2$. There is a complex algebra isomorphism
$$
\operatorname{Cl}_{\mathbb C}((q_w)_{\mathbb C})
\simeq \mathbb C\otimes_{\mathbb R}\operatorname{Cl}_{\mathbb R}(q_w)
$$
which carries the original real Clifford inclusion $j$ to $a\mapsto1\otimes a$. In particular $j$ is injective. Scalar conjugation on the first tensor factor induces a real algebra involution $\tau_w$, and
$$
\tau_w(x)=x\quad\Longleftrightarrow\quad
x=j(a)\ \text{for some }a\in\operatorname{Cl}_{\mathbb R}(q_w).
$$

**Proof.** The canonical scalar-extension isomorphism on the coordinate vector spaces preserves the quadratic forms. Apply the established Clifford base-change isomorphism. The equality on the original inclusion follows from the defining vector identity and the Clifford universal property. Let $r$ be the real-linear map on the tensor product defined by $r(z\otimes a)=\operatorname{Re}(z)a$. This map proves injectivity of the original inclusion. For every tensor $t$, one has $1\otimes r(t)=(t+\overline t)/2$. Thus every tensor fixed by scalar conjugation lies in $1\otimes\operatorname{Cl}_{\mathbb R}(q_w)$, and the converse is immediate. $\square$

**Proposition 122.** Suppose $d_i^2=1$ for every $i$. The polarization $\Phi_d$ of Proposition 108 induces a complex algebra isomorphism
$$
\operatorname{Cl}_{\mathbb C}(Q)
\simeq\mathbb C\otimes_{\mathbb R}\operatorname{Cl}_{\mathbb R}(q_d)
$$
which identifies the original real polarization homomorphism with $a\mapsto1\otimes a$. That original homomorphism is injective. The transported real involution $\tau_d$ has fixed algebra exactly its image and satisfies
$$
\tau_d(\iota(\Phi_d(v)))=\iota(\Phi_d(\overline v)).
$$

**Proof.** The established inverse of $\Phi_d$ makes its quadratic isometry an isometric equivalence. Transport Proposition 121 through the induced Clifford algebra equivalence. Scalar conjugation sends every complex vector generator to its coordinate conjugate, as follows by writing each coordinate as its real part plus $i$ times its imaginary part. Transporting this identity gives the displayed formula. $\square$

**Proposition 123.** For every element $g$ of the actual original unitary Spin pullback $N_d$, its polarized Clifford image is
$$
s(\pi_d(g),\eta_d(g)).
$$
Consequently the map $g\mapsto(\pi_d(g),\eta_d(g))$ is injective.

**Proof.** Proposition 111 and $\eta_d=\omega_d^{-1}$ identify the full exterior action of the original element with the action of the explicit unit in Proposition 118. Injectivity of $\Gamma$ identifies the Clifford units. Equality of both coordinates therefore gives equality of their polarized Clifford images. The injectivity in Proposition 122 gives equality of the original real Spin elements. $\square$

**Proposition 124.** For the real involution $\tau_d$ of Proposition 122, one has
$$
\tau_d(ca)=\overline c\,\tau_d(a),\qquad
\tau_d(\iota(u,v))=\iota(D\overline v,D\overline u).
$$
If $z^2=\det A$, the explicit lift of Proposition 118 satisfies
$$
\Gamma(\tau_d(s(A,z)))1=\overline z\,1.
$$

**Proof.** The first two formulas follow by transporting scalar conjugation through $\Phi_d$. Let $t$ be the top exterior vector and let $W=\Gamma^{-1}(x\mapsto tx)$. Exterior multiplication of $t$ by any vector, on either side, is zero: the resulting alternating product has degree greater than $\dim V$. The full exterior action gives $s(A,z)W=zW$, since $z^{-1}\det A=z$. Moreover, multiplication of $W$ by every creation generator is zero. The second displayed formula therefore shows that multiplication of $\tau_d(W)$ by every annihilation generator is zero. By Proposition 107 its exterior image lies in the vacuum line. This image is nonzero, since $W\ne0$ and both $\tau_d$ and $\Gamma$ are injective. Choose $x$ with $\Gamma(\tau_d(W))x=c1$, where $c\ne0$. Apply $\tau_d$ to $s(A,z)W=zW$ and evaluate at $x$. Cancellation of $c$ gives the asserted vacuum eigenvalue. $\square$

**Proposition 125.** Suppose $A\in U(D)$ and $z^2=\det A$. Then
$$
\tau_d(s(A,z))=s(A,z).
$$
Consequently $s(A,z)$ is the image of an element of the original real Clifford algebra $\operatorname{Cl}_{\mathbb R}(q_d)$.

**Proof.** The unitary identity $A^*DA=D$ implies $A^*D=DA^{-1}$. In contraction coordinates this is
$$
c_{D\overline{Av}}=c_{D\overline v}\circ A^{-1}.
$$
Apply $\tau_d$ to the resulting annihilation intertwining identity of Proposition 118. Proposition 124 and $D^2=1$ give the creation intertwining identity for $\tau_d(s(A,z))$ with the same matrix $A$. The determinant of a unitary matrix has modulus one; $z^2=\det A$ therefore implies $\overline z=z^{-1}$. Proposition 124 supplies the vacuum action $z^{-1}$. Induction on exterior monomials now gives the entire action $z^{-1}\bigwedge A$. Injectivity of $\Gamma$ proves equality with $s(A,z)$. Proposition 122 gives descent to the original real Clifford algebra. $\square$

**Proposition 126.** Suppose $n>0$, $d_i^2=1$, $A\in U(D)$ and $z^2=\det A$. There exists an element of the original real group $\operatorname{Spin}(q_d)$ whose polarized Clifford image is $s(A,z)$.

**Proof.** By Proposition 125 write $s(A,z)=j(a)$ with $a$ in the original real Clifford algebra. The original Clifford inclusion commutes with reversal. Proposition 119 and injectivity therefore make $a$ a real Clifford unit with inverse $\operatorname{rev}(a)$. The inclusion also commutes with the grade involution; Proposition 120 then implies that $a$ is even. Its reverse norm is one.

Complex vector normalization descends to the original real vector space. Indeed, any resulting complex vector has Clifford image fixed by $\tau_d$. Proposition 122 and injectivity of the vector inclusion imply that its original coordinate vector is fixed by coordinate conjugation, hence is real. Conjugation by $a$ thus maps real vectors into real vectors. This linear transformation is injective, and hence surjective in finite dimension. Thus $a$ normalizes the entire original real vector subspace. The form $q_d$ is nondegenerate because every $d_i$ is nonzero. Since $n>0$, the existing real even-normalizer characterization of the native Spin group applies to $a$. $\square$

**Proposition 127.** Suppose $n>0$ and $d_i^2=1$. Define
$$
\widetilde U(D)=\{(A,z)\in U(D)\times\mathbb C^\times:z^2=\det A\},
$$
with componentwise multiplication. Then the homomorphism
$$
N_d\longrightarrow\widetilde U(D),\qquad
g\longmapsto(\pi_d(g),\eta_d(g))
$$
is a group isomorphism. Equivalently, for every $A\in U(D)$ and every $z\in\mathbb C^\times$ with $z^2=\det A$, there exists a unique $g\in N_d$ with $\pi_d(g)=A$ and $\eta_d(g)=z$.

**Proof.** Proposition 126 supplies an original real Spin element with polarized image $s(A,z)$. Both annihilation intertwining identities of Proposition 118 show that this element belongs to the actual unitary pullback $N_d$. Its vacuum action is $z^{-1}$, so its half-determinant is $z$. Comparing its full exterior action with Proposition 111 on the degree-one vectors gives its unitary projection $A$. Thus every pair occurs. Uniqueness follows from Proposition 123. The square identity of Proposition 113 places the coordinate map in $\widetilde U(D)$; multiplicativity of both coordinates makes it a group homomorphism. Bijectivity therefore gives the asserted group isomorphism. $\square$

**Proposition 128.** Suppose $n>0$ and $d_i^2=1$. The unique element of $N_d$ with coordinates $(1,-1)$ in Proposition 127 is the original real Clifford scalar $-1$. Moreover,
$$
\ker\pi_d=\{1,-1\}.
$$

**Proof.** The full exterior action identifies $s(1,-1)$ with the Clifford scalar $-1$. Proposition 123 and injectivity of the original real Clifford inclusion therefore identify the original element with that scalar. If $\pi_d(g)=1$, Proposition 113 gives $\eta_d(g)^2=1$, so $\eta_d(g)=1$ or $-1$. Uniqueness in Proposition 127 identifies $g$ with the identity or the displayed scalar, respectively. Both elements have projection one. $\square$

**Proposition 129.** Suppose $n>0$ and $d_i^2=1$. Let $L\leq N_d$ be any subgroup containing the original scalar $-1$, and let $\psi:L\longrightarrow\mathbb C^\times$ be a character with $\psi(-1)=-1$. Then there exists a unique character $\overline\psi:\pi_d(L)\longrightarrow\mathbb C^\times$ such that
$$
\overline\psi(\pi_d(l))=\psi(l)\eta_d(l)^{-1}\qquad(l\in L).
$$
This is an identity of the complete inducing group characters.

**Proof.** Put $\psi_0=\psi\eta_d^{-1}|_L$. By Proposition 128 the kernel of $\pi_d|_L$ consists of the identity and the original scalar $-1$. At the latter element, both $\psi$ and $\eta_d$ equal $-1$, so $\psi_0$ is one on the entire kernel. The surjective homomorphism $L\longrightarrow\pi_d(L)$ therefore gives the required unique descended character. $\square$

**Proposition 130.** Let $d$ be a unitary block datum satisfying the validity conditions of Section 4. For each block $b$, put $\ell_b=c_b-\rho_{u,b}$. Its split coordinates are indexed by $0\leq j<p_b+q_b$, with $m_b=\min(p_b,q_b)$. There exist integer compact exponents $a_{b,j}$ satisfying
$$
a_{b,j}=\begin{cases}
2\ell_b,&j<m_b,\\
\ell_b,&p_b\ne q_b\text{ and }j=m_b,\\
0,&\text{otherwise}.
\end{cases}
$$

**Proof.** Since $2c_b$ is integral and $2\rho_{u,b}$ is an integer sum of block sizes, $2\ell_b$ is integral. If $p_b\ne q_b$, validity forces the block to be trapezoidal, whose orientation offset is zero. Choose a compact coordinate in its nonempty row. Its prescribed lowest weight is $\ell_b$ plus the integral noncompact shift. Integrality of that actual lowest weight proves $\ell_b\in\mathbb Z$. This gives every displayed exponent, including those on unmatched coordinates. $\square$

**Proposition 131.** Let $\mathfrak b$ be the actual block Borel in the induction coordinates of Section 4, let $S$ be its prescribed split basis, and write $X^S=S^{-1}XS$. For each split coordinate $i$, put
$$
\lambda_i=\ell_{b(i)}+\nu_i+\rho_i,
$$
where $\nu_i$ is its original assigned split exponent and $\rho_i$ the normalized block Borel half-sum. Then
$$
\lambda(X)=\sum_i\lambda_iX^S_{ii}\qquad(X\in\mathfrak b)
$$
is a complex Lie character.

**Proof.** The original block support of $S$ carries the actual block Levi to the corresponding block diagonal algebra in the split coordinates. Inside each block, $\mathfrak b$ is upper triangular. Thus each diagonal entry of $[X^S,Y^S]$ is zero: every off-diagonal summand has a lower-triangular factor, and the diagonal summands commute. The displayed linear functional therefore annihilates every bracket. No condition excluding zero split exponents is used. $\square$

**Proposition 132.** Let $D$ be the original inducing compact coordinate Hopf algebra, and suppose that its complex algebra homomorphisms separate elements. Let $c_i\in D$ be the actual compact split diagonal coordinates. Each $c_i$ is group-like. For every integral family $a=(a_i)$ the element
$$
\zeta_a=\prod_i c_i^{a_i}
$$
is a group-like element, where negative powers are taken in the group of group-like elements. For every complex point $k:D\longrightarrow\mathbb C$,
$$
k(\zeta_a)=\prod_i k(c_i)^{a_i}.
$$

**Proof.** The original compact point homomorphism, conjugated by $S$, takes values in the diagonal matrices by the defining Cartan quotient ideal. Hence each diagonal coordinate is one at the identity and multiplicative on every pair of complex points. Evaluation on the two tensor factors, followed by algebraic point separation, gives $\Delta(c_i)=c_i\otimes c_i$ and $\varepsilon(c_i)=1$. Products and integral powers in the group of group-like elements give the complete rational character and its displayed point values. $\square$

**Proposition 133.** Let $r$ reverse the split coordinate order within each block. For the original assigned parameters and exponents of Propositions 130--131,
$$
\nu_{r(i)}=-\nu_i,\quad \rho_{r(i)}=-\rho_i,\quad
\lambda_i+\lambda_{r(i)}=2\ell_{b(i)},\quad
a_i+a_{r(i)}=2\ell_{b(i)}.
$$
Consequently, for every complex family $(t_i)$ with $t_{r(i)}=t_i$,
$$
\sum_i\lambda_it_i=\sum_i a_it_i.
$$

**Proof.** The prescribed split exponents occur with opposite signs on reflected positions; both are zero at a fixed middle position. The formula $\rho_i=(p_b+q_b-1-2i)/2$ changes sign under reversal. The compact multiplicities in Proposition 130 add to two, including at a fixed middle position. Subtract the two coefficient sums and pair the terms under $r$; each paired sum is zero, and every fixed term is zero. $\square$

**Proposition 134.** In the actual Borel algebraic pair, the rational character $\zeta_a$ of Proposition 132, with the prescribed exponents of Proposition 130, and the full normalized Lie character $\lambda$ of Proposition 131 form an algebraic pair character. In particular,
$$
\lambda(\iota Z)=d\zeta_a(Z)
$$
for every tangent vector $Z$ of the original inducing compact group, where $\iota$ is its specified pair inclusion. The functional $\lambda$ is invariant under the full rational compact adjoint coaction.

**Proof.** The original pair inclusions and compact restrictions identify the derivative of $c_i$ with $(\iota Z)^S_{ii}$. The original reflected coordinates are equal on every complex point, hence equal in $D$; their derivatives therefore agree. Differentiating the integral monomial and applying Proposition 133 gives the tangent identity.

The same original pair identities identify the compact adjoint action in split coordinates with conjugation by the actual diagonal compact point matrix. Its diagonal entries are unchanged, so $\lambda$ is invariant at every complex point. Algebraic point separation gives invariance of the entire rational coaction. These are precisely the tangent and adjoint compatibility conditions for an algebraic pair character. $\square$

**Proposition 135.** The actual induction coordinates, validity of the unitary block datum and the point-separation hypothesis of Proposition 132 construct a one-dimensional normalized inducing pair module $W$ with complete actions
$$
Xw=\left(\sum_i(\ell_{b(i)}+\nu_i+\rho_i)X^S_{ii}\right)w,
\qquad k\cdot w=\left(\prod_i k(c_i)^{a_i}\right)w.
$$
Thus no base coefficient or either of its action formulas is an additional existence hypothesis. Suppose that the full compact lowest weight of $d$ is the original corresponding-Levi lowest weight, in the prescribed compact coordinates. Put $N=a+b-1+\epsilon+\delta$. Using the determinant character constructed in Proposition 136, the independently constructed full coefficients for $d$ and its common translation $d+N$ satisfy
$$
\widehat W\simeq W\otimes\det^{a+b-1+\epsilon+\delta}|_L.
$$
For every actual module $Z$ selected by the original induction coordinates, the translated coordinates select $Z\otimes\det^N$. The translated datum has exactly the auxiliary compact lowest weight in Proposition 105. Every original assigned split exponent and normalized half-sum term is retained, as are the internal unitary noncompact shifts and parallelogram orientation offsets. No hypothesis identifies the minimal-Borel Levi content with the original compact lowest weight.

**Proof.** Twist a trivial one-dimensional pair module by the actual character of Proposition 134. Its dimension is one, its infinitesimal action is $\lambda$, and its rational compact coaction has character $\zeta_a$. Propositions 130--134 give all the displayed formulas. Construct the auxiliary coefficient independently for the translated valid datum. The existing full inducing-coefficient theorem of Section 4 gives the isomorphism. A common translation of a unitary block datum translates its full compact lowest weight by the same constant, retaining all internal shifts and orientation offsets. Proposition 105 therefore identifies that translated lowest weight with the original auxiliary compact coordinates. Apply the existing Section 2.3 tensor and constituent-transport results to the constructed determinant character and its compatible restrictions. The same submodule injection and quotient map give the asserted selected constituent through the principal-series and normalized cohomological inductions, including zero split parameters. $\square$

**Proposition 136.** Let $(\mathfrak g,K_{\mathbb C})$ be an algebraic pair with specified identifications
$$
\mathfrak g\simeq\mathfrak{gl}_{p+q}(\mathbb C),\qquad
K_{\mathbb C}\simeq\operatorname{GL}_p(\mathbb C)\times\operatorname{GL}_q(\mathbb C),
$$
respecting the block diagonal Lie inclusion and the compact adjoint action. The vector space $V=\mathbb C^{p+q}$, with its defining matrix Lie action and the prescribed block diagonal compact action, is a rational module for this given pair. For every integer $n\geq0$, its determinant character $\chi_n$ satisfies
$$
d\chi_n(X)=n\operatorname{tr}(X),\qquad
\chi_n(k)=\det(\operatorname{diag}(k_p,k_q))^n.
$$
Consequently the determinant realization in Proposition 135 is constructed from the given coordinates and is not an additional hypothesis.

**Proof.** Let $T_{ij}$ be the prescribed compact matrix coordinate functions. The compact point identification is multiplicative and maps the identity to the identity matrix. Complex points separate the coordinate algebra of the product of general linear groups. Evaluating in each tensor factor therefore gives
$$
\Delta(T_{ij})=\sum_rT_{ir}\otimes T_{rj},\qquad
\varepsilon(T_{ij})=\delta_{ij}.
$$
These identities define the rational coaction on $V$. Differentiating the coefficient matrix gives exactly the prescribed compact Lie inclusion. The given compact adjoint action is matrix conjugation, so evaluation of the Lie action on $V$ is equivariant at every compact complex point. Point separation gives equivariance for the full rational coactions. Thus both compatibility conditions for a module for the given pair hold. Apply the determinant construction to this actual finite-dimensional pair module. The differential of the determinant is the trace, and evaluation of its rational coefficient is the determinant of the evaluated matrix. Taking the $n$th power proves both formulas. $\square$

**Proposition 137.** Let $\mathfrak g_{\mathbb R}=\mathfrak{so}(D)$ be the original real signature Lie algebra, and let $T$ be its prescribed compact rotation. Suppose the original parabolic grading is $H=iT$. Define
$$
\mathfrak h_{\mathbb R}=\{X\in\mathfrak g_{\mathbb R}:[T,X]=0\}.
$$
The inclusion of $\mathfrak h_{\mathbb R}$ extends to a complex Lie algebra isomorphism
$$
\mathbb C\otimes_{\mathbb R}\mathfrak h_{\mathbb R}\simeq\mathfrak l,
$$
where $\mathfrak l$ is the original Levi algebra. Its inverse is given by the real and imaginary parts in the original real signature algebra.

**Proof.** The original Levi is the centralizer of $H$. Write an element of the complexification uniquely as $z=x+iy$, with $x,y\in\mathfrak g_{\mathbb R}$. Since $i\ne0$, the equation $[iT,z]=0$ is equivalent to $[T,z]=0$. Its real and imaginary parts are $[T,x]=0$ and $[T,y]=0$. Thus $z$ lies in the original Levi precisely when both parts belong to $\mathfrak h_{\mathbb R}$. This gives surjectivity and the stated inverse. Injectivity follows from uniqueness of real and imaginary parts, and scalar extension preserves brackets. $\square$

**Proposition 138.** Assume that all original compact rotation parameters are nonnegative. Let $J_v$ be the set of compact planes at a positive rotation level $v$, let $D_v$ be the signature form on those planes, and let $D_0$ be the original form on the zero rotation space. There is a complex Lie algebra isomorphism
$$
\left(\mathbb C\otimes_{\mathbb R}\mathfrak{so}(D_0)\right)
\times\prod_{v>0}\mathfrak{gl}(\mathbb C^{J_v})\simeq\mathfrak l.
$$
The product ranges over the distinct positive levels, including the empty product when there are none. Changing the Lie coordinates of an original rational Levi module along this isomorphism retains its full original compact coaction and preserves irreducibility.

**Proof.** The established real rotation centralizer decomposition is
$$
\mathfrak h_{\mathbb R}\simeq\mathfrak{so}(D_0)\times\prod_{v>0}\mathfrak u(D_v).
$$
Apply Proposition 137. Scalar extension distributes over the finite product, and the established defining-matrix complexification identifies each $\mathbb C\otimes_{\mathbb R}\mathfrak u(D_v)$ with $\mathfrak{gl}(\mathbb C^{J_v})$. Their composition gives the displayed isomorphism.

Transport the original compact adjoint coaction through that isomorphism and compose the original pair inclusion with its inverse. Pulling back the Lie action leaves the original compact coaction on the module unchanged and satisfies both algebraic-pair compatibility identities. A rational compact submodule is stable under the transported Lie action if and only if it is stable under the original action, because the Lie isomorphism is surjective. The irreducibility assertion follows. $\square$

**Scope.** Propositions 130--136 construct the full normalized unitary inducing coefficients and their determinant comparison on the given unitary pair, with internal noncompact shifts and orientation offsets retained. Propositions 137--138 identify the entire original complex Levi and transport its original rational module, preserving irreducibility. Propositions 107--129 establish the original real unitary Spin group comparison and the complete genuine inducing group-character descent. The original compact factor realization and genuine rational pair-module descent are not asserted by these supporting results. No complete numbered result of Section 6 is claimed.
