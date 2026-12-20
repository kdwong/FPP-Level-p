---
id: classical_fpp.section_four_proofs
title: Signed contents, central weights and local constants in Section 4
kind: theorem
status: proved
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.symplectic_spectral_gap
source:
  spans:
  - artifact: classical-fpp-revised
    locator: Section 4, Lemmas 4.1, 4.2, 4.4 and 4.9; supporting assertions in Propositions 4.3, 4.5 and 4.10
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourZeroFactorLowest
  - ClassicalFPP.SectionFourSelectedZeroFactor
  - ClassicalFPP.SectionFourSelectedZeroPrincipalData
  - ClassicalFPP.SectionFourProposition43Theorem
  - ClassicalFPP.SectionFourZeroFactorInclusion
  - ClassicalFPP.SectionFourZeroFactorCartan
  - ClassicalFPP.SectionFourOriginalPositiveCartanMap
  - ClassicalFPP.SectionFourZeroFactorPositive
  - ClassicalFPP.SectionFourPositiveRootTrace
  - ClassicalFPP.SectionFourZeroFactorRho
  - ClassicalFPP.SectionFourZeroFactorParameterCoordinates
  - ClassicalFPP.SectionFourPositiveFactorCharacter
  - ClassicalFPP.SectionFourZeroFactorCharacter
  - ClassicalFPP.SectionFourCorestrictCompactHighest
  - ClassicalFPP.SectionFourZeroInverseHighestType
  - ClassicalFPP.SectionFourZeroCompactHighest
  - ClassicalFPP.SectionFourZeroGradeCoordinates
  - ClassicalFPP.SectionFourZeroContentHighExponent
  - ClassicalFPP.SectionFourContentThresholdSupport
  - ClassicalFPP.SectionFourOriginalSelectedAmbientSpectrum
  - ClassicalFPP.SectionFourContentChainAxisBounds
  - ClassicalFPP.SectionFourContentChainThresholdBounds
  - ClassicalFPP.SectionFourThresholdGoodRangeContradiction
  - ClassicalFPP.SectionFourProductFirstHighest
  - ClassicalFPP.SectionFourOrderedProductHighest
  - ClassicalFPP.SectionFourProductTypeOccurrence
  - ClassicalFPP.SectionFourZeroFactorTypes
  - ClassicalFPP.SectionFourOriginalCompactHighestCriterion
  - ClassicalFPP.SectionFourZeroGradePair
  - ClassicalFPP.SectionFourZeroGradeTransport
  - ClassicalFPP.SectionFourZeroPrescribedWeight
  - ClassicalFPP.SectionFourChainCoordinateBounds
  - ClassicalFPP.SectionFourSelectedFactorCharacterSpectrum
  - ClassicalFPP.SectionFourContentStagesNormalizedCharacter
  - ClassicalFPP.SectionFourContentStagesSelectedCompatibility
  - ClassicalFPP.SectionFourContentStagesSelectedCharacter
  - ClassicalFPP.SectionFourZeroLeviHarishChandra
  - ClassicalFPP.SectionFourZeroFibreCompactParameter
  - ClassicalFPP.SectionFourZeroFibreSignedOrder
  - ClassicalFPP.SectionFourRelativeFullRho
  - ClassicalFPP.SectionFourContentStagesFullCartan
  - ClassicalFPP.SectionFourContentStagesRho
  - ClassicalFPP.SectionFourZeroSplitProjection
  - ClassicalFPP.SectionFourScalarPairCharacter
  - ClassicalFPP.SectionFourZeroPrincipalNormalization
  - ClassicalFPP.SectionFourZeroSplitCharacters
  - ClassicalFPP.SectionFourZeroSplitCartan
  - ClassicalFPP.SectionFourZeroPrincipalData
  - ClassicalFPP.SectionFourDiagonalLie
  - ClassicalFPP.SectionFourRelativeLowestTypeCorrespondence
  - ClassicalFPP.SectionFourContentStagesRelativeRoots
  - ClassicalFPP.SectionFourContentStagesRelativeSelection
  - ClassicalFPP.SectionFourPacketStagesCorrespondence
  - ClassicalFPP.SectionFourReductiveCentralProjection
  - ClassicalFPP.SectionFourOrdinaryRootCentralProjection
  - ClassicalFPP.SectionFourNestedRelativeTriangular
  - ClassicalFPP.SectionFourNestedRelativeGrading
  - ClassicalFPP.SectionFourNestedRelativePBW
  - ClassicalFPP.SectionFourPBWCenterProjection
  - ClassicalFPP.SectionFourNestedRelativeCenterProjection
  - ClassicalFPP.SectionFourNestedRelativeCoinductionCharacter
  - ClassicalFPP.SectionFourNestedRelativeCartanProjection
  - ClassicalFPP.SectionFourNestedRelativeCharacters
  - ClassicalFPP.SectionFourFilteredDeterminant
  - ClassicalFPP.SectionFourRationalSumDeterminant
  - ClassicalFPP.SectionFourContentStagesRadicalSplit
  - ClassicalFPP.SectionFourZeroSignCoordinates
  - ClassicalFPP.SectionFourGroupAlgebraWeights
  - ClassicalFPP.SectionFourZeroFineOccurrence
  - ClassicalFPP.SectionFourZeroSplitParabolic
  - ClassicalFPP.SectionFourZeroSplitPair
  - ClassicalFPP.SectionFourZeroLeviPair
  - ClassicalFPP.SectionFourZeroFactorAxes
  - ClassicalFPP.SectionFourEnvelopingFiniteTransport
  - ClassicalFPP.SectionFourPairCoordinateHarishChandra
  - ClassicalFPP.SectionFourProductWeightCost
  - ClassicalFPP.SectionFourRawParallelogramSignature
  - ClassicalFPP.SectionFourRawParallelogramExclusion
  - ClassicalFPP.SectionFourRawRectangleSignature
  - ClassicalFPP.SectionFourContentChainInteriorBound
  - ClassicalFPP.SectionFourContentChainBound
  - ClassicalFPP.SectionFourContentStagesRadical
  - ClassicalFPP.SectionFourNestedCompactDegree
  - ClassicalFPP.SectionFourNestedRelativeDegree
  - ClassicalFPP.SectionFourUnitaryBlockSpectralCenters
  - ClassicalFPP.SectionFourRectangleNeighbour
  - ClassicalFPP.SectionFourRectangleBoundaryRows
  - ClassicalFPP.SectionFourRectangleWitnessChoice
  - ClassicalFPP.SectionFourRawContentParity
  - ClassicalFPP.SectionFourRaisedPairStrict
  - ClassicalFPP.SectionFourContentLevelUnitaryRealization
  - ClassicalFPP.SectionFourRawSmallContentExclusion
  - ClassicalFPP.SectionFourDerivedCentralScalars
  - ClassicalFPP.SectionFourZuckermanCentralAction
  - ClassicalFPP.SectionFourConstantCompactLevi
  - ClassicalFPP.SectionFourRationalTangentFixed
  - ClassicalFPP.SectionFourCompactLeviTangentFixed
  - ClassicalFPP.SectionFourOriginalLeviCenterFixed
  - ClassicalFPP.SectionFourContentStagesAmbient
  - ClassicalFPP.SectionFourContentStagesLie
  - ClassicalFPP.SectionFourContentStagesParabolic
  - ClassicalFPP.SectionFourContentStagesAdjoint
  - ClassicalFPP.SectionFourContentStagesRelativeData
  - ClassicalFPP.SectionFourContentTransformStages
  - ClassicalFPP.SectionFourContentTransformDegree
  - ClassicalFPP.SectionFourZeroFactorWeights
  - ClassicalFPP.SectionFourCentralContents
  - ClassicalFPP.SectionFourCentralCharacters
  - ClassicalFPP.SectionFourContentChainMargins
  - ClassicalFPP.SectionFourTranslatedSpectralSeparation
  - ClassicalFPP.SectionFourContentChainSpectralSeparation
  - ClassicalFPP.SectionFourRawContentDatum
  - ClassicalFPP.SectionFourOuterBoundaryRows
  - ClassicalFPP.SectionFourRectangleBoundaryCounting
  - ClassicalFPP.SectionFourCoinductionStages
  - ClassicalFPP.SectionFourContentCompactStages
  - ClassicalFPP.SectionFourNormalizedStagesInput
  - ClassicalFPP.SectionFourRelativeNormalizedInduction
  - ClassicalFPP.SectionFourZuckermanStages
  - ClassicalFPP.SectionFourRawInwardRows
  - ClassicalFPP.SectionFourContentTransformNoWitness
  - ClassicalFPP.SectionFourInwardBoundaryRows
  - ClassicalFPP.SectionFourContentLevelBoundarySelection
  - ClassicalFPP.SectionFourContentLevelExteriorBoundary
  - ClassicalFPP.SectionFourContentChainExteriorBound
  - ClassicalFPP.SectionFourContentChainUnitaryFundamental
  - ClassicalFPP.SectionFourSmallContentGap
  - ClassicalFPP.SectionFourParabolicTwistPositivity
  - ClassicalFPP.SectionFourContentTransformPositivity
  - ClassicalFPP.SectionFourContentTransformFactorNormalization
  - ClassicalFPP.SectionFourContentTransformReversalNorm
  - ClassicalFPP.SectionFourContentTransformReversedLowest
  - ClassicalFPP.SectionFourContentTransformReversalContents
  - ClassicalFPP.SectionFourContentTransformShiftedDirectionalTransfer
  - ClassicalFPP.SectionFourContentTransformSelectedSpectralGap
  - ClassicalFPP.SectionFourContentTransformUnitaryNormalization
  - ClassicalFPP.SectionFourCoarseFullParameterShift
  - ClassicalFPP.SectionFourCoarseAmbientBlockSpectrum
  - ClassicalFPP.SectionFourCoarseSelectedSpectralGap
  - ClassicalFPP.SectionFourChainOuterRows
  - ClassicalFPP.SectionFourChainDirectionalRows
  - ClassicalFPP.SectionFourContentChainDirectionalRows
  - ClassicalFPP.SectionFourUnitaryContentChain
  - ClassicalFPP.SectionFourGradedCommonCharacter
  - ClassicalFPP.SectionFourContentTransformTwistLowest
  - ClassicalFPP.SectionFourContentTransformSelectedWeights
  - ClassicalFPP.SectionFourContentTransformFactors
  - ClassicalFPP.SectionFourContentTransformProductHighest
  - ClassicalFPP.SectionFourContentTransformCompactTransfer
  - ClassicalFPP.SectionFourContentTransformWitnessTypes
  - ClassicalFPP.SectionFourContentTransformDirectionalTransfer
  - ClassicalFPP.SectionFourContentLevelRhoCoefficient
  - ClassicalFPP.SectionFourContentTransformParameterShift
  - ClassicalFPP.SectionFourContentLevelDelta
  - ClassicalFPP.SectionFourContentBoundaryCounting
  - ClassicalFPP.SectionFourContentChainGrading
  - ClassicalFPP.SectionFourSiteContentComplement
  - ClassicalFPP.SectionFourAmbientBoundaryChoice
  - ClassicalFPP.SectionFourCoarseBoundarySelection
  - ClassicalFPP.SectionFourContentChainParabolic
  - ClassicalFPP.SectionFourMatrixParameterPermutation
  - ClassicalFPP.SectionFourAdaptedNativeBlockSpectrum
  - ClassicalFPP.SectionFourContentLevelSiteContent
  - ClassicalFPP.SectionFourContentLevelBlockContents
  - ClassicalFPP.SectionFourCoarseExteriorBoundary
  - ClassicalFPP.SectionFourOriginalCentralSign
  - ClassicalFPP.SectionFourCoarseOuterRows
  - ClassicalFPP.SectionFourPairCharacterInfinitesimalShift
  - ClassicalFPP.SectionFourContentTransformAmbientSpectrum
  - ClassicalFPP.SectionFourCoarseUnitaryNoWitness
  - ClassicalFPP.SectionFourContentTransformGrading
  - ClassicalFPP.SectionFourContentTransformInput
  - ClassicalFPP.SectionFourSignedWeightRoots
  - ClassicalFPP.SectionFourContentSegmentCoordinates
  - ClassicalFPP.SectionFourThresholdSelectedDatum
  - ClassicalFPP.SectionFourCoarseFactorPositiveCartan
  - ClassicalFPP.SectionFourNativeFactorCartanOrder
  - ClassicalFPP.SectionFourCoarseFactorParabolic
  - ClassicalFPP.SectionFourWholeMatrixLeviCharacter
  - ClassicalFPP.SectionFourWholeMatrixParameterSeparation
  - ClassicalFPP.SectionFourMatrixCharacterReindex
  - ClassicalFPP.SectionFourOriginalNativeOrderedParameter
  - ClassicalFPP.SectionFourCoarseFactorOrderedCharacter
  - ClassicalFPP.SectionFourOriginalFactorParameterComparison
  - ClassicalFPP.SectionFourOriginalNativeMatrixGeometry
  - ClassicalFPP.SectionFourCompactLeviPointConjugation
  - ClassicalFPP.SectionFourNativeCompactPointConjugation
  - ClassicalFPP.SectionFourOriginalNativeMatrixCoordinates
  - ClassicalFPP.SectionFourOriginalNativeParameterComparison
  - ClassicalFPP.SectionFourUnitaryMatrixCharacterTransport
  - ClassicalFPP.SectionFourOriginalNativeBlockSpectrum
  - ClassicalFPP.SectionFourRegularGradingParabolic
  - ClassicalFPP.SectionFourSiteContentRestriction
  - ClassicalFPP.SectionFourCoarseSiteContent
  - ClassicalFPP.SectionFourUnitaryBlockSites
  - ClassicalFPP.SectionFourUnitaryBlockProgressionContent
  - ClassicalFPP.SectionFourUnitaryBlockContent
  - ClassicalFPP.SectionFourOriginalNativeParameterCoordinates
  - ClassicalFPP.SectionFourSymplecticWeylSpectrum
  - ClassicalFPP.SectionFourOriginalAmbientParameterSpectrum
  - ClassicalFPP.SectionFourContentTransformParameterCoordinates
  - ClassicalFPP.SectionFourCoarseWitnessMargins
  - ClassicalFPP.SectionFourCoarseBlockContents
  - ClassicalFPP.SectionFour
  - ClassicalFPP.SectionFourContents
  - ClassicalFPP.SectionFourTransfer
  - ClassicalFPP.SectionFourCentral
  - ClassicalFPP.SectionFourCentralCut
  - ClassicalFPP.SectionFourDeformation
  - ClassicalFPP.SectionFourPlane
  - ClassicalFPP.SectionFourZeroReduction
  - ClassicalFPP.SectionFourLineCharacters
  - ClassicalFPP.SectionFourSignPieri
  - ClassicalFPP.SectionFourSignLocalIntegrals
  - ClassicalFPP.SectionFourSignExteriorIntegrals
  - ClassicalFPP.SectionFourSignPeriodicIntegrals
  - ClassicalFPP.SectionFourSignCompactOperator
  - ClassicalFPP.SectionFourSignCompactMultiplicity
  - ClassicalFPP.SectionFourSignCoordinateOperator
  - ClassicalFPP.SectionFourSignPrincipalIntegral
  - ClassicalFPP.SectionFourSignLieIntegral
  - ClassicalFPP.SectionFourTwoLineBorel
  - ClassicalFPP.SectionFourTwoLineIntegral
  - ClassicalFPP.SectionFourTwoLineMultiplicity
  - ClassicalFPP.SectionFourCoefficientReflection
  - ClassicalFPP.SectionFourSineFamilyFormula
  - ClassicalFPP.SectionFourCoefficientFamily
  - ClassicalFPP.SectionFourTwoLineFamily
  declarations:
  - ClassicalFPP.SectionFour.originalContent_zeroFactor_lowest
  - ClassicalFPP.SectionFour.originalContentSelectedZero_factors_exist
  - ClassicalFPP.SectionFour.originalContentSelectedZero_prescribed_lowest
  - ClassicalFPP.SectionFour.originalContentSelectedZero_actual_principal_data
  - ClassicalFPP.SectionFour.original_proposition43_nonzero
  - ClassicalFPP.SectionFour.original_proposition43
  - ClassicalFPP.SectionFour.contentLeviProductLieJoin_sumComm
  - ClassicalFPP.SectionFour.zeroFactorProductLieEquiv_right
  - ClassicalFPP.SectionFour.zeroFirstProductAxes_zero
  - ClassicalFPP.SectionFour.zeroFirstProductAxes_zero_grading
  - ClassicalFPP.SectionFour.zeroFirstProductAxes_abs_disjoint
  - ClassicalFPP.SectionFour.zeroFactorCartanInclusion_square
  - ClassicalFPP.SectionFour.zeroFactorCartanRestriction_square
  - ClassicalFPP.SectionFour.originalPositiveCartanMap_mem_iff
  - ClassicalFPP.SectionFour.zeroFactorCartan_bracket
  - ClassicalFPP.SectionFour.zeroFactor_positive_iff
  - ClassicalFPP.SectionFour.zeroFactor_positive_inclusion
  - ClassicalFPP.SectionFour.zeroFactor_positive_projection
  - ClassicalFPP.SectionFour.positiveRoot_half_trace
  - ClassicalFPP.SectionFour.zeroFactor_rhoL
  - ClassicalFPP.SectionFour.zeroFactorFullParameter_coordinates
  - ClassicalFPP.SectionFour.zeroFactorFullParameter_rhoU
  - ClassicalFPP.SectionFour.zeroFactorFullParameter_add_rhoU
  - ClassicalFPP.SectionFour.positiveFactor_hasInfinitesimalCharacter
  - ClassicalFPP.SectionFour.originalContent_zeroFactor_hasInfinitesimalCharacter
  - ClassicalFPP.SectionFour.originalCompactType_highest_of_corestrict
  - ClassicalFPP.SectionFour.zeroGrade_inverse_highest_type
  - ClassicalFPP.SectionFour.originalZeroCompact_nativeTangent
  - ClassicalFPP.SectionFour.originalZeroCompact_highest_of_native
  - ClassicalFPP.SectionFour.originalZeroCompact_native_of_highest
  - ClassicalFPP.SectionFour.zeroGradeCompactType_occurs
  - ClassicalFPP.SectionFour.zeroGradeCompact_highest_of_native
  - ClassicalFPP.SectionFour.zeroGradeCompact_native_of_highest
  - ClassicalFPP.SectionFour.zeroContent_original_high_split_exponent
  - ClassicalFPP.SectionFour.thresholdContentValue_nonzero_iff
  - ClassicalFPP.SectionFour.thresholdContentValue_negative_iff
  - ClassicalFPP.SectionFour.thresholdContentValue_negative_of_nonzero
  - ClassicalFPP.SectionFour.originalContent_corresponding_real_absoluteSpectrum
  - ClassicalFPP.SectionFour.contentChain_signed_row_threshold_on_fibre
  - ClassicalFPP.SectionFour.contentChain_selected_common_character
  - ClassicalFPP.SectionFour.contentChain_selected_factor_threshold
  - ClassicalFPP.SectionFour.contentChain_nonzero_threshold_bounds
  - ClassicalFPP.SectionFour.threshold_proper_weaklyGood_realization_of_zero_low
  - ClassicalFPP.SectionFour.originalCompactProductTangentLift_first_matrix
  - ClassicalFPP.SectionFour.originalCompactProductTangentLift_first_diagonal
  - ClassicalFPP.SectionFour.originalCompactProductTangentLift_first_upper
  - ClassicalFPP.SectionFour.originalCompactProduct_first_highest
  - ClassicalFPP.SectionFour.originalContentCartan_ordered_product_highest
  - ClassicalFPP.SectionFour.originalCompactType_product_occurrence
  - ClassicalFPP.SectionFour.zeroContentProductComplexHopfEquiv_matrix
  - ClassicalFPP.SectionFour.originalContent_zeroFactor_prescribed_types
  - ClassicalFPP.SectionFour.originalCompactType_highest_of_matrix_equations
  - ClassicalFPP.SectionFour.zeroGradePair_inclusion
  - ClassicalFPP.SectionFour.zeroGradePair_adjoint
  - ClassicalFPP.SectionFour.zeroGradeModule_irreducible
  - ClassicalFPP.SectionFour.zeroGradeModule_harishChandra
  - ClassicalFPP.SectionFour.zeroGradeHCModule_irreducible
  - ClassicalFPP.SectionFour.zeroGradeHCModule_compactAction
  - ClassicalFPP.SectionFour.zeroGradeHCModule_lieAction
  - ClassicalFPP.SectionFour.gradingSign_sum_counts
  - ClassicalFPP.SectionFour.originalContent_zero_prescribed_coordinates
  - ClassicalFPP.SectionFour.contentChain_signed_row_threshold_bound
  - ClassicalFPP.SectionFour.contentTransformSelectedFactor_signed_ambient_spectrum_at
  - ClassicalFPP.SectionFour.contentStages_normalizedCoinduction_cartanCharacter
  - ClassicalFPP.SectionFour.contentStages_rightInduction_hasLeviInfinitesimalCharacter
  - ClassicalFPP.SectionFour.contentTransform_selected_relative_compatibility
  - ClassicalFPP.SectionFour.contentStagesDeterminantCartanShift_eq_relativeRho
  - ClassicalFPP.SectionFour.contentStagesNormalizedParameter_eq_relativeShift
  - ClassicalFPP.SectionFour.contentTransform_selected_character_stages
  - ClassicalFPP.SectionFour.contentTransform_selected_character_shift
  - ClassicalFPP.SectionFour.contentTransform_selected_character_common_ambient
  - ClassicalFPP.SectionFour.harishChandraOfCoordinateTransport_compactAction
  - ClassicalFPP.SectionFour.harishChandraOfCoordinateTransport_lieAction
  - ClassicalFPP.SectionFour.originalZeroLeviModule_harishChandra
  - ClassicalFPP.SectionFour.originalZeroLeviHCModule_irreducible
  - ClassicalFPP.SectionFour.contentLevel_zero_card_partition
  - ClassicalFPP.SectionFour.zeroContentFibreWeight_antitone
  - ClassicalFPP.SectionFour.zeroContentFibreWeight_site
  - ClassicalFPP.SectionFour.zeroContentFibreWeight_absoluteSites
  - ClassicalFPP.SectionFour.zero_content_site_lt_nonzero
  - ClassicalFPP.SectionFour.zeroContentFibreWeight_signedContent
  - ClassicalFPP.SectionFour.zeroContentFibreWeight_compactParameter
  - ClassicalFPP.SectionFour.zeroContentFibreWeight_positive_iff
  - ClassicalFPP.SectionFour.zeroContentFibreWeight_positive_sum_iff
  - ClassicalFPP.SectionFour.zeroContentFibreWeight_positive_order_iff
  - ClassicalFPP.SectionFour.zeroContentFibreWeight_signed_order_iff
  - ClassicalFPP.SectionFour.relativeFullCartanRho_apply
  - ClassicalFPP.SectionFour.relativeDeterminant_fullCartan
  - ClassicalFPP.SectionFour.contentStagesFullCartanSection_eq
  - ClassicalFPP.SectionFour.contentStagesFullCartanSection_apply
  - ClassicalFPP.SectionFour.contentStagesRadicalSplit_full_action
  - ClassicalFPP.SectionFour.contentStagesRelativeFullRho_apply
  - ClassicalFPP.SectionFour.contentStages_relativeFullRho
  - ClassicalFPP.SectionFour.contentStages_relativeDeterminant_fullCartan
  - ClassicalFPP.SectionFour.contentStagesFullCartanSection_compact
  - ClassicalFPP.SectionFour.contentStages_relativeCartanRho_eq_full
  - ClassicalFPP.SectionFour.contentStages_relativeCartanRho
  - ClassicalFPP.SectionFour.zeroSplitDiagonal_injective
  - ClassicalFPP.SectionFour.zeroSplitProjection_embedding
  - ClassicalFPP.SectionFour.zeroSplitProjection_surjective
  - ClassicalFPP.SectionFour.pairCharacterDifferentialScale_differential
  - ClassicalFPP.SectionFour.zeroSignAmbient_preservesBracket
  - ClassicalFPP.SectionFour.zeroSplitParabolic_preservesBracket
  - ClassicalFPP.SectionFour.zeroSplitProjection_atPoint
  - ClassicalFPP.SectionFour.zeroSplit_native_matrix
  - ClassicalFPP.SectionFour.zeroSplitCartanLift_projection
  - ClassicalFPP.SectionFour.zeroSplitCartanLift_conjugation
  - ClassicalFPP.SectionFour.zeroSplitCartanLift_real
  - ClassicalFPP.SectionFour.originalZero_exists_actual_principal_parameter
  - ClassicalFPP.SectionFour.originalZero_principal_high_coordinate
  - ClassicalFPP.SectionFour.matrix_lie_eq_zero_of_isDiag
  - ClassicalFPP.SectionFour.correspondingLeviDatum_mem_packet
  - ClassicalFPP.SectionFour.originalAdaptedGrading_rhoU_leviRoot_orthogonal
  - ClassicalFPP.SectionFour.contentTransform_isRelativeLambdaAParabolic
  - ClassicalFPP.SectionFour.contentTransform_selected_outer_relative_inducing
  - ClassicalFPP.SectionFour.globalLowestType_inducing_iso
  - ClassicalFPP.SectionFour.selectedFine_iso_relative_inducing
  - ClassicalFPP.SectionFour.centralProjectionOfRightIdeal_apply
  - ClassicalFPP.SectionFour.centralProjectionOfRightIdeal_congruence
  - ClassicalFPP.SectionFour.central_mem_levi_sup_positive_of_ordinary_rootSpaces
  - ClassicalFPP.SectionFour.nestedRelative_isCompl_parabolic_oppositeRadical
  - ClassicalFPP.SectionFour.nestedRelative_isCompl_radical_oppositeParabolic
  - ClassicalFPP.SectionFour.nestedRelative_ordinary_rootSpaces
  - ClassicalFPP.SectionFour.nestedRelative_root_eigenspace
  - ClassicalFPP.SectionFour.nestedRelative_zero_grade_le
  - ClassicalFPP.SectionFour.nestedRelative_positiveRootSubalgebra
  - ClassicalFPP.SectionFour.nestedRelative_center_mem_levi_sup_radical
  - ClassicalFPP.SectionFour.nestedRelativeLeviEquiv_inclusion
  - ClassicalFPP.SectionFour.nestedRelative_levi_le_parabolic
  - ClassicalFPP.SectionFour.nestedRelative_radical_le_parabolic
  - ClassicalFPP.SectionFour.nestedRelativeLeviProjection_levis
  - ClassicalFPP.SectionFour.nestedRelativeLeviProjection_radical
  - ClassicalFPP.SectionFour.nestedRelative_levi_normalizes_oppositeRadical
  - ClassicalFPP.SectionFour.nestedRelativeCentralProjectionInternal_coe
  - ClassicalFPP.SectionFour.nestedRelativeCentralProjectionInternal_congruence
  - ClassicalFPP.SectionFour.nestedRelativeCentralProjection_coe
  - ClassicalFPP.SectionFour.nestedRelativeCentralProjection_congruence
  - ClassicalFPP.SectionFour.nestedRelativeFineProjection_section
  - ClassicalFPP.SectionFour.nestedRelativeFineSection_inclusion
  - ClassicalFPP.SectionFour.nestedRelativeFineProjection_radical
  - ClassicalFPP.SectionFour.nestedRelative_envelopingCoinduced_hasInfinitesimalCharacter
  - ClassicalFPP.SectionFour.nestedRelativeCartanEquiv_square
  - ClassicalFPP.SectionFour.nestedRelative_positive_inclusion
  - ClassicalFPP.SectionFour.nestedRelative_radical_positive
  - ClassicalFPP.SectionFour.nestedRelativeCartanProjection_congruence
  - ClassicalFPP.SectionFour.nestedRelative_cartan_le_parabolic
  - ClassicalFPP.SectionFour.nestedRelative_lieCharacter_radical
  - ClassicalFPP.SectionFour.nestedRelative_lieCharacter_factors
  - ClassicalFPP.SectionFour.nestedRelative_characterTwist_inflation
  - ClassicalFPP.SectionFour.product_filtered_determinant_trace
  - ClassicalFPP.SectionFour.filtered_determinant_trace
  - ClassicalFPP.SectionFour.rational_sum_component_determinant_trace
  - ClassicalFPP.SectionFour.rational_sum_determinant_coefficient
  - ClassicalFPP.SectionFour.contentStagesRadicalSplit_apply
  - ClassicalFPP.SectionFour.contentStages_compact_tangent_parabolic
  - ClassicalFPP.SectionFour.contentStagesRadicalSplit_compact_action
  - ClassicalFPP.SectionFour.zeroSignCharacter_mul_self
  - ClassicalFPP.SectionFour.zeroSignCoordinate_groupLike
  - ClassicalFPP.SectionFour.zeroSignCoordinate_mul_self
  - ClassicalFPP.SectionFour.zeroSign_tangent_eq_zero
  - ClassicalFPP.SectionFour.zeroSignMatrix_symplectic
  - ClassicalFPP.SectionFour.zeroSignMatrix_orthogonal
  - ClassicalFPP.SectionFour.zeroSignMatrix_diagonal
  - ClassicalFPP.SectionFour.zeroSignMatrix_counit
  - ClassicalFPP.SectionFour.zeroSignMatrix_comul_matrix
  - ClassicalFPP.SectionFour.zeroSignRestrictionAlgHom_matrix
  - ClassicalFPP.SectionFour.zeroSignRestriction_counit
  - ClassicalFPP.SectionFour.zeroSignRestriction_comul
  - ClassicalFPP.SectionFour.groupAlgebraWeightComponent_coact
  - ClassicalFPP.SectionFour.groupAlgebra_exists_homogeneous
  - ClassicalFPP.SectionFour.zeroFineSignModule_fine
  - ClassicalFPP.SectionFour.zeroFineSignModule_exists
  - ClassicalFPP.SectionFour.zeroPrincipal_fine_occurs
  - ClassicalFPP.SectionFour.zeroSign_algebraicPointsSeparate
  - ClassicalFPP.SectionFour.zeroSplitParabolic_mem
  - ClassicalFPP.SectionFour.zeroSignPointDiagonal_square
  - ClassicalFPP.SectionFour.zeroSignAmbient_matrix_atPoint
  - ClassicalFPP.SectionFour.zeroSplitParabolic_sign_stable
  - ClassicalFPP.SectionFour.zeroSplitParabolicPair_inclusion
  - ClassicalFPP.SectionFour.zeroSplitParabolicPair_adjoint
  - ClassicalFPP.SectionFour.compactConstantLevelOriginalEquiv_restriction
  - ClassicalFPP.SectionFour.originalGradedLevi_zero_mem
  - ClassicalFPP.SectionFour.originalZeroLeviPair_inclusion
  - ClassicalFPP.SectionFour.originalZeroLeviPair_adjoint
  - ClassicalFPP.SectionFour.originalZeroLeviPair_inverse_inclusion
  - ClassicalFPP.SectionFour.originalZeroLeviPair_inverse_adjoint
  - ClassicalFPP.SectionFour.originalZeroLeviModule_irreducible
  - ClassicalFPP.SectionFour.zeroContentProductAxes_zero
  - ClassicalFPP.SectionFour.zeroContentProductAxes_nonzero
  - ClassicalFPP.SectionFour.zeroContentProductAxes_nonzero_mono
  - ClassicalFPP.SectionFour.zeroContentProductAxes_zero_grading
  - ClassicalFPP.SectionFour.zeroContentProductAxes_zero_mono
  - ClassicalFPP.SectionFour.zeroContentProductAxes_abs_disjoint
  - ClassicalFPP.SectionFour.finite_enveloping_comp_lieEquiv
  - ClassicalFPP.SectionFour.pairCoordinateTransport_harishChandra
  - ClassicalFPP.SectionFour.originalNativeCompact_weightNorm_split
  - ClassicalFPP.SectionFour.originalNativeCompact_weightNorm_factor_le
  - ClassicalFPP.SectionFour.loweredPair_antitone_of_strict
  - ClassicalFPP.SectionFour.rawParallelogram_plus_interior_impossible
  - ClassicalFPP.SectionFour.rawContentSelectedFactor_parallelogram_no_interior
  - ClassicalFPP.SectionFour.rawRectangle_interior_forces_unit_simple_site
  - ClassicalFPP.SectionFour.contentChain_no_interior_centres_of_small_content_exclusion
  - ClassicalFPP.SectionFour.contentChain_absolute_spectrum_bound
  - ClassicalFPP.SectionFour.originalGradedRadical_root_space
  - ClassicalFPP.SectionFour.contentTransform_root_positive_preimage
  - ClassicalFPP.SectionFour.originalGradedRadical_contentTransform_le
  - ClassicalFPP.SectionFour.originalGradedRadical_contentTransform_split
  - ClassicalFPP.SectionFour.originalGradedRadical_contentTransform_disjoint
  - ClassicalFPP.SectionFour.parabolicProjection_mem_compact
  - ClassicalFPP.SectionFour.parabolic_radical_levi_disjoint
  - ClassicalFPP.SectionFour.nested_compact_radical_split
  - ClassicalFPP.SectionFour.nested_compact_degree_add
  - ClassicalFPP.SectionFour.parabolic_compactLevi_inclusion_range
  - ClassicalFPP.SectionFour.NestedNormalizedParabolicData.relative_degree_eq_embedded
  - ClassicalFPP.SectionFour.NestedNormalizedParabolicData.degree_add
  - ClassicalFPP.SectionFour.unitaryBlock_center_mem_convex
  - ClassicalFPP.SectionFour.unitaryBlock_center_high
  - ClassicalFPP.SectionFour.unitaryBlock_center_abs_le
  - ClassicalFPP.SectionFour.rawRectangle_absoluteSite_repeated
  - ClassicalFPP.SectionFour.rawUnitContent_simple_site_parallelogram
  - ClassicalFPP.SectionFour.rectangle_positive_boundary_obstruction
  - ClassicalFPP.SectionFour.rectangle_negative_boundary_obstruction
  - ClassicalFPP.SectionFour.rawRectangle_safe_direction_or_unit_content
  - ClassicalFPP.SectionFour.unitaryWeight_directionalStrict_of_shift_dominant
  - ClassicalFPP.SectionFour.unitaryWeight_constant_directionalStrict_unique
  - ClassicalFPP.SectionFour.rawRectangle_safe_witness_direction_or_unit_content
  - ClassicalFPP.SectionFour.rawContentDatum_small_balanced_shape
  - ClassicalFPP.SectionFour.rawContentDatum_small_interior_shape
  - ClassicalFPP.SectionFour.raisedPair_antitone_of_strict
  - ClassicalFPP.SectionFour.ContentLevelUnitaryRealization.block_nonempty
  - ClassicalFPP.SectionFour.rawSmallContent_avoids_ambient_gap
  - ClassicalFPP.RightDerived.identityNatTrans_homology
  - ClassicalFPP.RightDerived.rightDerived_preserves_central_annihilator
  - ClassicalFPP.PairModule.envelopingCentral_fixed_compactRestriction
  - ClassicalFPP.PairModule.zuckermanFunctor_envelopingCentralMap
  - ClassicalFPP.PairModule.zuckermanDerived_hasInfinitesimalCharacter
  - ClassicalFPP.SectionFour.compactConstantLevelRestriction_bijective
  - ClassicalFPP.SectionFour.rationalTangentFixed_equiv
  - ClassicalFPP.SectionFour.rationalTangentFixed_product
  - ClassicalFPP.SectionFour.compactConstantLevel_rationalTangentFixed
  - ClassicalFPP.SectionFour.compactLevi_rationalTangentFixed
  - ClassicalFPP.SectionFour.compactLevi_envelopingCenter_fixed
  - ClassicalFPP.SectionFour.originalGradedLevi_preservesBracket
  - ClassicalFPP.SectionFour.originalGradedLevi_adjoint_differential
  - ClassicalFPP.SectionFour.originalGradedLevi_envelopingCenter_fixed
  - ClassicalFPP.SectionFour.contentStagesAmbient_inclusion
  - ClassicalFPP.SectionFour.contentStagesAmbient_adjoint
  - ClassicalFPP.SectionFour.contentStagesAmbient_preservesBracket
  - ClassicalFPP.SectionFour.contentTransform_root_zero
  - ClassicalFPP.SectionFour.originalGradedLevi_le_contentTransform
  - ClassicalFPP.SectionFour.contentStagesLeviProjection_section
  - ClassicalFPP.SectionFour.contentStagesLeviProjection_kernel
  - ClassicalFPP.SectionFour.contentStagesParabolicPair_inclusion
  - ClassicalFPP.SectionFour.contentStagesParabolicPair_adjoint
  - ClassicalFPP.SectionFour.contentStagesParabolicLieMap_rational
  - ClassicalFPP.SectionFour.contentStagesAmbient_adjoint_differential
  - ClassicalFPP.SectionFour.contentStagesParabolic_preservesBracket
  - ClassicalFPP.SectionFour.contentStagesParabolic_adjoint_differential
  - ClassicalFPP.SectionFour.contentStagesLeviProjection_inclusion
  - ClassicalFPP.SectionFour.contentStagesLeviProjection_rational
  - ClassicalFPP.SectionFour.contentStagesRelativeData_projection
  - ClassicalFPP.SectionFour.contentStagesRelativeData_radical_range
  - ClassicalFPP.SectionFour.contentStages_zuckermanDerived_hasInfinitesimalCharacter
  - ClassicalFPP.SectionFour.contentTransformNestedData_degree
  - ClassicalFPP.SectionFour.symplecticRadicalWeightCoefficient_zero
  - ClassicalFPP.SectionFour.symplecticFullRadicalCoefficient_zero
  - ClassicalFPP.SectionFour.originalAdaptedGrading_rhoU_zero_coordinate
  - ClassicalFPP.SectionFour.contentTransformTwistedWeight_zero_coordinate
  - ClassicalFPP.SectionFour.dualWeight_site
  - ClassicalFPP.SectionFour.dualWeight_absoluteSites
  - ClassicalFPP.SectionFour.dualWeight_signedContent
  - ClassicalFPP.SectionFour.splitSymplecticContent_add_above
  - ClassicalFPP.SectionFour.absoluteSites_centralWeight
  - ClassicalFPP.SectionFour.centralWeight_signedContent
  - ClassicalFPP.SectionFour.central_normal_pair_content
  - ClassicalFPP.SectionFour.central_normal_unmatched_content
  - ClassicalFPP.SectionFour.central_normal_signedContent
  - ClassicalFPP.SectionFour.central_weight_and_contents
  - ClassicalFPP.SectionFour.exteriorLineSign_eigencharacter
  - ClassicalFPP.SectionFour.unitary_plus_outer_rows_of_chain_margin
  - ClassicalFPP.SectionFour.unitary_minus_outer_rows_of_chain_margin
  - ClassicalFPP.SectionFour.unitary_translated_spectral_separation
  - ClassicalFPP.SectionFour.contentChain_signed_spectral_separation
  - ClassicalFPP.SectionFour.rawContentDatum_content
  - ClassicalFPP.SectionFour.rawContentDatum_length_eq_one
  - ClassicalFPP.SectionFour.rawContentDatum_balanced_of_interior
  - ClassicalFPP.SectionFour.splitSymplecticContent_neighbor_outer_le
  - ClassicalFPP.SectionFour.pairedContent_positive_step_negative_lowerStrict
  - ClassicalFPP.SectionFour.pairedContent_negative_step_positive_raiseStrict
  - ClassicalFPP.SectionFour.splitSymplecticContent_rectangle_next
  - ClassicalFPP.PairModule.IsCoinduced.stages
  - ClassicalFPP.SectionFour.compactLeviGenericFullMatrix_preserves_coarserForm
  - ClassicalFPP.SectionFour.compactLeviHopfIdeal_coarsening_le
  - ClassicalFPP.SectionFour.contentCompactStagesRestriction_surjective
  - ClassicalFPP.SectionFour.contentCompactStagesRestriction_comp
  - ClassicalFPP.SectionFour.contentCompactComplexStagesRestriction_comp
  - ClassicalFPP.SectionFour.contentCompactStages_tangent_comp
  - ClassicalFPP.BottomLayerInput.stagedDatum_iso_selected
  - ClassicalFPP.SectionFour.contentLevelIndex_head_strict
  - ClassicalFPP.SectionFour.contentLevelIndex_tail_strict
  - ClassicalFPP.SectionFour.unitarySingleton_balanced_rows
  - ClassicalFPP.SectionFour.rawParallelogram_plus_inward_rows
  - ClassicalFPP.SectionFour.rawParallelogram_minus_inward_rows
  - ClassicalFPP.SectionFour.contentTransformSelectedLevi_positive_no_outer_witness
  - ClassicalFPP.SectionFour.pairedContent_positive_step_lowerStrict
  - ClassicalFPP.SectionFour.pairedContent_negative_step_raiseStrict
  - ClassicalFPP.SectionFour.contentLevelBlock_exists_safe_lowered_row
  - ClassicalFPP.SectionFour.contentLevelBlock_top_strict_propagates
  - ClassicalFPP.SectionFour.contentLevelBlock_bottom_strict_propagates
  - ClassicalFPP.SectionFour.contentChain_no_reaching_of_prescribed_exterior
  - ClassicalFPP.SectionFour.contentChainUnitary_first_le_of_anchor
  - ClassicalFPP.SectionFour.contentChain_absolute_spectrum_bound_of_no_interior_centres
  - ClassicalFPP.SectionFour.contentLevelIndex_cover
  - ClassicalFPP.SectionFour.unitaryDatum_block_has_row
  - ClassicalFPP.SectionFour.contentChainUnitary_center_mem
  - ClassicalFPP.SectionFour.contentChainUnitary_center_cover
  - ClassicalFPP.SectionFour.contentChainUnitary_isFundamental
  - ClassicalFPP.SectionFour.interior_paired_exponent_gt_half
  - ClassicalFPP.SectionFour.small_interior_pair_negative_high
  - ClassicalFPP.SectionFour.selectedLevi_characterTwist_lowest_positive_scale
  - ClassicalFPP.SectionFour.contentTransform_twisted_lowest_positive_scale
  - ClassicalFPP.SectionFour.contentTransformSelectedLevi_product_tmul_mem
  - ClassicalFPP.SectionFour.contentTransformFactors_normalize_lowest_products
  - ClassicalFPP.SectionFour.contentTransformTwistedWeight_top_shifted_coordinate
  - ClassicalFPP.SectionFour.contentTransformTwistedWeight_bottom_shifted_coordinate
  - ClassicalFPP.SectionFour.contentTransformTwistedWeight_local_norm_eq
  - ClassicalFPP.SectionFour.contentTransformTwistedWeight_reversed_norm_eq
  - ClassicalFPP.SectionFour.contentTransformSelectedLevi_lowest_of_same_norm
  - ClassicalFPP.SectionFour.contentTransformSelectedLevi_twisted_lowest_has_ambient_lowest
  - ClassicalFPP.SectionFour.contentTransformSelectedLevi_reversed_lowest_of_occurrence
  - ClassicalFPP.SectionFour.contentTransformSelectedLevi_actual_reversed_base
  - ClassicalFPP.SectionFour.contentTransformReversedRow_sites_and_grading
  - ClassicalFPP.SectionFour.contentTransformReversedRow_level_signs
  - ClassicalFPP.SectionFour.contentTransform_lemma42_shifted_directional_transfer
  - ClassicalFPP.SectionFour.contentTransform_lemma42_permitted_reversal_transfer
  - ClassicalFPP.SectionFour.contentTransformFactor_signed_ambient_spectrum
  - ClassicalFPP.SectionFour.contentTransformSelectedFactor_signed_ambient_spectrum
  - ClassicalFPP.SectionFour.contentTransformSelectedFactor_absolute_spectral_gap
  - ClassicalFPP.SectionFour.contentTransformSelectedFactor_avoidsGap
  - ClassicalFPP.SectionFour.contentTransformUnitaryFactorForm_toForm
  - ClassicalFPP.SectionFour.contentTransformSelectedLevi_unitary_positive_normalization
  - ClassicalFPP.SectionFour.originalNativeFullWeightBasis_repr_compact
  - ClassicalFPP.SectionFour.coarseFullParameter_affine_coordinates
  - ClassicalFPP.SectionFour.coarseFullParameter_matrix_row
  - ClassicalFPP.SectionFour.coarseFactor_signed_ambient_spectrum
  - ClassicalFPP.SectionFour.coarseSelectedFactor_signed_ambient_spectrum
  - ClassicalFPP.SectionFour.unitary_translated_avoidsGap_of_absolute_spectrum
  - ClassicalFPP.SectionFour.unitary_spectrum_gap_of_signed_row
  - ClassicalFPP.SectionFour.coarseSelectedFactor_absolute_spectral_gap
  - ClassicalFPP.SectionFour.raisedPair_dominant_of_chain_entry
  - ClassicalFPP.SectionFour.loweredPair_dominant_of_chain_exit
  - ClassicalFPP.SectionFour.unitary_plus_outer_rows_of_chain_entry
  - ClassicalFPP.SectionFour.unitary_minus_outer_rows_of_chain_exit
  - ClassicalFPP.SectionFour.unitary_plus_outer_rows_of_content_chain
  - ClassicalFPP.SectionFour.unitary_minus_outer_rows_of_content_chain
  - ClassicalFPP.SectionFour.unitaryDatum_isFundamental_of_chain_fibre
  - ClassicalFPP.SectionFour.originalGradedCommonDeterminantCharacter_original
  - ClassicalFPP.SectionFour.originalGradedCommonDeterminantWeight_coordinates
  - ClassicalFPP.SectionFour.originalGradedCommonDeterminantWeight_eq_sign
  - ClassicalFPP.SectionFour.originalGradedCommonDeterminantWeight_form
  - ClassicalFPP.SectionFour.contentTransformParabolic_compact_positive
  - ClassicalFPP.SectionFour.contentTransformLevi_highestWeights_sign_eq
  - ClassicalFPP.SectionFour.contentTransformCommonTwist_cross
  - ClassicalFPP.SectionFour.contentTransformCommonTwist_highestWeight_iff
  - ClassicalFPP.SectionFour.contentTransformCommonTwist_lowest_iff
  - ClassicalFPP.SectionFour.contentTransform_noncompactShift
  - ClassicalFPP.SectionFour.contentTransform_noncompactShift_coordinates
  - ClassicalFPP.SectionFour.contentTransformDeterminantWeight_coordinates
  - ClassicalFPP.SectionFour.contentTransformTwistedWeight_coordinates
  - ClassicalFPP.SectionFour.contentTransformTwistedWeight_positive
  - ClassicalFPP.SectionFour.contentTransformTwistedWeight_negative
  - ClassicalFPP.SectionFour.contentTransformTwistedWeight_top_coordinate
  - ClassicalFPP.SectionFour.contentTransformTwistedWeight_bottom_coordinate
  - ClassicalFPP.SectionFour.contentTransformTwistedWeight_complement_coordinates
  - ClassicalFPP.SectionFour.contentTransformTwistedWeight_selected
  - ClassicalFPP.SectionFour.contentTransformCommonDeterminant_unitary
  - ClassicalFPP.SectionFour.contentTransformSelectedLevi_exists_twisted_form
  - ClassicalFPP.SectionFour.contentTransformSelectedLevi_factors_exist
  - ClassicalFPP.SectionFour.contentTransformSelectedLevi_prescribed_spectator
  - ClassicalFPP.SectionFour.contentTransformUnitaryProduct_highest
  - ClassicalFPP.SectionFour.contentTransformUnitaryProduct_directional_highest
  - ClassicalFPP.SectionFour.contentTransform_lemma42_compact_transfer
  - ClassicalFPP.SectionFour.contentTransformUnitary_directional_witness_types
  - ClassicalFPP.SectionFour.contentTransformUnitary_type_occurrence
  - ClassicalFPP.SectionFour.contentTransform_lemma42_directional_transfer
  - ClassicalFPP.SectionFour.compactRadicalCoefficient_at_level_above
  - ClassicalFPP.SectionFour.compactRadicalCoefficient_at_level_below
  - ClassicalFPP.SectionFour.contentLevel_radical_half_positive
  - ClassicalFPP.SectionFour.contentLevel_radical_half_negative
  - ClassicalFPP.SectionFour.contentTransformCartan_includeCompact_eq
  - ClassicalFPP.SectionFour.contentTransform_rhoU_level_coordinates
  - ClassicalFPP.SectionFour.contentTransformFullParameter_affine_coordinates
  - ClassicalFPP.SectionFour.contentTransformFullParameter_matrix_row
  - ClassicalFPP.SectionFour.contentLevelDelta_eq_offset
  - ClassicalFPP.SectionFour.splitSymplecticRawContent_succ_difference
  - ClassicalFPP.SectionFour.splitSymplecticRawContent_add_two_difference
  - ClassicalFPP.SectionFour.splitSymplecticContent_neighbor_inner_ge
  - ClassicalFPP.SectionFour.splitSymplecticContent_double_inner_ge
  - ClassicalFPP.SectionFour.splitSymplecticContent_neighbor_inner_pos
  - ClassicalFPP.SectionFour.splitSymplecticContent_double_inner_pos
  - ClassicalFPP.SectionFour.contentChainRank_monotone
  - ClassicalFPP.SectionFour.contentChainStep_monotone
  - ClassicalFPP.SectionFour.contentChainStep_odd
  - ClassicalFPP.SectionFour.contentChainStep_zero
  - ClassicalFPP.SectionFour.contentChainRank_eq_zero_of_nonpos
  - ClassicalFPP.SectionFour.contentChainStep_of_nonneg
  - ClassicalFPP.SectionFour.contentChainStep_pos_of_mem
  - ClassicalFPP.SectionFour.contentChainRank_eq_of_close
  - ClassicalFPP.SectionFour.contentChainStep_eq_of_close
  - ClassicalFPP.SectionFour.contentChainRank_lt_of_start
  - ClassicalFPP.SectionFour.contentChainStep_lt_of_gap
  - ClassicalFPP.SectionFour.contentChainStep_eq_of_between
  - ClassicalFPP.SectionFour.contentChainStep_fibre_gap
  - ClassicalFPP.SectionFour.contentChainGrading_monotone
  - ClassicalFPP.SectionFour.contentChainGrading_odd
  - ClassicalFPP.SectionFour.contentChainGrading_zero
  - ClassicalFPP.SectionFour.contentChainGrading_abs_pos
  - ClassicalFPP.SectionFour.contentChainGrading_ne_zero_iff
  - ClassicalFPP.SectionFour.contentChainGrading_pos_iff
  - ClassicalFPP.SectionFour.contentChainGrading_positive_boundary
  - ClassicalFPP.SectionFour.contentChainGrading_negative_boundary
  - ClassicalFPP.SectionFour.unitarySiteContent_complement
  - ClassicalFPP.SectionFour.contentLevel_exterior_card
  - ClassicalFPP.SectionFour.oddMonotone_abs
  - ClassicalFPP.SectionFour.lowerStrict_or_adjacent_equal
  - ClassicalFPP.SectionFour.raiseStrict_or_adjacent_equal
  - ClassicalFPP.SectionFour.site_excludes_adjacent_interval
  - ClassicalFPP.SectionFour.absoluteSites_count_ge_two
  - ClassicalFPP.SectionFour.positive_boundary_equal_sites
  - ClassicalFPP.SectionFour.negative_boundary_equal_sites
  - ClassicalFPP.SectionFour.pairedContent_strict_boundary
  - ClassicalFPP.SectionFour.raiseStrict_propagates_on_negative
  - ClassicalFPP.SectionFour.lowerStrict_propagates_on_positive
  - ClassicalFPP.SectionFour.coarseBlock_exists_safe_lowered_row
  - ClassicalFPP.SectionFour.contentChainTransform_zero_iff
  - ClassicalFPP.SectionFour.contentChainTransform_ne_zero
  - ClassicalFPP.SectionFour.matrixShifted_parameter_permutation
  - ClassicalFPP.SectionFour.originalAdaptedNativeFactor_selected_parameter_permutation
  - ClassicalFPP.SectionFour.originalAdaptedNativeFactor_selected_block_spectrum
  - ClassicalFPP.SectionFour.contentLevel_unitarySiteContent
  - ClassicalFPP.SectionFour.contentLevel_top_unitarySiteContent
  - ClassicalFPP.SectionFour.contentLevel_bottom_unitarySiteContent
  - ClassicalFPP.SectionFour.contentLevelBlockContent_top_eq
  - ClassicalFPP.SectionFour.contentLevelBlockContent_bottom_eq
  - ClassicalFPP.SectionFour.coarseBlock_top_strict_propagates
  - ClassicalFPP.SectionFour.coarseBlock_bottom_strict_propagates
  - ClassicalFPP.SectionFour.coarse_no_reaching_of_prescribed_exterior
  - ClassicalFPP.SectionFour.unitary_translated_spectrum_bound_of_no_reaches
  - ClassicalFPP.SectionFour.unitary_translated_zero_chain_centres_le
  - ClassicalFPP.SectionFour.originalGradingSignCentral_fixed_all
  - ClassicalFPP.SectionFour.contentLocal_weight_antitone_on_levels
  - ClassicalFPP.SectionFour.pairCharacterTwist_hasLeviInfinitesimalCharacter
  - ClassicalFPP.SectionFour.pairCharacterCartanShift_compact
  - ClassicalFPP.SectionFour.contentTransform_selected_real_absoluteSpectrum
  - ClassicalFPP.SectionFour.contentTransform_selected_gap
  - ClassicalFPP.SectionFour.coarseSelectedLevi_positive_no_outer_witness
  - ClassicalFPP.SectionFour.thresholdContentValue_monotone
  - ClassicalFPP.SectionFour.thresholdContentValue_odd
  - ClassicalFPP.SectionFour.thresholdContentValue_zero
  - ClassicalFPP.SectionFour.signedRealDiagonal_comp_odd
  - ClassicalFPP.SectionFour.contentTransform_root_nonnegative
  - ClassicalFPP.SectionFour.originalContentTransform_adapted
  - ClassicalFPP.SectionFour.originalGradedParabolic_le_contentTransform
  - ClassicalFPP.SectionFour.contentTransformBottomCartan_isLambdaA
  - ClassicalFPP.SectionFour.contentTransformBottomCartan_contains
  - ClassicalFPP.SectionFour.signedSymplecticWeightBasis_apply
  - ClassicalFPP.SectionFour.signedCoordinateVector_signedWeightBasis
  - ClassicalFPP.SectionFour.symplecticCoordinateRoots_signedWeightBasis
  - ClassicalFPP.SectionFour.symplecticCoordinateRoot_isClassical
  - ClassicalFPP.SectionFour.contentTransformWeightBasis_eval
  - ClassicalFPP.SectionFour.contentTransformSegmentCoordinates_repr
  - ClassicalFPP.SectionFour.thresholdContentValue_values
  - ClassicalFPP.SectionFour.thresholdContentGrading_ne_zero
  - ClassicalFPP.SectionFour.thresholdContentSegment_nonempty
  - ClassicalFPP.SectionFour.contentLocalOriginalPositiveVector_signed_injective
  - ClassicalFPP.SectionFour.coarseContentLocalPositiveVector_sign
  - ClassicalFPP.SectionFour.contentLocalNativeOrderedFactorCartan_square
  - ClassicalFPP.SectionFour.contentLocalNativeOrderedFactorCartan_positiveElement
  - ClassicalFPP.SectionFour.coarseContentFactorGrading_ne_zero
  - ClassicalFPP.SectionFour.coarseContentFactorGrading_adapted
  - ClassicalFPP.SectionFour.wholeMatrix_rhoL
  - ClassicalFPP.SectionFour.wholeMatrixLeviProjection_congruence
  - ClassicalFPP.SectionFour.wholeMatrix_cartanEvaluation
  - ClassicalFPP.SectionFour.wholeMatrix_hasInfinitesimalCharacter
  - ClassicalFPP.SectionFour.wholeMatrix_derivedCharacter_and_center
  - ClassicalFPP.SectionFour.wholeMatrix_parameter_permutation
  - ClassicalFPP.SectionFour.matrix_hasInfinitesimalCharacter_reindex
  - ClassicalFPP.SectionFour.originalNativeOrdered_hasInfinitesimalCharacter_parameter
  - ClassicalFPP.SectionFour.originalNativeOrdered_selected_parameter
  - ClassicalFPP.SectionFour.coarseContentFactor_ordered_lower_positive
  - ClassicalFPP.SectionFour.coarseContentFactor_ordered_positive_lower
  - ClassicalFPP.SectionFour.coarseContentFactor_matrix_derivedCharacter_and_center
  - ClassicalFPP.SectionFour.coarseContentFactor_matrix_parameter_permutation
  - ClassicalFPP.SectionFour.originalFactor_selected_parameter_permutation
  - ClassicalFPP.SectionFour.originalNativePositiveLieEquiv_inclusion
  - ClassicalFPP.SectionFour.originalNativePositiveLieEquiv_adjoint
  - ClassicalFPP.SectionFour.signedSymplecticSignMatrix_compactFactorSigns
  - ClassicalFPP.SectionFour.originalNativePositiveLieEquiv_conjugation
  - ClassicalFPP.SectionFour.originalCompactLeviPointUnit_conjugation
  - ClassicalFPP.SectionFour.originalNativeUnitaryCompactCoordinates_conjugation
  - ClassicalFPP.SectionFour.originalGradingNativeUnitaryMatrixCoordinates_lie
  - ClassicalFPP.SectionFour.originalGradingNativeUnitaryMatrixCoordinates_compact
  - ClassicalFPP.SectionFour.contentLocalNativeUnitaryMatrixCoordinates_lie
  - ClassicalFPP.SectionFour.contentLocalNativeUnitaryMatrixCoordinates_compact
  - ClassicalFPP.SectionFour.originalNativeFactor_selected_parameter_permutation
  - ClassicalFPP.SectionFour.unitaryMatrixInfinitesimalCharacter_pairIso
  - ClassicalFPP.SectionFour.unitaryMatrixRealizesBlockData_actualModule
  - ClassicalFPP.SectionFour.originalNativeFactor_selected_block_spectrum
  - ClassicalFPP.SectionFour.originalRegularGrading_sign_adapted
  - ClassicalFPP.SectionFour.multiset_map_univ_sum
  - ClassicalFPP.SectionFour.unitarySiteContent_earlier_complement
  - ClassicalFPP.SectionFour.splitSymplecticContent_eq_max_unitarySiteContent
  - ClassicalFPP.SectionFour.coarseContent_unitarySiteContent
  - ClassicalFPP.SectionFour.coarseContent_top_unitarySiteContent
  - ClassicalFPP.SectionFour.coarseContent_bottom_unitarySiteContent
  - ClassicalFPP.SectionFour.unitaryFiberCardSum
  - ClassicalFPP.SectionFour.unitaryAntitoneFiberPosition
  - ClassicalFPP.SectionFour.unitaryBlockRowPartition
  - ClassicalFPP.SectionFour.unitaryBlockSites_card
  - ClassicalFPP.SectionFour.unitaryBlockSites_bounds
  - ClassicalFPP.SectionFour.unitaryDatum_top_progression
  - ClassicalFPP.SectionFour.unitaryDatum_bottom_progression
  - ClassicalFPP.SectionFour.unitaryDatum_shiftedSites_blocks
  - ClassicalFPP.SectionFour.unitaryDatum_totalSize
  - ClassicalFPP.SectionFour.unitaryDatum_rhoRadical_lowerSize
  - ClassicalFPP.SectionFour.unitaryDatumLowerSize_step
  - ClassicalFPP.SectionFour.unitaryDatum_blockSites_strict_order
  - ClassicalFPP.SectionFour.unitaryDatum_topSite_mem_block
  - ClassicalFPP.SectionFour.unitaryDatum_bottomSite_mem_block
  - ClassicalFPP.SectionFour.unitaryBlockSites_siteContent
  - ClassicalFPP.SectionFour.unitarySiteContent_ordered_sum
  - ClassicalFPP.SectionFour.unitaryDatum_siteContent_block
  - ClassicalFPP.SectionFour.unitaryDatum_topSite_content
  - ClassicalFPP.SectionFour.unitaryDatum_bottomSite_content
  - ClassicalFPP.SectionFour.originalNativeOrderedCartanSection_coordinates
  - ClassicalFPP.SectionFour.originalNativeOrdered_parameter_row_coordinates
  - ClassicalFPP.SectionFour.symplecticCoordinateSquares_reflection
  - ClassicalFPP.SectionFour.symplecticCoordinateSquares_weyl
  - ClassicalFPP.SectionFour.coordinateSquares_real_and_absolute
  - ClassicalFPP.SectionFour.originalNative_centralCharacter_coordinateSquares
  - ClassicalFPP.SectionFour.originalNative_centralCharacter_real_absoluteSpectrum
  - ClassicalFPP.SectionFour.contentTransform_parameter_row_segment_coordinates
  - ClassicalFPP.SectionFour.unitary_no_plus_witness_of_content_margin
  - ClassicalFPP.SectionFour.unitary_no_minus_witness_of_content_margin
  - ClassicalFPP.SectionFour.coarseBlockContent_top_eq
  - ClassicalFPP.SectionFour.coarseBlockContent_bottom_eq
  - ClassicalFPP.SectionFour.compactParameter_iff_signedContent
  - ClassicalFPP.SectionFour.existsUnique_compactParameter
  - ClassicalFPP.SectionFour.adjacent_content_bound
  - ClassicalFPP.SectionFour.junction_nonzero_contents_gap
  - ClassicalFPP.SectionFour.horizontalTwoStrip_of_two_increases
  - ClassicalFPP.SectionFour.central_normal_form_of_contents
  - ClassicalFPP.SectionFour.upper_exterior_weight_bound
  - ClassicalFPP.SectionFour.lower_exterior_weight_bound
  - ClassicalFPP.SectionFour.moving_trivial_line_bounds
  - ClassicalFPP.SectionFour.moving_line_sum_gt_one
  - ClassicalFPP.SectionFour.transition_scalar_regular_ne_zero
  - ClassicalFPP.SectionFour.trivial_line_detection_coefficient_ne_zero
  - ClassicalFPP.SectionFour.exists_detected_summand
  - ClassicalFPP.SectionFour.RealPlane.tensorCasimir_activeEvaluation
  - ClassicalFPP.SectionFour.RealPlane.transition_constant_of_tensorCasimir
  - ClassicalFPP.SectionFour.symplectic_segment_long_root
  - ClassicalFPP.SectionFour.symplectic_segment_positive_eigenspace_nonzero
  - ClassicalFPP.SectionFour.zero_exponent_high_of_no_proper_weaklyGood_realization
  - ClassicalFPP.SectionFour.exteriorLineSign_basis
  - ClassicalFPP.SectionFour.lineSignCharacter_distinct
  - ClassicalFPP.SectionFour.exteriorLineCharacterSpace_eq_span
  - ClassicalFPP.SectionFour.exteriorLineCharacterSpace_finrank
  - ClassicalFPP.SectionFour.exteriorPieriOperator_natural
  - ClassicalFPP.SectionFour.signPieriOperator_moving_value_ne_zero
  - ClassicalFPP.SectionFour.rankOne_integral_determines_weight
  - ClassicalFPP.SectionFour.even_low_degree_rankOne_integral_injective
  - ClassicalFPP.SectionFour.odd_low_degree_rankOne_integral_injective
  - ClassicalFPP.SectionFour.bounded_degree_two_fourier_moment_ne_zero
  - ClassicalFPP.SectionFour.signExteriorCompact_rotation_eigenbasis
  - ClassicalFPP.SectionFour.signExteriorCompact_rankOne_integral_injective
  - ClassicalFPP.SectionFour.rankOne_integral_precomp
  - ClassicalFPP.SectionFour.rankOne_integral_injective_of_quotient
  - ClassicalFPP.SectionFour.periodic_level_two_rankOne_integral_injective
  - ClassicalFPP.SectionFour.rankOne_integral_fixes_minimal_weights
  - ClassicalFPP.SectionFour.exists_signCompact_normalized_integral
  - ClassicalFPP.SectionFour.signCompactIntegral_coefficient_identity
  - ClassicalFPP.SectionFour.signCompactIntegral_multiplicity_injective
  - ClassicalFPP.SectionFour.exists_signCompact_integral_with_injective_multiplicities
  - ClassicalFPP.SectionFour.signCoordinate_half_turn_mem
  - ClassicalFPP.SectionFour.signCoordinate_signed_conjugation
  - ClassicalFPP.SectionFour.exists_signCoordinate_operator_injective_on_exterior_multiplicities
  - ClassicalFPP.SectionFour.exists_signPrincipal_normalized_compact_integral
  - ClassicalFPP.SectionFour.exists_signPrincipal_normalized_Lie_integral
  - ClassicalFPP.SectionFour.exists_twoLineBorelCoordinates
  - ClassicalFPP.SectionFour.twoLineBorel_tangent_decomposition
  - ClassicalFPP.SectionFour.twoLineBorel_log_differentials
  - ClassicalFPP.SectionFour.twoLineCentralTangent_adjoint_fixed
  - ClassicalFPP.SectionFour.twoLine_log_trivial_on_compact_intersection
  - ClassicalFPP.SectionFour.exists_twoLine_normalized_Lie_integral
  - ClassicalFPP.SectionFour.twoLinePrincipalIntegral_multiplicity_injective
  - ClassicalFPP.SectionFour.exists_twoLine_normalized_intertwiner_injective
  - ClassicalFPP.SectionFour.coefficientReflection_involutive
  - ClassicalFPP.SectionFour.evenCompactIntegral_scaled_formula
  - ClassicalFPP.SectionFour.oddCompactIntegral_formula
  - ClassicalFPP.SectionFour.evenCoefficientFamily_isNormalized
  - ClassicalFPP.SectionFour.oddCoefficientFamily_isNormalized
  - ClassicalFPP.SectionFour.evenCoefficientFamily_analytic
  - ClassicalFPP.SectionFour.evenCoefficientFamily_inverse_apply
  - ClassicalFPP.SectionFour.normalizedCoefficientFamily_ordinary_eq
  - ClassicalFPP.SectionFour.twoLineQuarter_normalizes_intersection
  - ClassicalFPP.SectionFour.twoLine_even_normalized_family
  - ClassicalFPP.SectionFour.twoLine_odd_normalized_family
  - ClassicalFPP.SectionFour.twoLine_even_regular_and_bijective
  - ClassicalFPP.SectionFour.twoLine_odd_regular_and_bijective
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  verdict: Lemma 4.1 and the stated compact-weight and numerical assertions are proved. The representation-theoretic conclusions of the other numbered results are not asserted here.
---

# Signed contents and central compact weights

For a dominant integral $U(n)$-weight $\mu$, use indices $0\leq i<n$ and put
$$
y_i=\mu_i+n-1-2i.
$$
Let $M$ be the multiset of $|y_i|$, let $N_<(B)$ count its elements less than $B$ with multiplicity, and let $t(B)=\operatorname{mult}_M(B)-1$ for $B\in M$. Define
$$
g(B)=\max\left(0,B-1-N_<(B)-\frac{t(B)}2\right),
\qquad c_i=\operatorname{sgn}(y_i)g(|y_i|).
$$

**Lemma.** (Lemma 4.1.) Order the absolute sites by a permutation $e$, subtract $(n,n-1,\ldots,1)$, and project orthogonally onto the closed chamber $p_0\geq\cdots\geq p_{n-1}\geq0$. Restoring the original signs and positions gives the unique parameter $(c_i)_i$ defined above. This assertion includes repeated sites, zero sites, and the empty weight.

**Proof.** Dominance gives spacing at least two in each signed row of sites. Among three sites in decreasing absolute order, two belong to the same row. Thus $b_i-b_{i+2}\geq2$, and the only inversions of $a_i=b_i-n+i$ are disjoint equal-site pairs. Average each such pair and replace negative entries by zero, obtaining $p$. The pair corrections and the truncation give
$$
\sum_i(a_i-p_i)(x_i-p_i)\leq0
$$
for every $x$ in the closed chamber. Expanding the squared distances gives
$$
\sum_i(p_i-a_i)^2+\sum_i(x_i-p_i)^2\leq\sum_i(x_i-a_i)^2.
$$
Consequently $p$ is the unique minimizer. Counting the smaller sites and the other entry of a tied pair gives $p_i=g(b_i)$. Restoring signs gives the asserted formula. $\square$

**Proposition.** The signed contents are antitone and satisfy
$$
c_i-c_{i+1}\leq\mu_i-\mu_{i+1}+1.
$$
If $c_i>0>c_{i+1}$, then $\mu_i-\mu_{i+1}\geq2$. Increasing two distinct entries of a dominant weight gives a horizontal strip of two boxes whenever the resulting weight is dominant and the original upper changed entry is strictly larger than the lower changed entry.

Put $P=\#\{i:c_i>1/2\}$, $Q=\#\{i:c_i<-1/2\}$, $n_0=n-P-Q$, and $\kappa_0=P-Q$. The weight
$$
\mu^0_i=\mu_{P+i}-\kappa_0\qquad(0\leq i<n_0)
$$
has all entries in $\{-1,0,1\}$. Up to duality, there exist $s,j,b\geq0$ such that
$$
n_0=2s+j+b,\qquad \mu^0=(1^{s+j},0^b,(-1)^s).
$$
At the exterior boundaries,
$$
\mu_{P-1}\geq\kappa_0+1\quad(P>0),
\qquad \mu_{n-Q}\leq\kappa_0-1\quad(Q>0).
$$

**Proof.** The projected absolute contents are antitone in the decreasing absolute sites, so restoring signs preserves dominance. In a single signed row, counting the smaller sites gives a content difference at most the site difference minus one. Across the junction, the sum of the absolute contents is at most the sum of the absolute sites minus one. These are the asserted adjacent inequalities. If the compact difference at the junction is zero, both contents vanish; if the compact difference is one, at least one content vanishes. This proves the assertion about two nonzero contents. The horizontal-strip assertion follows from the interlacing inequalities for the two increased entries.

The two strict exterior content sets are an initial and a final interval. Monotonicity in the absolute sites implies that every central absolute site is strictly smaller than every exterior absolute site. Write $L$ for the number of smaller central sites and $r\geq1$ for the multiplicity of a given central site $B$. Then
$$
B-1-L-\frac{r-1}{2}\leq\frac12,\qquad L+r\leq n_0.
$$
Since $B$ is integral, these inequalities imply $B\leq n_0$. Applying this bound to the first and last shifted central entries proves $-1\leq\mu^0_i\leq1$. Dominance gives three constant intervals. Duality permits the number of positive entries to be at least the number of negative entries, giving the stated values of $s,j,b$.

If the upper exterior inequality failed, its positive site would be at most $n_0+1$. All central sites would be smaller, forcing its content to vanish, contrary to its membership in the positive exterior set. The lower exterior inequality follows by the same argument with negative sites. $\square$

**Lemma.** If $0\leq\ell$, $\ell+1<h\leq x$, $v\geq0$, and
$$
m\leq\ell,\qquad |t|+\frac{k-1}{2}\leq\ell,\qquad |y|\leq\ell,
$$
then
$$
x+v>m+1,\qquad x+v\pm t>\frac{k+1}{2},\qquad x+v\pm y>1.
$$
The sum of two moving exponents exceeds one. Above a nonnegative constant $\kappa$, the scalar $(u-\kappa)/(u+\kappa)$ is analytic and nonzero. Opposite parity of $\xi$ and $A$ implies $2c(\xi-A)z\neq0$ whenever $c,z\in\mathbb C$ are nonzero.

**Proof.** The estimate $x+v>\ell+1$ gives the end bound. Subtracting $|t|$ and $|y|$, respectively, gives the plane and fixed-line bounds. Two moving exponents are each greater than one, so their sum exceeds one. If $u>\kappa\geq0$, both $u-\kappa$ and $u+\kappa$ are positive; the rational function therefore has neither a zero nor a pole at $u$. Finally, opposite parity implies $\xi\neq A$, and the product of the four nonzero factors $2,c,\xi-A,z$ is nonzero. $\square$

Let $M=\operatorname{Mat}_{3\times3}(\mathbb C)$, with coordinate indices $0,1,2$, and put $L_{ab}=E_{ab}-E_{ba}$. For complex vector spaces $W,E$, a linear map $\sigma:M\to\operatorname{End}_{\mathbb C}(W)$ and $\phi:W\to E$, define
$$
\Omega_o=\sum_{0\leq a<b\leq2}\operatorname{ad}(L_{ab})\otimes\sigma(L_{ab}),
\qquad \Phi_0(Y\otimes w)=Y_{22}\phi(w),
\qquad W_Y=-Y_{02}L_{02}-Y_{12}L_{12}.
$$

**Lemma.** For every symmetric $Y\in M$ and $w\in W$,
$$
\Phi_0\Omega_o(Y\otimes w)=2\phi\bigl(\sigma(W_Y)w\bigr).
$$
For every complex vector space $T$, linear map $j:T\to M\otimes W$, and $k,u\in\mathbb C$ such that $\Omega_o j=(2-k)j$,
$$
\left(\left(u+\frac32\right)\Phi_0-\frac12\Phi_0\Omega_o\right)j
=\left(u+\frac{k+1}{2}\right)\Phi_0j.
$$

**Proof.** The active diagonal entries of $[L_{01},Y]$, $[L_{02},Y]$ and $[L_{12},Y]$ are, respectively, $0,-2Y_{02},-2Y_{12}$. Linearity of $\sigma$ and $\phi$ proves the first identity. Substituting $\Omega_o j=(2-k)j$ into the second identity reduces the assertion to $3/2-(2-k)/2=(k+1)/2$. $\square$

**Proposition.** Let $S$ be a nonempty set of symplectic coordinate indices, and set
$$
H_S=\operatorname{diag}(a,-a),\qquad a_{ii}=\mathbf 1_S(i).
$$
For every $i\in S$, the nonzero upper-block root vector $X_i=q_+(2E_{ii})$ satisfies $[H_S,X_i]=2X_i$. Thus the positive adjoint eigenspace is nonzero even when $S$ contains every coordinate.

**Proof.** The weight formula for $q_+(E_{ij}+E_{ji})$ is $a_{ii}+a_{jj}$. Taking $j=i$ gives the asserted eigenvalue. The entry $2$ is nonzero over $\mathbb C$. $\square$

**Proposition.** Suppose that $X$ has no proper weakly good-range cohomological realization. Fix an actual proper $\theta$-stable parabolic and an irreducible Harish--Chandra module $Z$ on its Levi such that $X$ is a selected subquotient of its normalized middle-degree induction. Assume the good-range irreducibility theorem for that induction. Suppose that standard classical root coordinates identify the parabolic grading with the characteristic function of a nonempty unitary segment $S$. Write $\lambda_i$ for the real coordinates of the shifted parameter. Let $0<h$ and $\ell<h$, and assume that $\lambda_i\geq h$ for $i\in S$. Let $(x_z)_{z\in Z_0}$ be the zero-block exponents, with $x_z\leq\ell$ or $x_z\geq h$ for every $z$. If every residual coordinate satisfies
$$
|\lambda_j|\leq\ell\quad\text{or}\quad |\lambda_j|=x_z\text{ for some }z\in Z_0,
$$
then $x_z\geq h$ for some $z\in Z_0$.

**Proof.** Otherwise every zero-block exponent is at most $\ell$, and hence every residual coordinate has absolute value at most $\ell$. The separated good-range inequalities apply to the specified parabolic and the actual selected datum. Good-range irreducibility identifies $X$ with the full nonzero middle-degree induction. This gives a proper weakly good-range realization, contrary to the hypothesis. $\square$

**Definition.** For a finite ordered coordinate set $I$, let $D_I=\{\pm1\}^I$, acting diagonally on $\mathbb C^I$. For $S\subseteq I$, define $\chi_S(\varepsilon)=\prod_{i\in S}\varepsilon_i$. If $|S|=j$, write $e_S$ for the corresponding ordered exterior basis vector in $\bigwedge^j\mathbb C^I$.

**Proposition.** The induced action on the actual exterior power satisfies
$$
\varepsilon e_S=\chi_S(\varepsilon)e_S.
$$
The characters $\chi_S$ are distinct, and their simultaneous character spaces are precisely the one-dimensional lines $\mathbb C e_S$.

**Proof.** Exterior multiplication gives the product of the diagonal entries indexed by $S$. If $S\ne T$, change the sign of a coordinate in their symmetric difference; the two character values are then distinct. Expand a simultaneous eigenvector in the exterior basis. Applying that sign change shows that every coefficient outside the prescribed subset is zero. Conversely, the displayed formula shows that every multiple of $e_S$ belongs to its character space. $\square$

**Definition.** Let $V$ be a complex vector space and let $A=\bigwedge V$ be its exterior algebra. For $u,v\in A$, define the linear map $L_{u,v}:A\otimes A\to A\otimes A$ by
$$
L_{u,v}(\alpha\otimes\beta)
=(u\wedge\alpha)\otimes(v\wedge\beta)
 +(v\wedge\alpha)\otimes(u\wedge\beta).
$$

**Proposition.** For every complex linear map $f:V\to W$, its induced exterior-algebra map $\bigwedge f$ satisfies
$$
((\bigwedge f)\otimes(\bigwedge f))L_{u,v}
=L_{(\bigwedge f)u,(\bigwedge f)v}((\bigwedge f)\otimes(\bigwedge f)).
$$
For an ordered basis $(e_i)$ of $V$ and finite subsets $S,T,E$ of its index set, if $E$ contains an index outside $S\cup T$, then
$$
\sum_{i\in E}L_{e_i,e_i}(e_S\otimes e_T)
=2\sum_{i\in E}(e_i\wedge e_S)\otimes(e_i\wedge e_T)\ne0.
$$

**Proof.** An exterior-algebra homomorphism preserves multiplication. Apply this identity to both factors of a pure tensor; pure tensors span the tensor product. For the last assertion, terms with $i\in S\cup T$ vanish. The remaining terms are nonzero scalar multiples of distinct exterior tensor basis vectors indexed by $(S\cup\{i\},T\cup\{i\})$. At least one such index occurs, so the sum is nonzero. $\square$

The discrete-series correspondence used in Lemma 4.4 is an additional representation-theoretic input. [Salamanca-Riba and Vogan, Proposition 4.2 and Theorem 4.3](https://emis.de/ft/50746#page=23) identify the fine-character correspondence with discrete-series parameters and its compatibility with ordinary parabolic induction. The complete specialization to the prescribed central representation, its $D_2$ planes and its sign lines is now proved by `ClassicalFPP.SectionFour.original_lemma44`, under the existing Theorem 2.3 interface and the authorized reusable classification hypotheses; see [the complete statement](../../lemma44-statement.md).

**Scope.** Lemma 4.6 is proved in the separate [plateau normal form](section_four_plateau.md). The complete representation-theoretic statements of Lemmas 4.2 and 4.7–4.9, Propositions 4.3, 4.5 and 4.10, and the split symplectic conclusion remain open. In particular, the compact normal form does not identify an irreducible inducing representation; the verified exterior map and its nonzero value do not establish survival in the selected quotient; and the scalar inequalities do not identify every local constituent or its normalized intertwining action. The [real-plane component](section_four_plane.md) constructs the irreducible highest-weight component from a nonzero inducing-fibre evaluation, proves its weight multiplicities and Casimir scalar, and establishes the explicit parabolic normalization. Under the explicit generation and Cartan hypotheses, the derived plane contribution vanishes and both inducing coefficients are computed. Full group-intertwiner multiplicity one follows from the stated orbit-differential and reflection identities; integration from the actual differentiated action and the resulting transition on induced sections are also proved. Identification of these hypotheses with the original compact-group realization and normalized operator remains open.

**Definition.** Let $K$ be a group, let $r:\mathbb R\to K$, and let $\mu$ and $\mu_0$ be complex representations on a finite-dimensional space $V$ and a complete normed space $W$, respectively. Suppose that $t\mapsto\mu(r(t))$ is continuous. For $s>0$ and $a\in\mathbb R$, set
$$
M_s(a)=\int_0^\pi(\sin t)^{s-1}e^{iat}\,dt,
\qquad C_s(a)=e^{-ia\pi/2}M_s(a).
$$
When $C_s(\kappa)\ne0$, define the normalized compact integral of a complex linear map $\phi:V\to W$ by
$$
(T_{s,\kappa}\phi)(v)
=C_s(\kappa)^{-1}\mu_0(r(-\pi/2))
 \int_0^\pi(\sin t)^{s-1}\phi(\mu(r(t))v)\,dt.
$$
The integrals are Bochner integrals. Continuity of the finite-dimensional orbit and integrability of $(\sin t)^{s-1}$ for $s>0$ ensure their existence; each integral lies in the finite-dimensional image $\phi(V)$.

**Proposition.** Suppose that $V$ has a basis $(v_\alpha)_\alpha$ and integers $m_\alpha$ such that
$$
\mu(r(t))v_\alpha=e^{im_\alpha t}v_\alpha
\qquad(t\in\mathbb R).
$$
If $C_s(\kappa)\ne0$ and $M_s(m_\alpha)\ne0$ for every $\alpha$, then $\phi\mapsto T_{s,\kappa}\phi$ is injective. In particular, injectivity holds for $\kappa=0$ on weights $0,\pm2$ when $s>1$, and for $\kappa=1$ on weights $\pm1$ when $s>0$.

**Proof.** For each basis vector, linearity gives
$$
(T_{s,\kappa}\phi)(v_\alpha)
=C_s(\kappa)^{-1}M_s(m_\alpha)
 \mu_0(r(-\pi/2))\phi(v_\alpha).
$$
The scalar is nonzero, and the action of the group element $r(-\pi/2)$ is invertible. Thus the integral determines $\phi(v_\alpha)$ for every $\alpha$. For the stated weights, the Fourier-moment identities give
$$
M_s(\pm2)=\frac{1-s}{1+s}M_s(0),
\qquad M_s(-1)=-M_s(1),
$$
where $M_s(0)\ne0$ and $M_s(1)\ne0$ for $s>0$. The specified parameter inequalities ensure nonvanishing. $\square$

**Proposition.** Let $n\ge2$, let $j,k\ge0$, and let
$$
E_{j,k}=\bigwedge^j\mathbb C^n\otimes\bigwedge^k\mathbb C^n
$$
carry its natural $\operatorname{SO}(n)$-action. Let $r(t)$ be rotation through $t$ in a coordinate plane. For every complex representation $\mu_0$ of $\operatorname{SO}(n)$ on a complete normed space $W$, every $s>1$, and every $\kappa\in\{0,1\}$, the map $\phi\mapsto T_{s,\kappa}\phi$ on $\operatorname{Hom}_{\mathbb C}(E_{j,k},W)$ is injective.

**Proof.** The defining representation has a rotation eigenbasis with weights $1,-1,0,\ldots,0$. An exterior basis vector therefore has weight in $\{-1,0,1\}$. Tensoring exterior basis vectors gives a basis of $E_{j,k}$ with weights in $\{-2,-1,0,1,2\}$. The preceding moment identities imply nonvanishing on all five weights when $s>1$. They also imply $C_s(\kappa)\ne0$ for $\kappa\in\{0,1\}$. Apply the preceding proposition. $\square$

**Proposition.** Let $q:V\to U$ be a surjective complex linear map between representations $\mu$ and $\nu$ of $K$, and suppose that
$$
q\mu(r(t))=\nu(r(t))q\qquad(t\in\mathbb R).
$$
For every $\phi:U\to W$,
$$
T^{\mu}_{s,\kappa}(\phi q)
=(T^{\nu}_{s,\kappa}\phi)q.
$$
Consequently, injectivity of $T^{\mu}_{s,\kappa}$ implies injectivity of $T^{\nu}_{s,\kappa}$.

**Proof.** The intertwining identity makes the integrands equal pointwise. If $T^{\nu}_{s,\kappa}\phi=T^{\nu}_{s,\kappa}\psi$, the displayed equality and injectivity for $V$ give $\phi q=\psi q$. Surjectivity of $q$ gives $\phi=\psi$. $\square$

**Proposition.** Let $K$ be a Lie group, let $\mu$ be a smooth finite-dimensional complex representation of $K$, and let $r:\mathbb R\to K$ be a smooth one-parameter subgroup satisfying $r(2\pi)=1$. Put $X=r'(0)$ and
$$
A=i\,d\mu(X)\in\operatorname{End}_{\mathbb C}(V).
$$
Suppose that every eigenvalue $z$ of $A$ satisfies $|z|\le2$. For every $s>1$ and every $\kappa$ with $C_s(\kappa)\ne0$, the normalized compact integral $T_{s,\kappa}$ is injective.

**Proof.** Write each Jordan block of $d\mu(X)$ as $bI+N$, with $N$ nilpotent. Periodicity gives $e^{2\pi b}e^{2\pi N}=I$. Comparison of eigenvalues gives $e^{2\pi b}=1$, and hence $e^{2\pi N}=I$. Thus $N(2\pi I+(2\pi)^2N/2!+\cdots)=0$. The factor in parentheses is invertible because its constant term is nonzero and $N$ is nilpotent. Therefore $N=0$. It follows that the eigenspaces of $d\mu(X)$ span $V$. These eigenspaces are also eigenspaces of $A$. If $Av=zv$ and $v\ne0$, the one-parameter subgroup acts by
$$
\mu(r(t))v=e^{-izt}v.
$$
Evaluating at $2\pi$ gives $z\in\mathbb Z$. The eigenvalue bound therefore gives $z\in\{-2,-1,0,1,2\}$. All corresponding Fourier moments are nonzero for $s>1$. The compact integral thus determines the coefficient map on every eigenspace, and hence on $V$. $\square$

**Definition.** Let $K$ be a Lie group, let $C\subset K$ be a subgroup, and let $\mu_0$ be a smooth complex representation of $K$ on a finite-dimensional complete normed space $W$. Define $P_C(\mu_0)$ to consist of the smooth functions $f:K\to W$ satisfying
$$
f(cu)=\mu_0(c)f(u)\qquad(c\in C,\ u\in K)
$$
whose right translates $R_kf$, defined by $(R_kf)(u)=f(uk)$, span a finite-dimensional complex vector space. Right translation makes $P_C(\mu_0)$ a representation of $K$.

**Proposition.** Let $r:\mathbb R\to K$ be a continuous one-parameter subgroup with $r(\pi)\in C$. Suppose that for every $c\in C$ either
$$
r(t)c=cr(t)\quad(t\in\mathbb R),
\qquad\text{or}\qquad
r(t)c=cr(-t)\quad(t\in\mathbb R).
$$
Suppose that $W$ is the sum of the rotation-weight spaces of weights $\kappa$ and $-\kappa$. For every $s>0$ such that $C_s(\kappa)\ne0$, the formula
$$
(A_{s,\kappa}f)(u)=C_s(\kappa)^{-1}\mu_0(r(-\pi/2))
 \int_0^\pi(\sin t)^{s-1}f(r(t)u)\,dt
$$
defines a $K$-equivariant endomorphism of $P_C(\mu_0)$. It fixes every function $f_v(u)=\mu_0(u)v$.

**Proof.** Write $q=r(-\pi/2)$ and $w(t)=(\sin t)^{s-1}$. The integral converges because $w$ is integrable and each orbit function is continuous on the compact interval. Suppose first that $c$ commutes with every $r(t)$. The inducing covariance of $f$ and the identity $qc=cq$ give
$$
\mu_0(q)\int_0^\pi w(t)f(r(t)cu)\,dt
=\mu_0(c)\mu_0(q)\int_0^\pi w(t)f(r(t)u)\,dt.
$$
Suppose instead that $r(t)c=cr(-t)$. Since $r(-\pi)\in C$, substitution $t\mapsto\pi-t$ gives
$$
\int_0^\pi w(t)f(r(t)cu)\,dt
=\mu_0(c)\mu_0(r(-\pi))\int_0^\pi w(t)f(r(t)u)\,dt.
$$
The signed rotation identity gives $qcr(-\pi)=cq$, so the same covariance follows. The integral commutes with right translation. On the finite-dimensional space spanned by the translates of $f$, evaluation of the integral is a linear map to $W$; the smooth matrix coefficients of this space show that $A_{s,\kappa}f$ is smooth. Its right translates span an image of that finite-dimensional space. Thus $A_{s,\kappa}$ preserves $P_C(\mu_0)$ and is $K$-equivariant.

For a rotation eigenvector of weight $a$, the integral followed by $\mu_0(q)$ is multiplication by $C_s(a)$. Since $C_s(-\kappa)=C_s(\kappa)$, the normalization fixes both weight spaces. Apply this observation to $\mu_0(u)v$ to obtain $A_{s,\kappa}f_v=f_v$. $\square$

**Proposition.** Let $\tau$ be a finite-dimensional smooth representation of $K$ on $V$. For a $K$-equivariant map $F:V\to P_C(\mu_0)$ define $\phi_F(v)=F(v)(1)$. Then
$$
F(v)(u)=\phi_F(\tau(u)v),
\qquad
\phi_{A_{s,\kappa}\circ F}=T_{s,\kappa}\phi_F.
$$
If $T_{s,\kappa}$ is injective on $\operatorname{Hom}_{\mathbb C}(V,W)$, then
$$
F\longmapsto A_{s,\kappa}\circ F
$$
is injective on $\operatorname{Hom}_K(V,P_C(\mu_0))$. In particular, this holds for $s>1$ when $r$ is smooth, $r(2\pi)=1$, and the eigenvalues of $i\,d\tau(r'(0))$ have absolute value at most $2$.

**Proof.** Evaluate $F(\tau(u)v)=R_uF(v)$ at the identity. Substituting the resulting orbit formula in the defining integral gives the second identity. Equality of the images of $F$ and $G$ therefore gives $T_{s,\kappa}\phi_F=T_{s,\kappa}\phi_G$. Injectivity of the compact integral gives $\phi_F=\phi_G$, and the orbit formula gives $F=G$. The last assertion follows from the preceding proposition concerning the actual orbit differential. $\square$

**Proposition.** Let $n\ge2$, let $K=\operatorname{SO}(n)$, and let $C$ be its subgroup of diagonal sign matrices of determinant one. Let $r(t)$ be rotation in any coordinate plane. Then $r(\pi)\in C$, and every $c\in C$ satisfies one of the two signed rotation identities above. For $\kappa\in\{0,1\}$ and $s>1$, the constructed operator $A_{s,\kappa}$ is injective on
$$
\operatorname{Hom}_K\!\left(\bigwedge^j\mathbb C^n\otimes\bigwedge^k\mathbb C^n,
 P_C(\mu_0)\right)
\qquad(j,k\ge0),
$$
whenever $\mu_0$ satisfies the stated minimal-weight hypothesis.

**Proof.** The half turn has diagonal entries $-1$ on the chosen plane and $1$ elsewhere, hence lies in $C$. For $c=\operatorname{diag}(\varepsilon_1,\ldots,\varepsilon_n)$ and a plane with coordinate indices $p,q$, direct matrix multiplication gives
$$
cr(t)=r(\varepsilon_p\varepsilon_qt)c.
$$
The product $\varepsilon_p\varepsilon_q$ is $1$ or $-1$, which proves the required identities. The normalizing moments for $\kappa=0,1$ are nonzero at positive parameters. Apply the actual exterior-tensor integral theorem and the preceding multiplicity assertion. $\square$

**Definition.** Let $G$ be a finite-dimensional Lie group, and let $B,K\subset G$ be Lie subgroups. Let $\mathfrak a$ be a finite-dimensional real vector space, let $M$ be a discrete group, let $m:B\to M$ be a continuous homomorphism, and let $\ell:B\to\mathfrak a$ be a smooth homomorphism to the additive group. Let $\delta$ be a complex representation of $M$ on $W$. For a finite set $\Phi^+$ of real linear forms on $\mathfrak a$, put
$$
\rho=\frac12\sum_{\alpha\in\Phi^+}\alpha.
$$
Regard $\rho$ as complex-valued. For $\nu:\mathfrak a\to\mathbb C$ real linear, define
$$
\sigma_\nu(b)=e^{(\nu+\rho)(\ell(b))}\delta(m(b)).
$$
Let $I(\nu)$ be the representation of $K$ by right translation on the smooth functions $f:G\to W$ such that $f(bg)=\sigma_\nu(b)f(g)$ and the right $K$-translates of $f$ span a finite-dimensional space.

**Proposition.** Suppose there are smooth maps $b:G\to B$ and $k:G\to K$ with $g=b(g)k(g)$ for every $g\in G$. Set $C=B\cap K$. Suppose that $\ell|_C=0$ and $\delta\circ m|_C=\mu_0|_C$. Under the signed rotation and minimal-weight hypotheses of the compact-operator proposition, for every pair of real linear maps $\nu,\eta:\mathfrak a\to\mathbb C$, every $s>0$, and every $\kappa$ with $C_s(\kappa)\ne0$, there exists a $K$-equivariant map
$$
A_{s,\kappa}^{\nu,\eta}:I(\nu)\longrightarrow I(\eta)
$$
satisfying
$$
(A_{s,\kappa}^{\nu,\eta}f)(u)
=C_s(\kappa)^{-1}\mu_0(r(-\pi/2))
 \int_0^\pi(\sin t)^{s-1}f(r(t)u)\,dt
\qquad(u\in K).
$$
If $f\in I(\nu)$ and $g\in I(\eta)$ have the same compact restriction $u\mapsto\mu_0(u)v$, then $A_{s,\kappa}^{\nu,\eta}f=g$.

**Proof.** Restriction to $K$ identifies each $I(\xi)$ with $P_C(\mu_0)$. Indeed, the inverse sends $f_K$ to
$$
f_G(g)=\sigma_\xi(b(g))f_K(k(g)).
$$
Two $BK$ decompositions differ by an element of $C$; the equality $\sigma_\xi|_C=\mu_0|_C$ makes this formula independent of the decomposition. Smoothness follows from the chosen smooth factorization. Restriction and extension commute with right translation, so they preserve finiteness of the translate span. Conjugate the constructed compact operator by these restriction isomorphisms. Its literal compact formula gives the displayed identity, and its normalization on $u\mapsto\mu_0(u)v$ gives the last assertion. $\square$

**Lemma.** Let $G=\operatorname{GL}_2(\mathbb R)$, and let $B$ be its upper triangular subgroup. The differential of $B\hookrightarrow G$ identifies $\operatorname{Lie}(B)$ with the upper triangular matrices. Put
$$
H=\begin{pmatrix}1&0\\0&-1\end{pmatrix},
\qquad E=\begin{pmatrix}0&1\\0&0\end{pmatrix},
\qquad Z=I_2.
$$
For every $X\in\operatorname{Lie}(B)$,
$$
X=\frac{X_{11}-X_{22}}2H+X_{12}E+
  \frac{X_{11}+X_{22}}2Z.
$$
For $\ell(b)=(\log|b_{11}|,\log|b_{22}|)$,
$$
d\ell(H)=(1,-1),\qquad d\ell(E)=0,\qquad d\ell(Z)=(1,1).
$$
Moreover, $\operatorname{Ad}(g)Z=Z$ for every $g\in G$, and $\ell$ vanishes on $B\cap\operatorname{O}(2)$.

**Proof.** The group $B$ is the group of units of the upper triangular matrix algebra, so its inclusion has the stated tangent image. Comparing the four matrix entries gives the decomposition. Differentiation of the logarithms at the identity gives $d\ell(X)=(X_{11},X_{22})$. Scalar matrices commute with every matrix. Finally, an upper triangular orthogonal matrix is diagonal with entries $\pm1$, whose absolute logarithms vanish. $\square$

**Theorem.** Let $G=\operatorname{GL}_2(\mathbb R)$, let $B$ be upper triangular, let $K=\operatorname{O}(2)$, and let $C=B\cap K$. Let $m:B\to M$ be a continuous homomorphism to a discrete group. Let $\delta$ be a complex representation of $M$ on a finite-dimensional complete normed space $W$, and let $\mu_0$ be a smooth representation of $K$ on $W$ satisfying
$$
(\delta\circ m)|_C=\mu_0|_C.
$$
Use the positive root $\alpha(a_1,a_2)=a_1-a_2$, the half-sum $\rho=\alpha/2$, and the split logarithm $\ell$ of the preceding lemma. For $x,y\in\mathbb R$, let $I(x,y)$ be the normalized principal series with parameter $\nu_{x,y}(a)=xa_1+ya_2$ as defined above. Put
$$
r(t)=\begin{pmatrix}\cos t&\sin t\\-\sin t&\cos t\end{pmatrix}.
$$
Suppose that $\kappa\in\{0,1\}$ and $W$ is the sum of the rotation-weight spaces of weights $\kappa$ and $-\kappa$. If $s=x-y>0$, there exists a map
$$
A_{x,y}:I(x,y)\longrightarrow I(y,x)
$$
which is $K$-equivariant, intertwines the full complexified Lie algebra, and satisfies
$$
(A_{x,y}f)(u)=C_s(\kappa)^{-1}\mu_0(r(-\pi/2))
 \int_0^\pi(\sin t)^{s-1}f(r(t)u)\,dt
\qquad(u\in K).
$$
The map sends the section with compact restriction $u\mapsto\mu_0(u)v$ in $I(x,y)$ to the section with the same compact restriction in $I(y,x)$, for every $v\in W$.

**Proof.** The triangular–orthogonal factorization gives the smooth compact restriction isomorphisms. The preceding lemma gives the vanishing of the split logarithm on $C$. Its diagonal signs either commute with $r(t)$ or reverse $t$, and $r(\pi)\in C$. The compact-operator construction therefore supplies $A_{x,y}$ and its normalization. The moments $C_s(0)$ and $C_s(1)$ are nonzero for $s>0$.

It remains to prove Lie intertwining. For $F(t)=f(r(t))$, the actual normalized inducing differential gives
$$
(d\pi_{x,y}(H)f)(r(t))=(s+1)\cos(2t)F(t)+\sin(2t)F'(t),
$$
$$
(d\pi_{x,y}(E)f)(r(t))=
 \frac{s+1}{2}\sin(2t)F(t)+\sin^2t\,F'(t).
$$
With $w(t)=(\sin t)^{s-1}$, integration by parts gives
$$
\int_0^\pi w(t)\bigl((s+1)\cos(2t)F(t)+\sin(2t)F'(t)\bigr)\,dt
=(1-s)\int_0^\pi w(t)F(t)\,dt,
$$
$$
\int_0^\pi w(t)\bigl(\tfrac{s+1}{2}\sin(2t)F(t)+\sin^2t\,F'(t)\bigr)\,dt=0.
$$
For the first identity integrate the derivative of $2(\sin t)^s\cos t\,F(t)$; for the second integrate the derivative of $(\sin t)^{s+1}F(t)$. The boundary values vanish because $s>0$. These are exactly the target inducing-fibre identities, since
$$
(\nu_{y,x}+\rho)(d\ell(H))=1-s,\qquad
(\nu_{y,x}+\rho)(d\ell(E))=0.
$$
The scalar direction has the same value $x+y$ on both parameters. Thus the fibre identity holds on $\operatorname{Lie}(B)$ by the displayed decomposition, and it holds on $\operatorname{Lie}(K)$ by compact equivariance. These tangent spaces span $\operatorname{Lie}(G)$. For $u\in K$, the identities
$$
R_u d\pi(X)=d\pi(\operatorname{Ad}(u)X)R_u,
\qquad A_{x,y}R_u=R_uA_{x,y}
$$
propagate the fibre equation to $u$. Inducing covariance and $G=BK$ propagate it to every point of $G$. Complex linearity gives the full complexified Lie-algebra assertion. $\square$

**Corollary.** Under the hypotheses of the theorem, suppose that $x-y>1$. Let $\tau$ be a smooth finite-dimensional representation of $K$ on $V$, and put
$$
R=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
If every eigenvalue of $i\,d\tau(R)$ has absolute value at most $2$, then
$$
\operatorname{Hom}_K(V,I(x,y))\longrightarrow\operatorname{Hom}_K(V,I(y,x)),
\qquad F\longmapsto A_{x,y}\circ F
$$
is injective.

**Proof.** Evaluation at the identity gives $\phi_F(v)=F(v)(1)$ and
$$
\phi_{A_{x,y}\circ F}=T_{s,\kappa}\phi_F.
$$
The actual rotation has period $2\pi$, and the actual differential bound gives injectivity of $T_{s,\kappa}$ for $s>1$. Equality after composition therefore implies $\phi_F=\phi_G$. Compact equivariance gives equality on $K$, and inducing covariance gives equality on $G=BK$. $\square$

**Definition.** Let $K$ be a finite-dimensional Lie group, let $C\subset K$ be a subgroup, and let $r:\mathbb R\to K$ be a smooth homomorphism with $r(2\pi)=1$ and $r(\pi)\in C$. Let $\tau$ and $\mu_0$ be complex representations on a finite-dimensional space $V$ and a complete normed space $W$, respectively, with $\tau$ smooth. Suppose that $q=r(\pi/2)$ normalizes $C$. Define the coefficient space and its quarter-rotation action by
$$
\mathcal M=\operatorname{Hom}_C(V,W),\qquad
(Q\phi)(v)=\mu_0(q^{-1})\phi(\tau(q)v).
$$
Here $C$ acts on $V$ and $W$ by restriction of $\tau$ and $\mu_0$.

**Lemma.** The map $Q$ preserves $\mathcal M$ and satisfies $Q^2=1$.

**Proof.** For $c\in C$, put $d=qcq^{-1}\in C$. The identities $qc=dq$ and $q^{-1}d=cq^{-1}$, together with the $C$-equivariance of $\phi$, give
$$
(Q\phi)(\tau(c)v)=\mu_0(c)(Q\phi)(v).
$$
Moreover, $q^2=r(\pi)\in C$. Consequently,
$$
(Q^2\phi)(v)=\mu_0(q^{-2})\phi(\tau(q^2)v)=\phi(v).
$$
This proves both assertions. $\square$

**Theorem.** Retain this notation, and suppose that every eigenvalue of $i\,d\tau(r'(0))$ has absolute value at most $2$.

If $\mu_0(r(t))=1$ for every $t\in\mathbb R$, then, for every $s>0$ and $\phi\in\mathcal M$,
$$
(1+s)T_{s,0}\phi=\phi+sQ\phi.
$$
Thus the normalized even integral has the meromorphic continuation
$$
\mathcal A_0(z)=\frac{1+zQ}{1+z}.
$$
This family is holomorphic for $z\ne-1$, satisfies $\mathcal A_0(0)=1$, and obeys
$$
\mathcal A_0(-z)\mathcal A_0(z)=1\qquad(z\ne\pm1).
$$

If $\mu_0(r(\pi))=-1$, then, for every $s>0$ and $\phi\in\mathcal M$,
$$
T_{s,1}\phi=Q\phi.
$$
Hence the normalized odd integral has the entire, invertible continuation $\mathcal A_1(z)=Q$, with $\mathcal A_1(z)^{-1}=Q$. All assertions of holomorphy and meromorphy hold after evaluation at every $\phi\in\mathcal M$ and $v\in V$.

**Proof.** Periodicity and finite dimensionality give a decomposition into integral rotation weights. The differential bound restricts these weights to $-2,-1,0,1,2$. For a vector $v$ of weight $k$,
$$
\tau(r(\pi))v=(-1)^kv,\qquad \tau(q)v=i^kv.
$$
In the even case, endpoint equivariance forces $\phi(v)=0$ for odd $k$. The Fourier-moment identities give
$$
\frac{M_s(0)}{C_s(0)}=1,\qquad
\frac{M_s(2)}{C_s(0)}=\frac{M_s(-2)}{C_s(0)}=\frac{1-s}{1+s}.
$$
Since $i^0=1$ and $i^{\pm2}=-1$, these three identities give the asserted even formula on each surviving weight space. In the odd case, endpoint equivariance forces $\phi(v)=0$ for even $k$. The identities
$$
\frac{M_s(1)}{C_s(1)}=i,\qquad
\frac{M_s(-1)}{C_s(1)}=-i
$$
then give $T_{s,1}\phi=Q\phi$ on the two surviving weight spaces. Summing the weight components proves both integral identities. The displayed continuations have the stated regularity. Finally, $Q^2=1$ gives
$$
(1-zQ)(1+zQ)=(1-z^2)1,
$$
which proves the inverse formula. $\square$

**Proposition.** Suppose that $\mathcal S(z)$ is an endomorphism-valued family on $\mathcal M$ whose evaluations are meromorphic on $\mathbb C$, and that $\mathcal S(s)=T_{s,\kappa}$ for every $s>0$, where $\kappa=0$ or $1$ under the corresponding hypotheses of the theorem. Then every evaluated meromorphic germ of $\mathcal S$ equals the corresponding germ of $\mathcal A_\kappa$. At a parameter $z$ where both evaluated families are continuous, $\mathcal S(z)=\mathcal A_\kappa(z)$.

**Proof.** For each $\phi$ and $v$, the two meromorphic functions agree at every positive real parameter. The identity theorem gives equality of their meromorphic germs. If both functions are continuous at $z$, their common punctured germ has the same limit at $z$, so their values agree. This holds for every $\phi$ and $v$, and hence gives equality of endomorphisms. $\square$

**Corollary.** For the original two-line factor $K=\operatorname{O}(2)$ and $C=B\cap K$, the quarter rotation normalizes $C$. The preceding families therefore apply to every smooth finite-dimensional detecting representation satisfying the actual differential bound. The even family is regular and invertible for $0\le s<1$, including $s=0$. The odd family is regular and invertible for every complex parameter when the inducing extension has rotation weights $1$ and $-1$.

**Proof.** The subgroup $C$ consists of the diagonal sign matrices. Conjugation by the quarter rotation interchanges their two diagonal entries. Its square is the half turn in $C$. Rotation weights $1$ and $-1$ both have half-turn action $-1$. Apply the theorem and its inverse formulas. $\square$

The odd action $Q$ need not be scalar when the inducing carrier is reducible. The real two-line assertions construct the normalized principal-series operator, prove full Lie intertwining and multiplicity injectivity above parameter one, and construct its regular coefficient continuations under the stated hypotheses. Identification of the original inducing parity data and detecting type, the comparison on the original principal-series multiplicities, the discrete-series-plane and end realizations, their finite complementary factorization, the fixed zero-exponent summand, and survival in the selected Langlands quotient remain open.

[Lean statements and proofs](../../../../lean/ClassicalFPP/SectionFour.lean).

[The selected-induction contradiction](../../../../lean/ClassicalFPP/SectionFourZeroReduction.lean), [the actual exterior sign characters](../../../../lean/ClassicalFPP/SectionFourLineCharacters.lean), and [the natural exterior multiplication map](../../../../lean/ClassicalFPP/SectionFourSignPieri.lean).
