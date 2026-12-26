---
id: classical_fpp.section_five_proofs
title: Residual contents and local symplectic calculations in Section 5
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
    locator: Section 5, contents, residual blocks, norm inequalities, local exchanges and end multipliers
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFive
  - ClassicalFPP.SectionFiveContents
  - ClassicalFPP.SectionFiveProjection
  - ClassicalFPP.SectionFiveTransfer
  - ClassicalFPP.SectionFiveUnitaryCoefficients
  - ClassicalFPP.SectionFiveInducingComparison
  - ClassicalFPP.SectionFiveMinusculeRoots
  - ClassicalFPP.SectionFiveMinusculeQuotient
  - ClassicalFPP.SectionFiveMinusculeLie
  - ClassicalFPP.SectionFiveMinusculeCartan
  - ClassicalFPP.SectionFiveMinusculeOpposite
  - ClassicalFPP.SectionFiveCompactSymplecticRealForm
  - ClassicalFPP.SectionFiveCompactSymplecticComplexification
  - ClassicalFPP.SectionFiveCompactSymplecticTangents
  - ClassicalFPP.SectionFiveMinusculeWeights
  - ClassicalFPP.SectionFiveMinusculeBase
  - ClassicalFPP.SectionFiveMinusculePositive
  - ClassicalFPP.SectionFiveMinusculeCoroots
  - ClassicalFPP.SectionFiveMinusculeTensor
  - ClassicalFPP.SectionFiveMinusculeWeyl
  - ClassicalFPP.SectionFiveMinusculeHalfSum
  - ClassicalFPP.SectionFiveHighestDominance
  - ClassicalFPP.SectionFiveMinusculeVerma
  - ClassicalFPP.SectionFiveVermaHighestLine
  - ClassicalFPP.SectionFiveVermaCentralCharacter
  - ClassicalFPP.SectionFiveVermaEvaluation
  - ClassicalFPP.SectionFiveHighestCentralCharacter
  - ClassicalFPP.SectionFiveHighestWeightComparison
  - ClassicalFPP.SectionFiveHighestEquivalence
  - ClassicalFPP.SectionFiveVermaEnveloping
  - ClassicalFPP.SectionFiveHighestIrreducible
  - ClassicalFPP.SectionFiveHighestWeightDetermination
  - ClassicalFPP.SectionFiveVermaIrreducible
  - ClassicalFPP.SectionFiveVermaSingularLines
  - ClassicalFPP.SectionFiveVermaRelations
  - ClassicalFPP.SectionFiveVermaPresentation
  - ClassicalFPP.SectionFiveInducedLine
  - ClassicalFPP.SectionFiveVermaRootRelations
  - ClassicalFPP.SectionFivePowerRelations
  - ClassicalFPP.SectionFiveRootPowerEquivalence
  - ClassicalFPP.SectionFiveMinusculePresentation
  - ClassicalFPP.SectionFiveMinusculeExponents
  - ClassicalFPP.SectionFiveMinusculeLowestQuotient
  - ClassicalFPP.SectionFiveMinusculeDual
  - ClassicalFPP.SectionFiveHighestSubmodule
  - ClassicalFPP.SectionFiveMinusculeOccurrence
  - ClassicalFPP.SectionFiveCompactAtoms
  - ClassicalFPP.SectionFiveCompactDifferential
  - ClassicalFPP.SectionFiveCompactTensor
  - ClassicalFPP.SectionFiveQuaternionicCoordinates
  - ClassicalFPP.SectionFiveQuaternionicMatrix
  - ClassicalFPP.SectionFiveQuaternionicMatrixRange
  - ClassicalFPP.SectionFiveQuaternionicLevi
  - ClassicalFPP.SectionFiveQuaternionicSiegelLevi
  - ClassicalFPP.SectionFiveQuaternionicSiegelRadical
  - ClassicalFPP.SectionFiveSiegelContainment
  - ClassicalFPP.SectionFiveQuaternionicRealForm
  - ClassicalFPP.SectionFiveQuaternionicComplexification
  - ClassicalFPP.SectionFiveQuaternionicCartan
  - ClassicalFPP.SectionFiveQuaternionicCompactAlgebra
  - ClassicalFPP.SectionFiveQuaternionicCompactForm
  - ClassicalFPP.SectionFiveQuaternionicCompactDefining
  - ClassicalFPP.SectionFiveQuaternionicCompactInverse
  - ClassicalFPP.SectionFiveQuaternionicCompactEvaluation
  - ClassicalFPP.SectionFiveQuaternionicCompactEquivalence
  - ClassicalFPP.SectionFiveQuaternionicRealification
  - ClassicalFPP.SectionFiveQuaternionicCompactRealPoints
  - ClassicalFPP.SectionFiveQuaternionicCompactDifferential
  - ClassicalFPP.SectionFiveQuaternionicCompactTangent
  - ClassicalFPP.SectionFiveQuaternionicCompactBlocks
  - ClassicalFPP.SectionFiveQuaternionicCompactInclusion
  - ClassicalFPP.SectionFiveSymplecticPointSeparation
  - ClassicalFPP.SectionFiveQuaternionicPointSeparation
  - ClassicalFPP.SectionFiveQuaternionicProductDefining
  - ClassicalFPP.SectionFiveQuaternionicAdjoint
  - ClassicalFPP.SectionFiveQuaternionicAdjointCompatibility
  - ClassicalFPP.SectionFiveQuaternionicDiagonalGrading
  - ClassicalFPP.SectionFiveQuaternionicContentGrading
  - ClassicalFPP.SectionFiveQuaternionicGradingReal
  - ClassicalFPP.SectionFiveQuaternionicGradedParabolic
  - ClassicalFPP.SectionFiveQuaternionicSiegelLie
  - ClassicalFPP.SectionFiveQuaternionicSiegelComplexification
  - ClassicalFPP.SectionFiveQuaternionicSiegelPair
  - ClassicalFPP.SectionFiveQuaternionicSiegelCoefficients
  - ClassicalFPP.SectionFiveTensorHighest
  - ClassicalFPP.SectionFiveDualIrreducible
  - ClassicalFPP.SectionFiveLowestRootPowers
  - ClassicalFPP.SectionFiveVermaDual
  - ClassicalFPP.SectionFiveResidual
  - ClassicalFPP.SectionFiveSites
  - ClassicalFPP.SectionFiveSiteDecomposition
  - ClassicalFPP.SectionFiveOriginalContents
  - ClassicalFPP.SectionFiveExterior
  - ClassicalFPP.SectionFiveBlocks
  - ClassicalFPP.SectionFiveExchangeMaps
  - ClassicalFPP.SectionFiveExchangeDegree
  - ClassicalFPP.SectionFiveExchangeSymplectic
  - ClassicalFPP.SectionFiveExchangeWitness
  - ClassicalFPP.SectionFiveExchangeFinite
  - ClassicalFPP.SectionFiveExchangeFiniteWitness
  - ClassicalFPP.SectionFiveExchangeHighestWeight
  - ClassicalFPP.SectionFiveExchangeCasimir
  - ClassicalFPP.SectionFiveExchangePolynomialCasimir
  - ClassicalFPP.SectionFiveExchangeTensorCasimir
  - ClassicalFPP.SectionFiveExchangeCrossCasimir
  - ClassicalFPP.SectionFiveExchangeCrossAction
  - ClassicalFPP.SectionFiveExchangeHookCasimir
  - ClassicalFPP.SectionFiveExchangeBivector
  - ClassicalFPP.SectionFiveExchangeTensorMultiplication
  - ClassicalFPP.SectionFiveExchangeAlternation
  - ClassicalFPP.SectionFiveExchangeInvariantInsertion
  - ClassicalFPP.SectionFiveExchangeKernelProjection
  - ClassicalFPP.SectionFiveExchangeCartanProduct
  - ClassicalFPP.SectionFiveExchangeZeroFinite
  - ClassicalFPP.SectionFiveExchangeZeroWitness
  - ClassicalFPP.SectionFiveExchangeZeroCasimir
  - ClassicalFPP.SectionFiveQuaternionicMultiplier
  - ClassicalFPP.SectionFiveSphereMeasure
  - ClassicalFPP.SectionFiveSphereMoments
  - ClassicalFPP.SectionFiveQuaternionicMoments
  - ClassicalFPP.SectionFiveQuaternionicProjection
  - ClassicalFPP.SectionFiveQuaternionicEnd
  - ClassicalFPP.SectionFiveQuaternionicType
  - ClassicalFPP.SectionFiveQuaternionicCompact
  - ClassicalFPP.SectionFiveQuaternionicCompactRepresentation
  - ClassicalFPP.SectionFiveQuaternionicCompactL2
  - ClassicalFPP.SectionFiveQuaternionicLinear
  - ClassicalFPP.SectionFiveQuaternionicLargeCompact
  - ClassicalFPP.SectionFiveQuaternionicLargeL2
  - ClassicalFPP.SectionFiveQuaternionicProduct
  - ClassicalFPP.SectionFiveQuaternionicComplex
  - ClassicalFPP.SectionFiveQuaternionicComplexAction
  - ClassicalFPP.SectionFiveQuaternionicConstant
  - ClassicalFPP.SectionFiveQuaternionicComplexType
  - ClassicalFPP.SectionFiveQuaternionicComplexProjection
  - ClassicalFPP.SectionFiveQuaternionicFiberIrreducible
  - ClassicalFPP.SectionFiveQuaternionicDefiningIrreducible
  - ClassicalFPP.SectionFiveQuaternionicTransition
  - ClassicalFPP.SectionFiveQuaternionicGeneralEnd
  - ClassicalFPP.SectionFiveQuaternionicRankOneGroup
  - ClassicalFPP.SectionFiveQuaternionicIndefiniteHermitian
  - ClassicalFPP.SectionFiveQuaternionicBoundary
  - ClassicalFPP.SectionFiveQuaternionicInduced
  - ClassicalFPP.SectionFiveQuaternionicInducedCompact
  - ClassicalFPP.SectionFiveQuaternionicBoost
  - ClassicalFPP.SectionFiveQuaternionicCurve
  - ClassicalFPP.SectionFiveContinuousDerivative
  - ClassicalFPP.SectionFiveQuaternionicAverage
  - ClassicalFPP.SectionFiveQuaternionicContinuousType
  - ClassicalFPP.SectionFiveQuaternionicBoostDerivative
  - ClassicalFPP.SectionFiveQuaternionicIntertwiner
  - ClassicalFPP.SectionFiveQuaternionicIntertwinerSignature
  - ClassicalFPP.SectionFiveQuaternionicSpherical
  - ClassicalFPP.SectionFiveQuaternionicSphericalDerivative
  - ClassicalFPP.SectionFiveQuaternionicSphericalIntertwiner
  - ClassicalFPP.SectionFiveQuaternionicSphericalSignature
  - ClassicalFPP.SectionFiveLowestWeight
  - ClassicalFPP.HighestGradingCoinvariants
  - ClassicalFPP.BottomLayerResidualShift
  - ClassicalFPP.TensorEigenvalueBound
  - ClassicalFPP.SectionFiveResidualShift
  - ClassicalFPP.SectionFiveResidualNorm
  - ClassicalFPP.SectionFiveCompactPrefix
  - ClassicalFPP.SectionFiveDiagonalPrefix
  - ClassicalFPP.EigenvalueQuotient
  - ClassicalFPP.SectionFiveDiagonalQuotient
  - ClassicalFPP.SymplecticProductEmbedding
  - ClassicalFPP.SymplecticReindex
  - ClassicalFPP.SectionFiveQuaternionicCompactDirectSum
  - ClassicalFPP.SectionFiveQuaternionicDiagonalCompact
  - ClassicalFPP.SymmetricPowerLinearEquiv
  - ClassicalFPP.SectionFiveQuaternionicLineInducing
  - ClassicalFPP.SectionFiveQuaternionicLineCoordinates
  - ClassicalFPP.SectionFiveQuaternionicLineHighest
  - ClassicalFPP.SectionFiveQuaternionicCompactLine
  - ClassicalFPP.SectionFiveQuaternionicResidualParabolic
  - ClassicalFPP.SectionFiveQuaternionicResidualCoefficient
  - ClassicalFPP.SymmetricPowerEigenline
  - ClassicalFPP.ContinuousSymmetricPower
  - ClassicalFPP.FiniteContinuousSemisimple
  - ClassicalFPP.CyclicEigenlineIrreducible
  - ClassicalFPP.SectionFiveQuaternionicLineCyclic
  - ClassicalFPP.SectionFiveQuaternionicLineEigenline
  - ClassicalFPP.SectionFiveQuaternionicLineIrreducible
  - ClassicalFPP.IrreducibleRestriction
  - ClassicalFPP.SectionFiveQuaternionicLineCompactType
  - ClassicalFPP.SectionFiveQuaternionicResidualCartan
  - ClassicalFPP.FiniteTensorIrreducible
  - ClassicalFPP.SectionFiveQuaternionicResidualIrreducible
  - ClassicalFPP.FixedCartanRootSubcomodule
  - ClassicalFPP.SectionFiveQuaternionicResidualProperParabolic
  - ClassicalFPP.CompactCartanTangentLift
  - ClassicalFPP.SectionFiveQuaternionicResidualCartanTangent
  - ClassicalFPP.SymplecticCutoffCentralizer
  - ClassicalFPP.SymplecticCutoffAssembly
  - ClassicalFPP.GeneralLinearParameterAlgebra
  - ClassicalFPP.ZeroOneCoordinatePartition
  - ClassicalFPP.SectionFiveQuaternionicCutoffParameters
  - ClassicalFPP.SectionFiveQuaternionicCompactFactorPoints
  - ClassicalFPP.SectionFiveQuaternionicCutoffParameterMatrix
  - ClassicalFPP.SectionFiveQuaternionicCentralizerEvaluation
  - ClassicalFPP.SectionFiveQuaternionicCutoffCentralizer
  - ClassicalFPP.SectionFiveQuaternionicResidualCentralizer
  - ClassicalFPP.SectionFiveQuaternionicResidualBottomCartan
  - ClassicalFPP.SectionFiveQuaternionicResidualIdentity
  - ClassicalFPP.SectionFiveQuaternionicSplitElement
  - ClassicalFPP.CartanSplitSpectrum
  - ClassicalFPP.SplitAdjointParabolic
  - ClassicalFPP.SplitAdjointCompactIntersection
  - ClassicalFPP.SectionFiveQuaternionicOrdinaryParabolic
  - ClassicalFPP.RationalStabilizerTangent
  - ClassicalFPP.RestrictedAdjointModule
  - ClassicalFPP.SectionFiveQuaternionicOrdinaryCompact
  - ClassicalFPP.SectionFiveQuaternionicOrdinaryCompactTangent
  - ClassicalFPP.HighestWeightLine
  - ClassicalFPP.HighestWeightMultiplicity
  - ClassicalFPP.SectionFiveDeformation
  - ClassicalFPP.SectionFiveGap
  - ClassicalFPP.SectionFiveQuaternionicCompactLeviEvaluation
  - ClassicalFPP.SectionFiveQuaternionicCompactProductLeviEvaluation
  - ClassicalFPP.SectionFourPlaneFiberSpectrum
  declarations:
  - ClassicalFPP.realPart_le_of_nonnegative_lowering_weights
  - ClassicalFPP.tensor_sum_eigenvalue_realPart_le
  - ClassicalFPP.tensor_sum_bounded_eigenspaces_eq_top
  - ClassicalFPP.bounded_eigenspaces_eq_top_of_surjective
  - ClassicalFPP.eigenvalue_realPart_le_of_surjective
  - ClassicalFPP.highestWeight_weightSpace_eq_span
  - ClassicalFPP.lieModuleHom_finrank_le_one_of_weight_line
  - ClassicalFPP.SectionFive.diagonal_quotient_prefix_bounds
  - ClassicalFPP.SectionFive.diagonal_quotient_cost_minimum
  - ClassicalFPP.SectionFive.quaternionicResidualCompactEmbedding
  - ClassicalFPP.SectionFive.quaternionicResidualCompactEmbedding_injective
  - ClassicalFPP.SectionFive.quaternionicLineInducing
  - ClassicalFPP.SectionFive.quaternionicLineInducing_tprod_of_norm_one
  - ClassicalFPP.SectionFive.quaternionicLineInducing_positive_real
  - ClassicalFPP.SectionFive.quaternionicLineCoefficientCoordinates_intertwines
  - ClassicalFPP.SectionFive.quaternionicLineComplexInducing_eq
  - ClassicalFPP.SectionFive.quaternionicLineComplexHighest_ne_zero
  - ClassicalFPP.SectionFive.quaternionicLineComplexHighest_torus
  - ClassicalFPP.SectionFive.quaternionicCompactLineEquiv
  - ClassicalFPP.SectionFive.quaternionicCompactLineUnits
  - ClassicalFPP.SectionFive.quaternionicGradedParabolic_proper_of_coordinate
  - ClassicalFPP.SectionFive.quaternionicResidualParabolic
  - ClassicalFPP.SectionFive.quaternionicResidualParabolic_theta
  - ClassicalFPP.SectionFive.quaternionicResidualParabolic_proper
  - ClassicalFPP.SectionFive.quaternionicResidualParabolic_levi_sup_radical
  - ClassicalFPP.SectionFive.quaternionicResidualLeviProjection_kernel
  - ClassicalFPP.SectionFive.quaternionicResidualInducingCoefficient
  - ClassicalFPP.SectionFive.quaternionicResidualCompactCoefficient_independent
  - ClassicalFPP.SectionFive.quaternionicResidualCoefficientHighest_ne_zero
  - ClassicalFPP.SectionFive.quaternionicResidualCoefficientHighest_torus
  - ClassicalFPP.SectionFour.RealPlane.spanning_eigenline_of_unique_index
  - ClassicalFPP.span_symmetricPower_basis_tensors
  - ClassicalFPP.symmetricPower_eigenspace_eq_span
  - ClassicalFPP.symmetricPower_continuous_coefficients
  - ClassicalFPP.representation_semisimple_of_continuous_coefficients
  - ClassicalFPP.irreducible_of_cyclic_eigenline
  - ClassicalFPP.SectionFive.quaternionicUnitSymmetricPower_cyclic
  - ClassicalFPP.SectionFive.quaternionicUnitSymmetricPower_extremal_eigenline
  - ClassicalFPP.SectionFive.quaternionicUnitSymmetricPower_continuous_coefficients
  - ClassicalFPP.SectionFive.quaternionicUnitSymmetricPower_semisimple
  - ClassicalFPP.SectionFive.quaternionicUnitSymmetricPower_irreducible
  - ClassicalFPP.irreducible_of_irreducible_restriction
  - ClassicalFPP.SectionFive.quaternionicCompactLineCoefficient_irreducible
  - ClassicalFPP.SectionFive.quaternionicLineComplexInducing_compact
  - ClassicalFPP.SectionFive.quaternionicLineComplexInducing_irreducible
  - ClassicalFPP.SectionFive.quaternionicLineInducing_irreducible
  - ClassicalFPP.SectionFive.quaternionicResidualGradingCoordinates_dominant
  - ClassicalFPP.SectionFive.quaternionicResidualCompatiblePositiveCartan
  - ClassicalFPP.SectionFive.quaternionicResidualCompatiblePositiveCartan_adapted
  - ClassicalFPP.SectionFive.quaternionicResidualCompatiblePositiveCartan_compact_positive
  - ClassicalFPP.SectionFive.quaternionicResidualInducingCoefficient_compact
  - ClassicalFPP.SectionFive.quaternionicResidualCompactCoefficient_irreducible
  - ClassicalFPP.SectionFive.quaternionicResidualInducingCoefficient_irreducible
  - ClassicalFPP.SectionFive.quaternionicResidualCompactCoefficient_surjective
  - ClassicalFPP.SectionFive.quaternionicResidualCompactCoefficient_cyclic
  - ClassicalFPP.SectionFive.quaternionicResidualGradedLeviPair
  - ClassicalFPP.SectionFive.quaternionicResidualGradedParabolicPair
  - ClassicalFPP.SectionFive.quaternionicResidualProperParabolic
  - ClassicalFPP.SectionFive.quaternionicResidualProperParabolic_q
  - ClassicalFPP.SectionFive.quaternionicResidualProperParabolic_l
  - ClassicalFPP.SectionFive.exists_quaternionicResidualCartanTangent
  - ClassicalFPP.SectionFive.quaternionicResidualCartanTangent
  - ClassicalFPP.SectionFive.quaternionicResidualCartanTangent_eq
  - ClassicalFPP.SectionFive.quaternionicCompactComplexEval
  - ClassicalFPP.SectionFive.quaternionicCompactComplexEval_matrix
  - ClassicalFPP.SectionFive.quaternionicCompactProductComplexEval
  - ClassicalFPP.SectionFive.quaternionicCompactProductComplexEval_blocks
  - ClassicalFPP.SectionFive.quaternionicCompactProductCoordinate_isDomain
  - ClassicalFPP.SectionFive.quaternionicCutoffParameterAlgebra_isDomain
  - ClassicalFPP.SectionFive.quaternionicCutoffParameterEval_constants
  - ClassicalFPP.SectionFive.quaternionicCutoffParameterEval_left
  - ClassicalFPP.SectionFive.quaternionicCutoffParameterEval_right
  - ClassicalFPP.SectionFive.quaternionicCutoffParameterAmbientEval
  - ClassicalFPP.SectionFive.quaternionicCutoffParameterAmbientEval_specialize
  - ClassicalFPP.SectionFive.quaternionicLieCentralizerEval
  - ClassicalFPP.SectionFive.quaternionicLieCentralizerEval_comp
  - ClassicalFPP.SectionFive.quaternionicLieCentralizerUniversal_commutes
  - ClassicalFPP.SectionFive.quaternionicCutoffCentralizerParameterMap
  - ClassicalFPP.SectionFive.quaternionicCutoffCentralizerParameterMap_injective
  - ClassicalFPP.SectionFive.quaternionicCutoffCentralizerCoordinate_isDomain
  - ClassicalFPP.SectionFive.quaternionicZeroOneCentralizerCoordinate_isDomain
  - ClassicalFPP.SectionFive.quaternionicResidualCompactLeviCoordinate_isDomain
  - ClassicalFPP.SectionFive.quaternionicResidualCompactLeviCoordinate_connected
  - ClassicalFPP.SectionFive.quaternionicResidualCompactLeviCoordinate_points
  - ClassicalFPP.BottomLayerCartan.noncompactShift_eq_zero_of_bracket
  - ClassicalFPP.BottomLayerCartan.noncompactShift_coroot_eq_zero
  - ClassicalFPP.SectionFive.quaternionic_noncompactShift_coordinate_zero
  - ClassicalFPP.SectionFive.quaternionic_noncompactShift_zero_of_support
  - ClassicalFPP.SectionFive.quaternionicResidualGradingCoordinates
  - ClassicalFPP.SectionFive.quaternionicResidualCartanSpan
  - ClassicalFPP.SectionFive.quaternionic_original_residual_shift_zero
  - ClassicalFPP.SectionFive.compactRowExcess
  - ClassicalFPP.SectionFive.compactRowExcess_nonneg
  - ClassicalFPP.SectionFive.residual_full_norm_excess_minimum
  - ClassicalFPP.SectionFive.originalQuaternionicRowWeight_cost_excess
  - ClassicalFPP.SectionFive.originalQuaternionic_residual_cost_minimum
  - ClassicalFPP.SectionFive.originalQuaternionic_residual_cost_minimum_of_le
  - ClassicalFPP.SectionFive.original_retained_cost_minimum
  - ClassicalFPP.SectionFive.minusculePrefixElement
  - ClassicalFPP.SectionFive.minuscule_prefix_spectral_bounds
  - ClassicalFPP.SectionFive.minuscule_weight_prefix_bound
  - ClassicalFPP.SectionFive.prefixSum_castLE
  - ClassicalFPP.SectionFive.diagonal_weight_prefix_bounds
  - ClassicalFPP.SectionFive.diagonal_weight_cost_minimum
  - ClassicalFPP.SectionFive.content_ge_half
  - ClassicalFPP.SectionFive.content_projection
  - ClassicalFPP.SectionFive.terminal_content
  - ClassicalFPP.SectionFive.lowering_nonnegative_above_one
  - ClassicalFPP.SectionFive.minuscule_basis_weight
  - ClassicalFPP.SectionFive.minuscule_simple_root_powers_iff
  - ClassicalFPP.SectionFive.minuscule_positive_quotient_map_iff
  - ClassicalFPP.SectionFive.lowering_minuscule_quotient_map_above_one
  - ClassicalFPP.SectionFive.minusculeDefiningLieHom_injective
  - ClassicalFPP.SectionFive.minusculePositiveAlgebra_cartan
  - ClassicalFPP.SectionFive.minusculeComplexIsKilling
  - ClassicalFPP.SectionFive.minusculeCartan_isCartan
  - ClassicalFPP.SectionFive.minusculeCartan_mem_iff
  - ClassicalFPP.SectionFive.minusculeCartanEquiv
  - ClassicalFPP.SectionFive.minusculeDefining_weight
  - ClassicalFPP.SectionFive.minusculeDifferenceRoot_weight
  - ClassicalFPP.SectionFive.minusculeLongRoot_weight
  - ClassicalFPP.SectionFive.minusculeCartan_normalizes_positive
  - ClassicalFPP.SectionFive.exists_minusculeRootEquiv
  - ClassicalFPP.SectionFive.exists_minusculeBase
  - ClassicalFPP.SectionFive.minusculeIndexedRoot
  - ClassicalFPP.SectionFive.minusculeIndexedRoot_mem
  - ClassicalFPP.SectionFive.minusculeIndexedRoot_ne_zero
  - ClassicalFPP.SectionFive.minusculeIndexedRoot_weight
  - ClassicalFPP.SectionFive.exists_minusculePositiveAlgebra
  - ClassicalFPP.SectionFive.minusculeDifference_coroot
  - ClassicalFPP.SectionFive.minusculeLong_coroot
  - ClassicalFPP.SectionFive.minusculeRowWeight
  - ClassicalFPP.SectionFive.minusculeRowWeight_difference_coroot
  - ClassicalFPP.SectionFive.minusculeRowWeight_long_coroot
  - ClassicalFPP.SectionFive.minusculeWeightCoordinates
  - ClassicalFPP.SectionFive.minusculeWeightCoordinates_row
  - ClassicalFPP.SectionFive.minuscule_reflection_difference_coordinates
  - ClassicalFPP.SectionFive.minuscule_reflection_long_coordinates
  - ClassicalFPP.SectionFive.minusculeWeightSquares
  - ClassicalFPP.SectionFive.minusculeWeightSquares_difference
  - ClassicalFPP.SectionFive.minusculeWeightSquares_long
  - ClassicalFPP.SectionFive.minusculeWeightSquares_weyl
  - ClassicalFPP.SectionFive.minuscule_dominant_weyl_eq
  - ClassicalFPP.SectionFive.simple_coroot_complex_halfSum
  - ClassicalFPP.SectionFive.minusculeRho
  - ClassicalFPP.SectionFive.minusculeRho_eq_row
  - ClassicalFPP.SectionFive.minuscule_dominant_shifted_weyl_eq
  - ClassicalFPP.SectionFive.minusculeRowWeight_coordinates
  - ClassicalFPP.SectionFive.highest_weight_coroot_nat
  - ClassicalFPP.SectionFive.exists_dominant_row_of_simple_coroot_nat
  - ClassicalFPP.SectionFive.highest_weight_is_dominant_row
  - ClassicalFPP.SectionFive.minusculeRowWeight_dominant
  - ClassicalFPP.SectionFive.exists_minuscule_finite_verma_quotient
  - ClassicalFPP.SectionFive.verma_quotient_highest_line
  - ClassicalFPP.SectionFive.verma_quotient_center_scalar
  - ClassicalFPP.SectionFive.existsUnique_verma_quotient_centralCharacter
  - ClassicalFPP.SectionFive.exists_verma_highest_coefficient
  - ClassicalFPP.SectionFive.verma_quotient_center_evaluation
  - ClassicalFPP.SectionFive.highest_vector_center_evaluation
  - ClassicalFPP.SectionFive.highest_vector_centralCharacter
  - ClassicalFPP.SectionFive.highest_weights_same_shifted_orbit
  - ClassicalFPP.SectionFive.cartan_halfSum_neg
  - ClassicalFPP.SectionFive.cartanWeightLieHom
  - ClassicalFPP.SectionFive.dominant_highest_weights_eq_of_centralCharacter
  - ClassicalFPP.SectionFive.exists_enveloping_induced_equiv
  - ClassicalFPP.SectionFive.enveloping_highest_weight_coroot_nat
  - ClassicalFPP.SectionFive.verma_quotient_generator_action
  - ClassicalFPP.SectionFive.verma_quotient_generator_span
  - ClassicalFPP.SectionFive.isSimpleModule_of_cyclic_highest_line
  - ClassicalFPP.SectionFive.isSimpleModule_verma_quotient_of_comparison
  - ClassicalFPP.SectionFive.symplectic_highest_weight_eq
  - ClassicalFPP.SectionFive.isSimpleModule_finite_symplectic_verma_quotient
  - ClassicalFPP.SectionFive.highest_line_borel_stable
  - ClassicalFPP.SectionFive.simpleRoot_power_borel_stable
  - ClassicalFPP.SectionFive.span_borel_lines_eq_complement_span
  - ClassicalFPP.SectionFive.pbw_relation_span
  - ClassicalFPP.SectionFive.exists_pbw_relation_quotient_equiv
  - ClassicalFPP.SectionFive.exists_pbw_relation_quotient_equiv_of_image
  - ClassicalFPP.SectionFive.induced_generator_action
  - ClassicalFPP.SectionFive.induced_simpleRoot_power_borel_stable
  - ClassicalFPP.SectionFive.exists_induced_power_quotient_equiv
  - ClassicalFPP.SectionFive.exists_verma_root_power_quotient_equiv
  - ClassicalFPP.SectionFive.minusculeOpposite
  - ClassicalFPP.SectionFive.minusculeOpposite_apply
  - ClassicalFPP.SectionFive.minusculeOpposite_involutive
  - ClassicalFPP.SectionFive.minusculeOpposite_cartan
  - ClassicalFPP.SectionFive.minusculeOpposite_rootSpace
  - ClassicalFPP.SectionFive.minusculeOpposite_positive
  - ClassicalFPP.SectionFive.minusculeOpposite_map_positive
  - ClassicalFPP.SectionFive.minusculeOppositePositive
  - ClassicalFPP.SectionFive.span_range_smul_ne_zero
  - ClassicalFPP.SectionFive.algEquiv_left_span
  - ClassicalFPP.SectionFive.exists_scaled_relation_quotient_equiv
  - ClassicalFPP.SectionFive.rootSpace_nonzero_smul
  - ClassicalFPP.SectionFive.exists_opposite_simple_power_quotient_equiv
  - ClassicalFPP.SectionFive.minusculeSimpleIndex
  - ClassicalFPP.SectionFive.minusculeIndexedRoot_eq
  - ClassicalFPP.SectionFive.minuscule_simple_exponent
  - ClassicalFPP.SectionFive.minuscule_indexed_relations
  - ClassicalFPP.SectionFive.exists_opposite_row_quotient_equiv
  - ClassicalFPP.SectionFive.exists_minuscule_lowest_quotient_map
  - ClassicalFPP.SectionFive.minusculePositive_isScalarTower
  - ClassicalFPP.SectionFive.minusculePositive_ι_smul
  - ClassicalFPP.SectionFive.exists_minuscule_tensor_highest_of_dual_presentation
  - ClassicalFPP.SectionFive.exists_lieModuleEquiv_of_same_root_highestWeight
  - ClassicalFPP.SectionFive.nonempty_minuscule_linear_presentation
  - ClassicalFPP.SectionFive.exists_minuscule_dual_presentation
  - ClassicalFPP.SectionFive.exists_minuscule_verma_tensor_highest
  - ClassicalFPP.SectionFive.isIrreducible_of_cyclic_symplectic_highest
  - ClassicalFPP.SectionFive.isIrreducible_lieSpan_symplectic_highest
  - ClassicalFPP.SectionFive.tensor_highestWeight_of_lieEquiv
  - ClassicalFPP.SectionFive.exists_minuscule_tensor_highest
  - ClassicalFPP.SectionFive.exists_minuscule_tensor_constituent
  - ClassicalFPP.SectionFive.lowering_minuscule_constituent_above_one
  - ClassicalFPP.SectionFive.subrepresentation_irreducible_iff_isAtom
  - ClassicalFPP.SectionFive.finiteDifferentialSubrepresentationEquiv
  - ClassicalFPP.SectionFive.finiteDifferential_isIrreducible_iff
  - ClassicalFPP.SectionFive.exists_group_subrepresentation_of_differentiated_irreducible
  - ClassicalFPP.SectionFive.complexified_tensor_differential_tmul
  - ClassicalFPP.SectionFive.exists_minuscule_group_tensor_constituent
  - ClassicalFPP.SectionFive.quaternionComplexCoordinates
  - ClassicalFPP.SectionFive.quaternionComplexCoordinates_fst
  - ClassicalFPP.SectionFive.quaternionComplexCoordinates_snd
  - ClassicalFPP.SectionFive.quaternionComplexCoordinates_star_mul
  - ClassicalFPP.SectionFive.endQuaternionCoordinates
  - ClassicalFPP.SectionFive.endQuaternionCoordinates_inl
  - ClassicalFPP.SectionFive.endQuaternionCoordinates_inr
  - ClassicalFPP.SectionFive.endQuaternionCoordinates_hermitian
  - ClassicalFPP.SectionFive.endQuaternionMatrix
  - ClassicalFPP.SectionFive.endQuaternionMatrix_mulVec
  - ClassicalFPP.SectionFive.endQuaternionMatrix_preserves_forms
  - ClassicalFPP.SectionFive.endQuaternionMatrix_mem_unitary
  - ClassicalFPP.SectionFive.endQuaternionMatrix_mem_symplectic
  - ClassicalFPP.SectionFive.endQuaternionSymplecticHom
  - ClassicalFPP.SectionFive.endQuaternionMatrix_injective
  - ClassicalFPP.SectionFive.unitary_symplectic_preserves_forms
  - ClassicalFPP.SectionFive.exists_endQuaternionMatrix_iff
  - ClassicalFPP.SectionFive.mem_endQuaternionSymplectic_range_iff
  - ClassicalFPP.SectionFive.endQuaternionCompactMatrixEquiv
  - ClassicalFPP.SectionFive.compactSymplecticRealLieAlgebra
  - ClassicalFPP.SectionFive.symplectic_conjTranspose_mem
  - ClassicalFPP.SectionFive.compactSymplecticAdjoint
  - ClassicalFPP.SectionFive.compactSymplecticRealForm
  - ClassicalFPP.SectionFive.compactSymplecticRealForm_mem
  - ClassicalFPP.SectionFive.compactSymplecticRealPart
  - ClassicalFPP.SectionFive.compactSymplecticImagPart
  - ClassicalFPP.SectionFive.compactSymplectic_parts
  - ClassicalFPP.SectionFive.compactSymplecticComplexificationMap
  - ClassicalFPP.SectionFive.compactSymplecticComplexificationMap_tmul
  - ClassicalFPP.SectionFive.compactSymplecticComplexificationMap_bijective
  - ClassicalFPP.SectionFive.compactSymplecticComplexification
  - ClassicalFPP.SectionFive.compactSymplecticComplexification_tmul
  - ClassicalFPP.SectionFive.compactSymplectic_exp_mem
  - ClassicalFPP.SectionFive.compactSymplectic_curve_tangent
  - ClassicalFPP.SectionFive.exists_compactSymplectic_curve_iff
  - ClassicalFPP.SectionFive.quaternionicUnitaryLeviDatum
  - ClassicalFPP.SectionFive.quaternionicUnitaryFoldedDatum
  - ClassicalFPP.SectionFive.quaternionic_unitary_datum_translation
  - ClassicalFPP.SectionFive.quaternionic_unitary_inducing_equiv
  - ClassicalFPP.SectionFive.quaternionicSymplecticMatrixGroup
  - ClassicalFPP.SectionFive.quaternionicSymplecticMatrixGroup_mem
  - ClassicalFPP.SectionFive.quaternionic_symplecticLevi_mem_iff
  - ClassicalFPP.SectionFive.quaternionicUnitaryLeviHom
  - ClassicalFPP.SectionFive.quaternionicUnitaryLeviHom_injective
  - ClassicalFPP.SectionFive.quaternionicSiegelLevi
  - ClassicalFPP.SectionFive.quaternionicSiegelLeviHom
  - ClassicalFPP.SectionFive.quaternionicSiegelLeviHom_bijective
  - ClassicalFPP.SectionFive.quaternionicSiegelLeviEquiv
  - ClassicalFPP.SectionFive.quaternionicSiegelLeviEquiv_matrix
  - ClassicalFPP.SectionFive.siegelMixedSymmetric
  - ClassicalFPP.SectionFive.siegelMixedSymmetric_injective
  - ClassicalFPP.SectionFive.siegelMixedSymmetric_range
  - ClassicalFPP.SectionFive.siegelMixedAction
  - ClassicalFPP.SectionFive.siegelMixedCongruence
  - ClassicalFPP.SectionFive.siegelMixedSymmetric_lie
  - ClassicalFPP.SectionFive.siegelMixedSymmetric_congruence
  - ClassicalFPP.SectionFive.siegelMixedCongruence_det
  - ClassicalFPP.SectionFive.siegelMixedAction_trace
  - ClassicalFPP.SectionFive.siegelNoncompactRadical
  - ClassicalFPP.SectionFive.siegelNoncompactRadical_mem
  - ClassicalFPP.SectionFive.siegelNoncompactRadicalEquiv
  - ClassicalFPP.SectionFive.siegelNoncompactRadical_lie
  - ClassicalFPP.SectionFive.siegelNoncompactAdjoint
  - ClassicalFPP.SectionFive.siegelNoncompactAdjoint_trace
  - ClassicalFPP.SectionFive.siegelNoncompactCongruence
  - ClassicalFPP.SectionFive.siegelNoncompactCongruence_matrix
  - ClassicalFPP.SectionFive.siegelNoncompactCongruence_det
  - ClassicalFPP.SectionFive.siegel_folded_determinant_character
  - ClassicalFPP.SectionFive.symplecticSiegelParabolic
  - ClassicalFPP.SectionFive.symplecticSiegelParabolic_mem
  - ClassicalFPP.SectionFive.positive_diagonal_nonnegative_eigen_mem_siegel
  - ClassicalFPP.SectionFive.quaternionicSignatureForm_complex
  - ClassicalFPP.SectionFive.quaternionicSignatureForm_star
  - ClassicalFPP.SectionFive.quaternionicSignatureForm_square
  - ClassicalFPP.SectionFive.quaternionicSymplecticRealLie
  - ClassicalFPP.SectionFive.quaternionicSymplecticRealLie_mem
  - ClassicalFPP.SectionFive.quaternionicSymplecticConjugation_mem
  - ClassicalFPP.SectionFive.quaternionicRealUnitaryIncl
  - ClassicalFPP.SectionFive.quaternionicRealUnitaryIncl_injective
  - ClassicalFPP.SectionFive.quaternionicSymplecticRealPart
  - ClassicalFPP.SectionFive.quaternionicSymplecticImagPart
  - ClassicalFPP.SectionFive.quaternionicSymplectic_parts
  - ClassicalFPP.SectionFive.quaternionicSymplecticComplexificationMap
  - ClassicalFPP.SectionFive.quaternionicSymplecticComplexificationMap_tmul
  - ClassicalFPP.SectionFive.quaternionicSymplecticComplexificationMap_bijective
  - ClassicalFPP.SectionFive.quaternionicSymplecticComplexification
  - ClassicalFPP.SectionFive.quaternionicSymplecticComplexification_conjugation
  - ClassicalFPP.SectionFive.quaternionicSymplecticReal_neg_star
  - ClassicalFPP.SectionFive.quaternionicSymplecticCartan
  - ClassicalFPP.SectionFive.quaternionicSymplecticCartan_matrix
  - ClassicalFPP.SectionFive.quaternionicSymplecticCartan_involutive
  - ClassicalFPP.SectionFive.quaternionicSymplecticRealLie_finite
  - ClassicalFPP.SectionFive.quaternionicSymplecticRealLie_center
  - ClassicalFPP.SectionFive.quaternionicSymplecticRealLie_isKilling
  - ClassicalFPP.SectionFive.quaternionicSymplecticCartan_isCartan
  - ClassicalFPP.SectionFive.quaternionicSymplecticComplexification_theta
  - ClassicalFPP.SectionFive.quaternionicCompactExtraForm
  - ClassicalFPP.SectionFive.quaternionicCompactHopfIdeal
  - ClassicalFPP.SectionFive.quaternionicCompactCoordinateAlgebra
  - ClassicalFPP.SectionFive.quaternionicCompactRestriction
  - ClassicalFPP.SectionFive.quaternionicCompactRestriction_surjective
  - ClassicalFPP.SectionFive.quaternionicCompactGenericFullMatrix
  - ClassicalFPP.SectionFive.quaternionicCompactGenericMatrix
  - ClassicalFPP.SectionFive.quaternionicCompactGenericFullMatrix_restriction
  - ClassicalFPP.SectionFive.quaternionicCompactGenericMatrix_blocks
  - ClassicalFPP.SectionFive.quaternionicCompactGenericMatrix_symplectic
  - ClassicalFPP.SectionFive.quaternionicCompactGenericMatrix_orthogonal
  - ClassicalFPP.SectionFive.quaternionicCompactGenericFullMatrix_extra
  - ClassicalFPP.SectionFive.quaternionicCompactCoordinate_ext
  - ClassicalFPP.SectionFive.scalarSymplecticCayley_quaternionic_form
  - ClassicalFPP.SectionFive.unitary_upper_preserves_quaternionic_form
  - ClassicalFPP.SectionFive.quaternionicCompactComplexRestriction
  - ClassicalFPP.SectionFive.quaternionicCompactUniversal
  - ClassicalFPP.SectionFive.quaternionicCompactComplexMatrix
  - ClassicalFPP.SectionFive.quaternionicCompactComplexMatrix_extra
  - ClassicalFPP.SectionFive.quaternionicCompactComplexMatrix_inverse
  - ClassicalFPP.SectionFive.quaternionicCompactUniversal_symplectic
  - ClassicalFPP.SectionFive.quaternionicCompactGeneralLinearRestriction
  - ClassicalFPP.SectionFive.quaternionicCompactGeneralLinearRestriction_matrix
  - ClassicalFPP.SectionFive.quaternionicCompactDefiningRepresentation
  - ClassicalFPP.SectionFive.quaternionicCompactDefiningRepresentation_coefficients
  - ClassicalFPP.SectionFive.quaternionicCompactDefiningRepresentation_point
  - ClassicalFPP.SectionFive.quaternionicCompactExtraForm_blocks
  - ClassicalFPP.SectionFive.unitary_inverse_preserves_quaternionic_form
  - ClassicalFPP.SectionFive.symplectic_inverse_compact_extra
  - ClassicalFPP.SectionFive.quaternionicCompactEval
  - ClassicalFPP.SectionFive.quaternionicCompactEval_full
  - ClassicalFPP.SectionFive.quaternionicCompactEval_matrix
  - ClassicalFPP.SectionFive.quaternionicCompactSymplecticRestriction
  - ClassicalFPP.SectionFive.quaternionicCompactSymplecticRestriction_matrix
  - ClassicalFPP.SectionFive.quaternionicSymplecticUniversal
  - ClassicalFPP.SectionFive.quaternionicSymplecticUniversal_mem
  - ClassicalFPP.SectionFive.quaternionicCompactReverseRealHom
  - ClassicalFPP.SectionFive.quaternionicCompactReverseHom
  - ClassicalFPP.SectionFive.quaternionicCompactReverseHom_matrix
  - ClassicalFPP.SectionFive.quaternionicCompactReverseHom_upper
  - ClassicalFPP.SectionFive.quaternionicCompactComplexCoordinate_ext
  - ClassicalFPP.SectionFive.quaternionicCompactReverse_comp_forward
  - ClassicalFPP.SectionFive.quaternionicCompactForward_comp_reverse
  - ClassicalFPP.SectionFive.quaternionicCompactSymplecticHopfEquiv
  - ClassicalFPP.SectionFive.unitary_scalarCompactInverse_realification
  - ClassicalFPP.SectionFive.unitary_realification_compact
  - ClassicalFPP.SectionFive.unitary_symplectic_realification_extra
  - ClassicalFPP.SectionFive.quaternionicCompactRealPointMatrix
  - ClassicalFPP.SectionFive.quaternionicCompactRealPointMatrix_realification
  - ClassicalFPP.SectionFive.quaternionicCompactRealPointMatrix_unitary
  - ClassicalFPP.SectionFive.quaternionicCompactRealPointMatrix_symplectic
  - ClassicalFPP.SectionFive.quaternionicCompactRealPointMatrix_image
  - ClassicalFPP.SectionFive.quaternionicCompactRealPointMatrix_injective
  - ClassicalFPP.SectionFive.quaternionicCompactRealSymplecticHom
  - ClassicalFPP.SectionFive.quaternionicCompactRealSymplecticHom_injective
  - ClassicalFPP.SectionFive.quaternionicCompactRealSymplecticHom_range
  - ClassicalFPP.SectionFive.quaternionicCompactOriginalRealPointsEquiv
  - ClassicalFPP.SectionFive.quaternionicCompactOriginalRealPointsEquiv_matrix
  - ClassicalFPP.SectionFive.quaternionicCompactOriginalRealPointsEquiv_action
  - ClassicalFPP.SectionFive.quaternionicCompactUpperCoordinate_ext
  - ClassicalFPP.SectionFive.quaternionicCompactDefiningMatrixLieHom
  - ClassicalFPP.SectionFive.quaternionicCompactDefiningMatrixLieHom_apply
  - ClassicalFPP.SectionFive.quaternionicCompactDefiningMatrixLieHom_mem
  - ClassicalFPP.SectionFive.quaternionicCompactDefiningSymplecticLieHom
  - ClassicalFPP.SectionFive.quaternionicCompactDefiningSymplecticLieHom_injective
  - ClassicalFPP.SectionFive.quaternionicCompactSymplecticTangentPoint
  - ClassicalFPP.SectionFive.quaternionicCompactSymplecticTangentPoint_matrix
  - ClassicalFPP.SectionFive.quaternionicCompactSymplecticTangentPoint_fst
  - ClassicalFPP.SectionFive.quaternionicCompactSymplecticTangent
  - ClassicalFPP.SectionFive.quaternionicCompactSymplecticTangent_differential
  - ClassicalFPP.SectionFive.quaternionicCompactDefiningSymplecticLieHom_surjective
  - ClassicalFPP.SectionFive.quaternionicCompactDefiningLieEquiv
  - ClassicalFPP.SectionFive.quaternionicCompactBlockCoordinates
  - ClassicalFPP.SectionFive.quaternionicCompactBlockCoordinates_J
  - ClassicalFPP.SectionFive.quaternionicCompactBlockCoordinates_signature
  - ClassicalFPP.SectionFive.quaternionicCompactBlock_mem_iff
  - ClassicalFPP.SectionFive.quaternionicCompactBlockLieHom
  - ClassicalFPP.SectionFive.quaternionicCompactBlockLieHom_injective
  - ClassicalFPP.SectionFive.quaternionicCompactBlockLieHom_range_iff
  - ClassicalFPP.SectionFive.quaternionicCompactProductCoordinateAlgebra
  - ClassicalFPP.SectionFive.quaternionicCompactProductDefiningLieEquiv
  - ClassicalFPP.SectionFive.quaternionicCompactOriginalTangentInclusion
  - ClassicalFPP.SectionFive.quaternionicCompactOriginalTangentInclusion_matrix
  - ClassicalFPP.SectionFive.quaternionicCompactOriginalTangentInclusion_injective
  - ClassicalFPP.SectionFive.quaternionicCompactOriginalTangentInclusion_range
  - ClassicalFPP.SectionFive.symplecticCoordinateAlgebra_isReduced
  - ClassicalFPP.SectionFive.symplecticCoordinateAlgebraicPointsSeparate
  - ClassicalFPP.SectionFive.quaternionicCompactAlgebraicPointsSeparate
  - ClassicalFPP.SectionFive.quaternionicCompactProductAlgebraicPointsSeparate
  - ClassicalFPP.SectionFive.quaternionicCompactProductMatrix
  - ClassicalFPP.SectionFive.quaternionicCompactProductDefining
  - ClassicalFPP.SectionFive.quaternionicCompactProductDefining_coefficients
  - ClassicalFPP.SectionFive.quaternionicCompactProductMatrix_blocks
  - ClassicalFPP.SectionFive.quaternionicCompactProductMatrix_symplectic
  - ClassicalFPP.SectionFive.quaternionicCompactProductPoints
  - ClassicalFPP.SectionFive.quaternionicCompactProductPoints_matrix
  - ClassicalFPP.SectionFive.quaternionicCompactOriginalAdjoint
  - ClassicalFPP.SectionFive.quaternionicCompactOriginalAdjointInclusion
  - ClassicalFPP.SectionFive.quaternionicCompactOriginalAdjointInclusion_linear
  - ClassicalFPP.SectionFive.quaternionicCompactOriginalAdjoint_atPoint
  - ClassicalFPP.SectionFive.quaternionicCompactProductDefining_differential
  - ClassicalFPP.SectionFive.quaternionicCompactOriginalAdjoint_differential
  - ClassicalFPP.SectionFive.quaternionicCompactOriginalAdjoint_lie
  - ClassicalFPP.SectionFive.quaternionicCompactOriginalBracketHom
  - ClassicalFPP.SectionFive.originalQuaternionicSymplecticCartanPair
  - ClassicalFPP.SectionFive.symplecticDiagonalParameter
  - ClassicalFPP.SectionFive.symplecticDiagonalParameter_eigenvalue_real
  - ClassicalFPP.SectionFive.positive_diagonal_root_parabolic_le_siegel
  - ClassicalFPP.SectionFive.quaternionicDiagonalGrading
  - ClassicalFPP.SectionFive.quaternionicDiagonalGrading_matrix
  - ClassicalFPP.SectionFive.quaternionicDiagonalGrading_theta
  - ClassicalFPP.SectionFive.quaternionicGradedParabolic
  - ClassicalFPP.SectionFive.quaternionicGradedParabolic_le_siegel
  - ClassicalFPP.SectionFive.quaternionicContentCoordinates
  - ClassicalFPP.SectionFive.quaternionicContentCoordinates_ge_half
  - ClassicalFPP.SectionFive.quaternionicContentCoordinates_pos
  - ClassicalFPP.SectionFive.quaternionicContentGrading
  - ClassicalFPP.SectionFive.quaternionicContentGrading_matrix
  - ClassicalFPP.SectionFive.quaternionicContentGrading_theta
  - ClassicalFPP.SectionFive.quaternionicContentParabolic
  - ClassicalFPP.SectionFive.quaternionicContentParabolic_le_siegel
  - ClassicalFPP.SectionFive.quaternionicDiagonalGrading_conjugation
  - ClassicalFPP.SectionFive.quaternionicDiagonalGrading_imaginary_compact
  - ClassicalFPP.SectionFive.quaternionicContentGrading_imaginary_compact
  - ClassicalFPP.SectionFive.quaternionicGradedParabolic_theta
  - ClassicalFPP.SectionFive.quaternionicGradedParabolic_proper
  - ClassicalFPP.SectionFive.quaternionicContentParabolic_theta
  - ClassicalFPP.SectionFive.quaternionicContentParabolic_proper
  - ClassicalFPP.SectionFive.quaternionicSiegelConjugation
  - ClassicalFPP.SectionFive.quaternionicSiegelLie_mem_iff
  - ClassicalFPP.SectionFive.quaternionicUnitarySiegelLieHom
  - ClassicalFPP.SectionFive.quaternionicUnitarySiegelLieHom_injective
  - ClassicalFPP.SectionFive.quaternionicUnitarySiegelLieHom_range
  - ClassicalFPP.SectionFive.quaternionicSiegelRealLie
  - ClassicalFPP.SectionFive.quaternionicSiegelRealLieEquiv
  - ClassicalFPP.SectionFive.quaternionicSiegelComplexification
  - ClassicalFPP.SectionFive.quaternionicSiegelComplexification_tmul
  - ClassicalFPP.SectionFive.quaternionicSiegelComplexification_matrix
  - ClassicalFPP.SectionFive.quaternionicSiegelComplexification_conjugation
  - ClassicalFPP.SectionFive.quaternionicSiegelMatrixCoordinates
  - ClassicalFPP.SectionFive.originalQuaternionicSiegelPair
  - ClassicalFPP.SectionFive.quaternionicSiegelDefiningGKModule
  - ClassicalFPP.SectionFive.quaternionicSiegelDefiningGKModule_finite
  - ClassicalFPP.SectionFive.quaternionicSiegelDefiningGKModule_action
  - ClassicalFPP.SectionFive.quaternionicSiegelDefiningGKModule_compact
  - ClassicalFPP.SectionFive.quaternionicSiegelDeterminantCharacter
  - ClassicalFPP.SectionFive.quaternionicSiegelDeterminantCharacter_differential
  - ClassicalFPP.SectionFive.quaternionicSiegelDeterminantCharacter_point
  - ClassicalFPP.SectionFive.exists_quaternionicSiegel_full_coefficients
  - ClassicalFPP.SectionFive.lieDualAnnihilator
  - ClassicalFPP.SectionFive.lieDualCoannihilator
  - ClassicalFPP.SectionFive.lieDualAnnihilatorEquiv
  - ClassicalFPP.SectionFive.dual_lie_irreducible
  - ClassicalFPP.SectionFive.equiv_dual_of_surjective
  - ClassicalFPP.SectionFive.lowest_positive_cyclic
  - ClassicalFPP.SectionFive.coefficient_dual_positive_cyclic
  - ClassicalFPP.SectionFive.lowest_root_power_zero
  - ClassicalFPP.SectionFive.exists_cyclic_quotient_surjection
  - ClassicalFPP.SectionFive.enveloping_map_preserves_ker
  - ClassicalFPP.SectionFive.borel_span_le_ker
  - ClassicalFPP.SectionFive.exists_verma_quotient_lowest_coefficient
  - ClassicalFPP.SectionFive.exists_verma_dual_positive_generator
  - ClassicalFPP.SectionFive.exists_root_power_quotient_equiv
  - ClassicalFPP.SectionFive.minuscule_positive_presentation_cyclic
  - ClassicalFPP.SectionFive.tensorDualHomLieEquiv
  - ClassicalFPP.SectionFive.exists_tensor_highestWeight_of_cyclic_dual_map
  - ClassicalFPP.SectionFive.residual_pair_contents
  - ClassicalFPP.SectionFive.residual_unmatched_enumeration
  - ClassicalFPP.SectionFive.residual_exterior_gap
  - ClassicalFPP.SectionFive.lineWeight_bounds
  - ClassicalFPP.SectionFive.retainedRank_bounds
  - ClassicalFPP.SectionFive.tailWeight_site
  - ClassicalFPP.SectionFive.retained_weight_bound
  - ClassicalFPP.SectionFive.positive_site_parameters
  - ClassicalFPP.SectionFive.positive_coordinate_bounds
  - ClassicalFPP.SectionFive.original_residual_sites
  - ClassicalFPP.SectionFive.original_exterior_lower
  - ClassicalFPP.SectionFive.original_residual_contents
  - ClassicalFPP.SectionFive.original_near_boundary
  - ClassicalFPP.SectionFive.original_exterior_gap
  - ClassicalFPP.SectionFive.paired_zero_content
  - ClassicalFPP.SectionFive.original_exterior_content_gt_one
  - ClassicalFPP.SectionFive.original_retained_content_lt
  - ClassicalFPP.SectionFive.complete_content_blocks
  - ClassicalFPP.SectionFive.content_le_one_retained
  - ClassicalFPP.SectionFive.residual_norm_minimum
  - ClassicalFPP.SectionFive.exchange_constants
  - ClassicalFPP.SectionFive.exchangeSymplecticForm_invariant
  - ClassicalFPP.SectionFive.exchangeModification_equivariant
  - ClassicalFPP.SectionFive.exchangeVector_mem
  - ClassicalFPP.SectionFive.exchangeVector_modified
  - ClassicalFPP.SectionFive.exchangeFiniteTransition_ne_zero
  - ClassicalFPP.SectionFive.exchangeVector_cartan
  - ClassicalFPP.SectionFive.exchangeVector_positive
  - ClassicalFPP.SectionFive.exchangeCompactCasimir_highest
  - ClassicalFPP.SectionFive.exchangeVector_Casimir
  - ClassicalFPP.SectionFive.exchangeSymmetricPower_Casimir
  - ClassicalFPP.SectionFive.exchangeCompactCasimir_euler
  - ClassicalFPP.SectionFive.exchangeCompactCasimir_homogeneous
  - ClassicalFPP.SectionFive.exchangeCasimir_tensor_decomposition
  - ClassicalFPP.SectionFive.exchangeCompactCasimir_defining
  - ClassicalFPP.SectionFive.exchangeCrossCasimir_coordinates
  - ClassicalFPP.SectionFive.exchangeCrossCasimir_on_hook
  - ClassicalFPP.SectionFive.exchangeCompactCasimir_hook
  - ClassicalFPP.SectionFive.exchangeModification_Casimir_difference
  - ClassicalFPP.SectionFive.exchangeInvariantTensor_lie
  - ClassicalFPP.SectionFive.exchangeBivector_equivariant
  - ClassicalFPP.SectionFive.exchangeBivector_symmetrization
  - ClassicalFPP.SectionFive.exchangeInvariantInsertion_contraction_homogeneous
  - ClassicalFPP.SectionFive.exchangeHookProjection_contraction
  - ClassicalFPP.SectionFive.exchangeHookProjection_idempotent
  - ClassicalFPP.SectionFive.exchangeZeroTransition_ne_zero
  - ClassicalFPP.SectionFive.exchangeCompactCasimir_degree
  - ClassicalFPP.SectionFive.exchangeCompactCasimir_degreeHook
  - ClassicalFPP.SectionFive.exchangeZeroTransition_Casimir_difference
  - ClassicalFPP.SectionFive.quaternionicNormSq_rpow
  - ClassicalFPP.SectionFive.quaternionicWeightOneMultiplier_hasDerivAt
  - ClassicalFPP.SectionFive.quaternionicSphericalMultiplier_hasDerivAt
  - ClassicalFPP.SectionFive.endSphereEquiv_measurePreserving
  - ClassicalFPP.SectionFive.endSphere_second_moment
  - ClassicalFPP.SectionFive.endQuaternion_product_moment
  - ClassicalFPP.SectionFive.endQuaternion_conjugate_moment
  - ClassicalFPP.SectionFive.endQuaternion_normSq_moment
  - ClassicalFPP.SectionFive.endQuaternion_projection
  - ClassicalFPP.SectionFive.endQuaternion_projection_conjugate
  - ClassicalFPP.SectionFive.endQuaternion_projected_multiplier
  - ClassicalFPP.SectionFive.endQuaternionCoefficient_inner
  - ClassicalFPP.SectionFive.endQuaternionCoefficient_ne_zero
  - ClassicalFPP.SectionFive.endQuaternion_projected_multiplier_ne_zero
  - ClassicalFPP.SectionFive.endQuaternionInsertion_injective
  - ClassicalFPP.SectionFive.endQuaternionTypeEquiv
  - ClassicalFPP.SectionFive.endQuaternionType_finrank
  - ClassicalFPP.SectionFive.endQuaternionSphereRight_preserving
  - ClassicalFPP.SectionFive.endQuaternionCompactRepresentation
  - ClassicalFPP.SectionFive.endQuaternionCompactAction_const
  - ClassicalFPP.SectionFive.endQuaternionCompactAction_conjugate
  - ClassicalFPP.SectionFive.endQuaternionLpCompactAction_toLp
  - ClassicalFPP.SectionFive.endQuaternionLpCompactRepresentation
  - ClassicalFPP.SectionFive.endQuaternionLpCompactAction_norm
  - ClassicalFPP.SectionFive.endQuaternionLpCompactAction_fixed
  - ClassicalFPP.SectionFive.endQuaternionHermitian_invariant
  - ClassicalFPP.SectionFive.endQuaternionHermitian_move
  - ClassicalFPP.SectionFive.endQuaternionLargeRepresentation
  - ClassicalFPP.SectionFive.endQuaternionDefiningRepresentation
  - ClassicalFPP.SectionFive.endQuaternionLargeAction_coefficient
  - ClassicalFPP.SectionFive.endQuaternionTypeEuclideanEquiv
  - ClassicalFPP.SectionFive.endQuaternionLargeLpRepresentation
  - ClassicalFPP.SectionFive.endQuaternionLargeLpAction_norm
  - ClassicalFPP.SectionFive.endQuaternionLargeLpAction_coefficient
  - ClassicalFPP.SectionFive.endQuaternionLargeTypeEquiv
  - ClassicalFPP.SectionFive.endQuaternionProductRepresentation
  - ClassicalFPP.SectionFive.endQuaternionProductRepresentation_ae
  - ClassicalFPP.SectionFive.endQuaternionProductRepresentation_norm
  - ClassicalFPP.SectionFive.endQuaternionProductRepresentation_coefficient
  - ClassicalFPP.SectionFive.endQuaternionProductRepresentation_const
  - ClassicalFPP.SectionFive.endQuaternionProductTypeEquiv
  - ClassicalFPP.SectionFive.endQuaternionComplex_smul
  - ClassicalFPP.SectionFive.endQuaternionComplexInner
  - ClassicalFPP.SectionFive.endQuaternionComplex_finrank
  - ClassicalFPP.SectionFive.endQuaternionComplexProductAction_restrict
  - ClassicalFPP.SectionFive.endQuaternionComplexProductRepresentation
  - ClassicalFPP.SectionFive.endQuaternionComplexProduct_inner
  - ClassicalFPP.SectionFive.endQuaternionComplexFiberRepresentation
  - ClassicalFPP.SectionFive.endQuaternionConstantIsometry
  - ClassicalFPP.SectionFive.endQuaternionConstant_covariant
  - ClassicalFPP.SectionFive.endQuaternionConstantTypeEquiv
  - ClassicalFPP.SectionFive.endQuaternionConstantType_finrank
  - ClassicalFPP.SectionFive.endQuaternionComplexDefiningRepresentation
  - ClassicalFPP.SectionFive.endQuaternionComplexDefiningIsometry
  - ClassicalFPP.SectionFive.endQuaternionComplexInsertion_injective
  - ClassicalFPP.SectionFive.endQuaternionComplexInsertion_covariant
  - ClassicalFPP.SectionFive.endQuaternionComplexTypeEquiv
  - ClassicalFPP.SectionFive.endQuaternionComplexType_restrict
  - ClassicalFPP.SectionFive.endQuaternionComplexType_finrank
  - ClassicalFPP.SectionFive.endQuaternionComplexProjection_real
  - ClassicalFPP.SectionFive.endQuaternionComplex_projected_multiplier
  - ClassicalFPP.SectionFive.endQuaternionComplex_projected_multiplier_ne_zero
  - ClassicalFPP.SectionFive.endQuaternionComplexProjection_covariant
  - ClassicalFPP.SectionFive.endQuaternionComplexFiber_irreducible
  - ClassicalFPP.SectionFive.endQuaternionConstantType_irreducible
  - ClassicalFPP.SectionFive.endQuaternionComplexDefining_irreducible
  - ClassicalFPP.SectionFive.endQuaternionComplexType_irreducible
  - ClassicalFPP.SectionFive.endQuaternionTangentRepresentation
  - ClassicalFPP.SectionFive.endQuaternionEndTransition_formula
  - ClassicalFPP.SectionFive.endQuaternionEndTransition_single
  - ClassicalFPP.SectionFive.endQuaternionEndTransition_injective
  - ClassicalFPP.SectionFive.endQuaternionEndTransition_ne_zero
  - ClassicalFPP.SectionFive.endQuaternionEndTransition_covariant
  - ClassicalFPP.SectionFive.endQuaternion_complex_left_projection
  - ClassicalFPP.SectionFive.endQuaternionEndVariation_projection
  - ClassicalFPP.SectionFive.endQuaternionEndVariation_projection_ne_zero
  - ClassicalFPP.SectionFive.endQuaternionEndVariation_hasDerivAt
  - ClassicalFPP.SectionFive.endQuaternionCompactEmbedding
  - ClassicalFPP.SectionFive.endQuaternionDenominator_ne_zero
  - ClassicalFPP.SectionFive.endQuaternionIndefiniteHermitian_invariant
  - ClassicalFPP.SectionFive.endQuaternionBoundaryValue_norm
  - ClassicalFPP.SectionFive.endQuaternionDenominator_mul
  - ClassicalFPP.SectionFive.endQuaternionBoundary_mul
  - ClassicalFPP.SectionFive.endQuaternionBoundaryHomeomorph
  - ClassicalFPP.SectionFive.endQuaternionInducingWeight_mul
  - ClassicalFPP.SectionFive.endQuaternionInducedRepresentation
  - ClassicalFPP.SectionFive.endQuaternionInducedRepresentation_multiplier
  - ClassicalFPP.SectionFive.endQuaternionInducedEquiv
  - ClassicalFPP.SectionFive.endQuaternionInducedRepresentation_compact
  - ClassicalFPP.SectionFive.endQuaternionInducedRepresentation_compact_toLp
  - ClassicalFPP.SectionFive.endQuaternionBoost_add
  - ClassicalFPP.SectionFive.endQuaternionBoost_neg
  - ClassicalFPP.SectionFive.endQuaternionDenominator_boost
  - ClassicalFPP.SectionFive.quaternionicWeightOneMultiplier_curve
  - ClassicalFPP.SectionFive.continuousMap_comp_constant_hasDerivAt
  - ClassicalFPP.SectionFive.endQuaternionEndVariation_average
  - ClassicalFPP.SectionFive.endQuaternionComplexCoefficient_covariant
  - ClassicalFPP.SectionFive.endQuaternionBoost_constant_hasDerivAt
  - ClassicalFPP.SectionFive.endQuaternionBoost_constant_Lp_hasDerivAt
  - ClassicalFPP.SectionFive.endQuaternionBoost_projected_hasDerivAt
  - ClassicalFPP.SectionFive.endQuaternionIntertwiner_coefficient_scalar
  - ClassicalFPP.SectionFive.endQuaternionIntertwiner_coefficient_injective
  - ClassicalFPP.SectionFive.endQuaternionIntertwiner_constant_positive
  - ClassicalFPP.SectionFive.endQuaternionIntertwiner_coefficient_negative
  - ClassicalFPP.SectionFive.endQuaternionSphericalRepresentation
  - ClassicalFPP.SectionFive.endQuaternionSphericalWeight_formula
  - ClassicalFPP.SectionFive.endQuaternionSphericalRepresentation_compact
  - ClassicalFPP.SectionFive.endQuaternionSpherical_constant_hasDerivAt
  - ClassicalFPP.SectionFive.endQuaternionSphericalIntertwiner_firstSpace_scalar
  - ClassicalFPP.SectionFive.endQuaternionSphericalIntertwiner_firstSpace_injective
  - ClassicalFPP.SectionFive.endQuaternionSphericalIntertwiner_constant_pairing
  - ClassicalFPP.SectionFive.endQuaternionSphericalIntertwiner_firstSpace_negative
  - ClassicalFPP.SectionFive.moving_weight_zero_bounds
  - ClassicalFPP.SectionFive.moving_weight_one_bounds
  - ClassicalFPP.SectionFive.exists_moving_line
  - ClassicalFPP.SectionFive.moving_line_bound
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
generality:
  reviewed: true
  verdict: The residual content blocks and the stated finite-dimensional symplectic exchange maps are proved, together with the compact-weight and numerical assertions under their stated hypotheses. The complete representation-theoretic assertions of Section 5 remain open.
---

# Contents and residual inequalities

**Definition.** Let $p,q\in\mathbb N$. For nonnegative integral rows $\alpha=(\alpha_i)_{0\leq i<p}$ and $\beta=(\beta_j)_{0\leq j<q}$, define the shifted sites
$$
y_i=\alpha_i+2(p-i),\qquad z_j=\beta_j+2(q-j).
$$
Let $M$ be the multiset of these sites. For $B\in M$, let $n_<(B)$ be the number of sites less than $B$, counted with multiplicity, and let $t(B)=\operatorname{mult}_M(B)-1$. Put
$$
c(B)=B-1-n_<(B)-\frac{t(B)}2.
$$
Two original row positions are equivalent when their sites have equal contents. A content block is an equivalence class for this relation.

**Lemma.** Suppose that both rows are decreasing. Then $c(B)\geq\tfrac12$ for every $B\in M$. In positive rank, order the sites decreasingly as $b_0,\ldots,b_{N-1}$, where $N=p+q$. The vector $(c(b_i))_i$ is the Euclidean projection of $(b_i-N+i)_i$ onto the chamber of decreasing nonnegative vectors. If a row ends in zero, its last site has content $\tfrac12$ when the other row also has site $2$, and content $1$ otherwise. A dominant lowering at a site of content greater than one preserves nonnegative compact coordinates.

**Proof.** Each row has spacing at least two and all sites are at least two. If $B$ occurs in a row, twice the number of smaller sites in that row is at most $B-2$. In either row, twice the number of smaller sites is less than $B$. Each row contains $B$ at most once. These inequalities imply $c(B)\geq\tfrac12$. The two-row spacing gives $b_i-b_{i+2}\geq2$, so the existing type C projection theorem applies without truncation. At site $2$ there are no smaller sites and the multiplicity is one or two, giving the asserted terminal contents. A dominant lowering of a zero coordinate must lower the last coordinate; its content is therefore at most one. This proves the last assertion. $\square$

For the directional comparison, the complete changed unitary compact rows are required to remain decreasing. The content condition supplies the additional symplectic nonnegativity condition.

**Remark.** The condition $c>1$ alone does not imply dominance. Let $e_i$ and $f_j$ denote the coordinate vectors in the first and second rows, respectively. For $(\alpha\mid\beta)=(1,1\mid1)$, the sites are $(5,3\mid3)$, so $c(3)=3-1-\tfrac12=\tfrac32$. Nevertheless, the change $(\alpha+e_2\mid\beta-f_1)=(1,2\mid0)$ is not dominant. Thus Lemma 5.1 must retain the full row inequalities when asserting transfer of a local direction.

**Definition.** Let $N\geq0$ and let $d$ be a unitary block datum, with block shapes, compact row assignments and split parameters as in Theorem 3.2. Define $d_L$ and $\widehat d$ by replacing every block content $c$ by $c-(N+1)/2$ and $c+(N+1)/2$, respectively, retaining all other assignments. Denote integral translation of every block content by $n$ by $T_n$. Then
$$
\widehat d=T_{N+1}d_L.
$$
Indeed, on twice the content the equality is $2c+(N+1)=(2c-(N+1))+2(N+1)$, and every other field is identical.

**Proposition.** Fix the unitary matrix coordinates and full normalized induction data for $d_L$ described in the [Section 4 character comparison](section_four_proofs.md). Let $D$ be the complex coordinate algebra of the compact split Cartan, and suppose its complex points separate its elements: if $a\in D$ and $f(a)=0$ for every complex algebra homomorphism $f:D\to\mathbb C$, then $a=0$. Let $\chi$ be the ambient character whose full compact point values are $\det^{N+1}$ and whose differential is $(N+1)\operatorname{tr}$. Let $W$ and $\widehat W$ be one-dimensional inducing pair modules satisfying the full normalized inducing-character conditions for $d_L$ and $T_{N+1}d_L$, respectively, on the same inducing pair. Then
$$
\widehat W\cong W\otimes\chi|_{\mathrm{inducing\ pair}}.
$$
The comparison retains the complete compact character and every split parameter, including zero parameters.

**Proof.** The established ambient determinant-character theorem constructs every restriction of $\chi$ and proves that $W\otimes\chi$ has the full translated inducing character. Thus $\widehat W$ and $W\otimes\chi$ have the same scalar Lie action. The integral compact inducing exponents are uniquely determined: on a paired coordinate the exponent is twice the normalized content, on an unmatched coordinate it is the normalized content, and on the remaining coordinates it is zero. Hence the two modules also have the same scalar action at every complex compact point. Both vector spaces have dimension one, so choose a complex linear isomorphism between them. This isomorphism intertwines the Lie actions and all evaluated compact actions. Separation by complex points makes it colinear for the full compact coactions, proving that it is an isomorphism of pair modules. $\square$

The proposition proves the full coefficient isomorphism for the specified normalized unitary data. Identifying the original quaternionic Levi coefficients with these data, including its actual compact split Cartan, remains necessary. Once that identification is established, the existing character-induction and selected-constituent results of Section 4 apply directly; their general induction argument is not repeated here.

**Definition.** Let $r\geq1$, and let $V=\mathbb C^r\oplus\mathbb C^r$, with ordered bases $v_i^+,v_i^-$ for the two summands. For indices $a,b$ among $1,\ldots,r,-1,\ldots,-r$, write $E_{ab}$ for the matrix sending the $b$th basis vector to the $a$th basis vector and annihilating the other basis vectors. In the symplectic Lie algebra preserving $\left(\begin{smallmatrix}0&I\\-I&0\end{smallmatrix}\right)$, put
$$
H(t)=\operatorname{diag}(t_1,\ldots,t_r,-t_1,\ldots,-t_r),\qquad
X_j=E_{j,j+1}-E_{-(j+1),-j}\quad(1\leq j<r),\qquad Z=2E_{r,-r}.
$$
Let $e_i$ denote the $i$th coordinate weight, and set $\nu_i^+=e_i$ and $\nu_i^-=-e_i$. An integral weight is dominant when its coordinates are decreasing and nonnegative.

**Proposition.** The Killing form of $\mathfrak{sp}_{2r}(\mathbb C)$ is nondegenerate, and its diagonal subalgebra $\mathfrak h$ is a Cartan subalgebra. The map $\mathfrak h\to\mathbb C^r$ taking the first $r$ diagonal entries is a complex linear isomorphism with inverse $t\mapsto H(t)$.

**Proof.** Apply the established nondegeneracy theorem for the real symplectic Killing form and the theorem that the real diagonal symplectic subalgebra is a splitting Cartan. The standard Lie isomorphism
$$
c:\mathbb C\otimes_{\mathbb R}\mathfrak{sp}_{2r}(\mathbb R)\longrightarrow\mathfrak{sp}_{2r}(\mathbb C)
$$
has inverse $X\mapsto1\otimes\operatorname{Re}X+i\otimes\operatorname{Im}X$, where real and imaginary parts are taken entrywise. Thus $c$ carries the complexification of the real diagonal subalgebra precisely onto the complex diagonal subalgebra. Complexification preserves the Cartan property and nondegeneracy of the Killing form, and a Lie isomorphism preserves both properties. Applying the real diagonal-coordinate identity separately to the real and imaginary parts shows that each element of $\mathfrak h$ is uniquely $H(t)$. Both coordinate maps are complex linear. This proves the assertions. $\square$

**Definition.** Let $\Phi\subset\mathfrak h^*$ be the roots of $\mathfrak{sp}_{2r}(\mathbb C)$ relative to its diagonal Cartan subalgebra. For $\gamma\in\Phi$, write
$$
\mathfrak g_\gamma=\{Y\in\mathfrak{sp}_{2r}(\mathbb C):[H,Y]=\gamma(H)Y\text{ for every }H\in\mathfrak h\}.
$$

**Proposition.** The ordered set
$$
\Delta=(e_1-e_2,\ldots,e_{r-1}-e_r,2e_r)
$$
is a base of $\Phi$, with Cartan matrix of type $C_r$.

**Proof.** The real diagonal symplectic Cartan has the displayed standard base. The proved complexification theorem gives a bijection from its roots to the complex roots, preserving their values on real Cartan elements and carrying each canonical coroot to its complexification. The Lie isomorphism $c$ then gives the same correspondence with the actual complex symplectic matrices. Consequently all integral root--coroot pairings are preserved, and the base-transport theorem applies. Each transported simple root is determined by its values on the real diagonal Cartan, whose complex span is $\mathfrak h$. These values are precisely the successive coordinate differences and twice the last coordinate. The integral pairings also give the same Cartan matrix. $\square$

**Definition.** For $1\leq i\leq r$, let $d_i\in\mathbb C^r$ have $i$th coordinate one and every other coordinate zero. For $\nu\in\mathbb C^r$, define $\lambda_\nu\in\mathfrak h^*$ by
$$
\lambda_\nu(H(t))=\sum_{k=1}^r\nu_k t_k.
$$

**Proposition.** If $\alpha=e_i-e_j\in\Phi$ with $i\neq j$, then
$$
\alpha^\vee=H(d_i-d_j),\qquad \lambda_\nu(\alpha^\vee)=\nu_i-\nu_j.
$$
If $\alpha=2e_i\in\Phi$, then
$$
\alpha^\vee=H(d_i),\qquad \lambda_\nu(\alpha^\vee)=\nu_i.
$$

**Proof.** Put $X_{ij}=E_{i,j}-E_{-j,-i}$, $Z_i=2E_{i,-i}$ and $F_i=\tfrac12E_{-i,i}$. The Cartan commutator identities place $X_{ij},X_{ji}$ in the opposite root spaces for $e_i-e_j$, and $Z_i,F_i$ in the opposite root spaces for $2e_i$. Matrix multiplication gives
$$
[X_{ij},X_{ji}]=H(d_i-d_j),\qquad [Z_i,F_i]=H(d_i).
$$
Brackets of opposite root spaces lie in $\mathbb C\alpha^\vee$. In each case, the displayed bracket has value two under $\alpha$. Since $\alpha(\alpha^\vee)=2$, its coefficient of $\alpha^\vee$ is one. This proves the coroot formulas. Evaluation of $\lambda_\nu$ on the displayed diagonal matrices gives the remaining identities. $\square$

**Definition.** Let $W$ be the Weyl group of $\Phi$. For $\chi\in\mathfrak h^*$, define $a_i(\chi)=\chi(H(d_i))$ and let $S(\chi)$ be the multiset of the $r$ complex numbers $a_i(\chi)^2$.

**Proposition.** Reflection in $e_i-e_j$ interchanges $a_i$ and $a_j$, and reflection in $2e_i$ replaces $a_i$ by $-a_i$; the other coordinates are fixed. Consequently $S(w\chi)=S(\chi)$ for every $w\in W$ and every $\chi\in\mathfrak h^*$.

**Proof.** Substitute the preceding coroot formulas into $s_\alpha\chi=\chi-\chi(\alpha^\vee)\alpha$ and evaluate on $H(d_k)$. The resulting coordinate interchanges and sign changes preserve the multiset of squares. Every element of $W$ is a product of the simple reflections, so induction on such a product gives the final assertion. $\square$

**Corollary.** Let $\mu,\nu\in\mathbb N^r$ be decreasing. If $\lambda_\mu=w\lambda_\nu$ for some $w\in W$, then $\mu=\nu$.

**Proof.** The preceding proposition gives equality of the multisets of squared coordinates. Squaring is injective on $\mathbb N$, so the multisets of coordinates agree. Two decreasing finite sequences with the same multiset are equal. $\square$

**Proposition.** Let $\Phi^+$ be the positive roots determined by $\Delta$, and put $\rho=\tfrac12\sum_{\alpha\in\Phi^+}\alpha$. Then
$$
\rho=\lambda_{(r,r-1,\ldots,1)}.
$$
If $\mu,\nu\in\mathbb N^r$ are decreasing and $\lambda_\mu+\rho=w(\lambda_\nu+\rho)$ for some $w\in W$, then $\mu=\nu$.

**Proof.** A simple reflection permutes the positive roots other than its own simple root. The established reindexing theorem for this permutation gives $s_\alpha\rho=\rho-\alpha$ and hence $\rho(\alpha^\vee)=1$ for each simple root $\alpha$. The displayed row weight has the same values on every simple coroot by the canonical coroot formulas. The simple coroots form a basis of $\mathfrak h$, proving the formula for $\rho$. Both $\mu+(r,r-1,\ldots,1)$ and $\nu+(r,r-1,\ldots,1)$ are decreasing nonnegative integral rows. Apply the preceding corollary and subtract their common added row. $\square$

**Theorem.** Let $V$ be a finite-dimensional complex $\mathfrak{sp}_{2r}(\mathbb C)$-module. If $v\in V$ is nonzero, $Hv=\chi(H)v$ for every $H\in\mathfrak h$, and $Xv=0$ for every $\alpha\in\Phi^+$ and every $X\in\mathfrak g_\alpha$, then $\chi=\lambda_\mu$ for some decreasing $\mu\in\mathbb N^r$.

**Proof.** For every positive root $\alpha$, choose a normalized $\mathfrak{sl}_2$-triple with diagonal element $\alpha^\vee$. The positive member annihilates $v$, so the established primitive-vector theorem gives $\chi(\alpha^\vee)\in\mathbb N$. In particular, the last coordinate of $\chi$ is a nonnegative integer and every successive coordinate difference is a nonnegative integer. Starting at the last coordinate proves that all coordinates are nonnegative integers and decreasing. The matrices $H(d_i)$ form a basis of $\mathfrak h$, so these coordinates determine $\chi=\lambda_\mu$. $\square$

**Proposition.** Let $\mu\in\mathbb N^r$ be decreasing, and let $v=v_i^\epsilon$, where $1\leq i\leq r$ and $\epsilon\in\{+,-\}$. Then $H(t)v=\nu_i^\epsilon(t)v$ and $v\neq0$. Moreover,
$$
\left(\forall j<r,\ X_j^{\mu_j-\mu_{j+1}+1}v=0\right)
\quad\text{and}\quad Z^{\mu_r+1}v=0
\quad\Longleftrightarrow\quad \mu+\nu_i^\epsilon\text{ is dominant}.
$$

**Proof.** The diagonal action gives the stated weight and the basis vectors are nonzero. Each $X_j$ has square zero. Its kernel contains every displayed basis vector except $v_{j+1}^+$ and $v_j^-$, which it sends respectively to $v_j^+$ and $-v_{j+1}^-$. Thus, when $\mu_j>\mu_{j+1}$, the required power vanishes automatically. When $\mu_j=\mu_{j+1}$, the required power vanishes precisely when the change does not raise coordinate $j+1$ or lower coordinate $j$. These are exactly the adjacent dominance inequalities for $\mu+\nu_i^\epsilon$. Likewise, $Z^2=0$ and $Zv_r^-=2v_r^+$, while $Z$ annihilates all other basis vectors. The last root condition imposes no additional restriction when $\mu_r>0$; when $\mu_r=0$, it excludes lowering the last coordinate. Together with the adjacent inequalities, this is precisely nonnegativity of the changed dominant weight. This proves both implications. $\square$

The proposition proves the defining-representation root conditions. Identifying these conditions with multiplicities in tensor products of irreducible representations remains necessary for Lemma 5.1.

**Definition.** With the preceding notation, let $\mathfrak n$ be the Lie subalgebra of $\mathfrak{sp}_{2r}(\mathbb C)$ generated by $X_1,\ldots,X_{r-1},Z$. Let $U=U(\mathfrak n)$ be its universal enveloping algebra, with canonical map $\iota:\mathfrak n\to U$. For a decreasing $\mu\in\mathbb N^r$, define the left ideal
$$
J_\mu=\sum_{j<r}U\iota(X_j)^{\mu_j-\mu_{j+1}+1}+U\iota(Z)^{\mu_r+1},
\qquad Q_\mu=U/J_\mu.
$$
The defining action of $\mathfrak n$ on $V$ extends to $U$. Let $\Phi^+$ consist of the roots that are nonnegative integral combinations of the base $\Delta$.

**Proposition.** The defining homomorphism $\mathfrak{sp}_{2r}(\mathbb C)\to\operatorname{End}_{\mathbb C}(V)$ is injective. For every $t\in\mathbb C^r$, one has $[H(t),\mathfrak n]\subseteq\mathfrak n$.

**Proof.** The defining homomorphism is the restriction of the usual isomorphism between matrices and endomorphisms of the coordinate space. On the generating root vectors,
$$
[H(t),X_j]=(t_j-t_{j+1})X_j,\qquad [H(t),Z]=2t_rZ.
$$
The set of elements $Y\in\mathfrak n$ for which $[H(t),Y]\in\mathfrak n$ is closed under addition and scalar multiplication. The Jacobi identity shows that it is also closed under brackets. It contains all the generators and therefore equals $\mathfrak n$. $\square$

**Proposition.** The preceding matrix generators generate the full positive-root subalgebra:
$$
\mathfrak n=\sum_{\gamma\in\Phi^+}\mathfrak g_\gamma.
$$

**Proof.** Put $H_0=H(r,r-1,\ldots,1)$. The values of the simple roots on $H_0$ are $1,\ldots,1,2$. Since $\Delta$ is a base, every root takes a nonzero real value on $H_0$, and $\Phi^+$ consists precisely of those with positive value. Direct commutator identities place $X_j$ in $\mathfrak g_{e_j-e_{j+1}}$ and $Z$ in $\mathfrak g_{2e_r}$; each displayed matrix is nonzero. Choose normalized $\mathfrak{sl}_2$-triples for the simple roots. Every nonzero root space is one-dimensional, so the positive member of each triple is a scalar multiple of the corresponding displayed generator and belongs to $\mathfrak n$. The simple-root generation theorem therefore places every positive root space in $\mathfrak n$. Conversely, the sum of the positive root spaces is a Lie subalgebra, because brackets add root weights. It contains all the displayed generators and hence contains $\mathfrak n$. These two inclusions prove the equality. $\square$

**Definition.** Put $\mathfrak g=\mathfrak{sp}_{2r}(\mathbb C)$, $\mathfrak b=\mathfrak h+\mathfrak n$, $\mathfrak n^-=\sum_{\gamma\in-\Phi^+}\mathfrak g_\gamma$ and $H_0=H(r,r-1,\ldots,1)$. For $\chi\in\mathfrak h^*$, let $\mathbb C_\chi$ be the one-dimensional $\mathfrak b$-module on which $\mathfrak h$ acts by $\chi$ and $\mathfrak n$ acts trivially. Define
$$
M(\chi)=U(\mathfrak g)\otimes_{U(\mathfrak b)}\mathbb C_\chi,\qquad v_\chi=1\otimes1.
$$

**Theorem.** For every $\chi\in\mathfrak h^*$, the map $U(\mathfrak n^-)\to M(\chi)$ taking $u$ to $uv_\chi$ is a complex linear equivalence.

**Proof.** Choose bases of $\mathfrak n^-$ and $\mathfrak b$. The established relative Poincaré--Birkhoff--Witt equivalence expresses $M(\chi)$ as the direct sum of copies of $\mathbb C$ indexed by ordered monomials in the chosen basis of $\mathfrak n^-$. The Poincaré--Birkhoff--Witt basis of $U(\mathfrak n^-)$ has the same index set. Composing its coordinate isomorphism with the inverse of the relative equivalence gives a linear equivalence taking each ordered monomial to its action on $v_\chi$. These monomials form a basis, so the resulting equivalence is precisely the displayed map. $\square$

**Definition.** Let $S$ be an index set, let $r_s\in U(\mathfrak n^-)$ for every $s\in S$, and let $E:U(\mathfrak n^-)\to M(\chi)$ be the preceding natural equivalence. Put
$$
J=\sum_{s\in S}U(\mathfrak n^-)r_s,\qquad w_s=E(r_s),\qquad N=\sum_{s\in S}U(\mathfrak g)w_s.
$$

**Theorem.** Suppose that $Xw_s\in\mathbb Cw_s$ for every $s\in S$ and every $X\in\mathfrak b$. Then $E(J)=N$, and $E$ induces a complex linear equivalence
$$
\overline E:U(\mathfrak n^-)/J\longrightarrow M(\chi)/N
$$
such that $\overline E(u+J)=E(u)+N$ and $\overline E(ax)=a\overline E(x)$ for every $a\in U(\mathfrak n^-)$ and every $x\in U(\mathfrak n^-)/J$. On the right, $U(\mathfrak n^-)$ acts through its canonical homomorphism to $U(\mathfrak g)$.

**Proof.** In the relative Poincaré--Birkhoff--Witt basis, a word in the basis of $\mathfrak n^-$ precedes a word in the basis of $\mathfrak b$. The latter word acts on each $w_s$ by a scalar, by induction on its length. Consequently $N$ is the complex span of all $uw_s$, with $u\in U(\mathfrak n^-)$ and $s\in S$. Since $E(ar_s)=aE(r_s)$, this span is exactly $E(J)$. The quotient equivalence follows from the established equivalence induced by a linear equivalence carrying one subspace onto the other. The formulas on quotient classes follow from $E(au)=aE(u)$. $\square$

**Proposition.** Let $\mu\in\mathbb N^r$ be decreasing, write $\Delta=(\alpha_1,\ldots,\alpha_r)$ and put
$$
m_j=\mu_j-\mu_{j+1}\quad(j<r),\qquad m_r=\mu_r.
$$
There exist nonzero $F_j\in\mathfrak g_{-\alpha_j}$ such that
$$
\mathcal V_\mu=M(\lambda_\mu)\Big/\sum_{j=1}^r U(\mathfrak g)F_j^{m_j+1}v_{\lambda_\mu}
$$
is finite-dimensional and the image of $v_{\lambda_\mu}$ is nonzero.

**Proof.** The canonical coroot formulas give $\lambda_\mu(\alpha_j^\vee)=m_j\in\mathbb N$ for every $j$. The diagonal element $H_0$ is regular and defines the positive roots $\Phi^+$. The dominant integral Verma-quotient theorem therefore gives the displayed quotient, its finite dimension and survival of the highest vector. $\square$

**Lemma.** Let $V$ be a complex $U(\mathfrak g)$-module, let $\chi\in\mathfrak h^*$, and suppose that $v\in V$ satisfies $Yv=\chi(Y)v$ for every $Y\in\mathfrak h$ and $Xv=0$ for every $X\in\mathfrak n$. Let $\alpha\in\Delta$ and $m\in\mathbb N$ satisfy $\chi(\alpha^\vee)=m$. For every $F\in\mathfrak g_{-\alpha}$, the subspace $\mathbb C F^{m+1}v$ is preserved by $\mathfrak b$.

**Proof.** The established simple-root singular-vector theorem gives a nonzero $F_0\in\mathfrak g_{-\alpha}$ such that $w_0=F_0^{m+1}v$ is annihilated by $\mathfrak n$ and has Cartan weight $\chi-(m+1)\alpha$. The root space $\mathfrak g_{-\alpha}$ is one-dimensional, so $F=aF_0$ for some $a\in\mathbb C$. Thus $F^{m+1}v=a^{m+1}w_0$. The Cartan subalgebra preserves $\mathbb Cw_0$, and $\mathfrak n$ annihilates that line. Since $\mathfrak b=\mathfrak h+\mathfrak n$, the subspace $\mathbb C F^{m+1}v$ is preserved by $\mathfrak b$. This includes the case $F^{m+1}v=0$. $\square$

**Proposition.** Let $A,B$ be associative complex algebras with identity, let $e:A\to B$ be a complex algebra isomorphism, and let $S$ be an index set. Suppose that $r_s\in A$, $t_s\in B$ and $c_s\in\mathbb C^\times$ satisfy $e(r_s)=c_st_s$ for every $s\in S$. Put $J=\sum_sAr_s$ and $K=\sum_sBt_s$. Then $e$ induces a complex linear equivalence
$$
q:A/J\longrightarrow B/K,\qquad q(a+J)=e(a)+K,
$$
and $q(ax)=e(a)q(x)$ for every $a\in A$ and $x\in A/J$.

**Proof.** The image under $e$ of a generated left ideal is the left ideal generated by the images of its generators. Since $c_s\neq0$, the elements $c_st_s$ and $t_s$ generate the same left ideal for each $s$. Hence $e(J)=K$. The equivalence induced by the complex linear equivalence $e$ on these quotients gives $q$. The displayed formulas follow from multiplicativity of $e$. $\square$

**Corollary.** Let $\mathfrak a,\mathfrak c$ be Lie subalgebras of $\mathfrak g$, let $e:\mathfrak a\to\mathfrak c$ be a complex Lie algebra isomorphism, and let $S$ be an index set. For each $s\in S$, suppose that $F_s\in\mathfrak a$ and $Y_s\in\mathfrak c$ are nonzero, that $\gamma_s$ is a root, and that $e(F_s),Y_s\in\mathfrak g_{\gamma_s}$. Given $m_s\in\mathbb N$, put
$$
J=\sum_s U(\mathfrak a)\iota_{\mathfrak a}(F_s)^{m_s+1},\qquad
K=\sum_s U(\mathfrak c)\iota_{\mathfrak c}(Y_s)^{m_s+1},
$$
where $\iota_{\mathfrak a}$ and $\iota_{\mathfrak c}$ are the canonical enveloping-algebra maps. The induced algebra isomorphism $U(e)$ gives a complex linear equivalence $Q:U(\mathfrak a)/J\to U(\mathfrak c)/K$ satisfying
$$
Q(u+J)=U(e)(u)+K,\qquad Q(ax)=U(e)(a)Q(x).
$$

**Proof.** Every root space is one-dimensional, and $e(F_s)\neq0$. Hence $e(F_s)=c_sY_s$ for some $c_s\in\mathbb C^\times$. The enveloping-algebra isomorphism takes $\iota_{\mathfrak a}(F_s)^{m_s+1}$ to $c_s^{m_s+1}\iota_{\mathfrak c}(Y_s)^{m_s+1}$. The preceding proposition applies, since $c_s^{m_s+1}\neq0$. $\square$

**Corollary.** Let $\mu\in\mathbb N^r$ be decreasing, set $m_j=\mu_j-\mu_{j+1}$ for $j<r$ and $m_r=\mu_r$, and choose the nonzero vectors $F_j\in\mathfrak g_{-\alpha_j}$ used in the finite quotient $\mathcal V_\mu$ above. Let $\iota_-:\mathfrak n^-\to U(\mathfrak n^-)$ be the canonical map and put
$$
J_\mu^-=\sum_{j=1}^r U(\mathfrak n^-)\iota_-(F_j)^{m_j+1}.
$$
There is a complex linear equivalence
$$
U(\mathfrak n^-)/J_\mu^-\longrightarrow\mathcal V_\mu,
\qquad u+J_\mu^-\longmapsto uv_{\lambda_\mu}+N,
$$
which respects the $U(\mathfrak n^-)$-action, where $N=\sum_jU(\mathfrak g)F_j^{m_j+1}v_{\lambda_\mu}$.

**Proof.** The preceding lemma makes every generating subspace $\mathbb C F_j^{m_j+1}v_{\lambda_\mu}$ Borel-stable. The natural Poincaré--Birkhoff--Witt equivalence takes $\iota_-(F_j)^{m_j+1}$ to $F_j^{m_j+1}v_{\lambda_\mu}$. The earlier relation-quotient theorem therefore gives the displayed equivalence and its compatibility with the root-algebra action. $\square$

**Definition.** For $X\in\mathfrak g=\mathfrak{sp}_{2r}(\mathbb C)$, put $\vartheta(X)=-X^{\mathsf T}$.

**Proposition.** The map $\vartheta$ is a complex Lie algebra automorphism with $\vartheta^2=1$. It satisfies $\vartheta(H)=-H$ for every $H\in\mathfrak h$, carries $\mathfrak g_\gamma$ onto $\mathfrak g_{-\gamma}$ for every root $\gamma$, and restricts to a Lie algebra equivalence $\mathfrak n\cong\mathfrak n^-$.

**Proof.** The established real symplectic negative-transpose involution and its complexification give the stated complex automorphism. Transposition gives $\vartheta^2=1$ and $\vartheta(H)=-H$ on diagonal matrices. If $X\in\mathfrak g_\gamma$ and $H\in\mathfrak h$, then
$$
-[H,\vartheta(X)]=[\vartheta(H),\vartheta(X)]
=\vartheta([H,X])=\gamma(H)\vartheta(X).
$$
Thus $\vartheta(X)\in\mathfrak g_{-\gamma}$. Applying the involution again gives equality of the root-space images. Summing over the positive roots gives the asserted equivalence of the opposite root subalgebras. $\square$

**Corollary.** Write $Y_j=X_j$ for $j<r$ and $Y_r=Z$. For every $j$, choose a nonzero $F_j\in\mathfrak g_{-\alpha_j}$ and an integer $m_j\geq0$. Put
$$
I_m^-=\sum_{j=1}^r U(\mathfrak n^-)\iota_-(F_j)^{m_j+1},\qquad
I_m^+=\sum_{j=1}^r U(\mathfrak n)\iota(Y_j)^{m_j+1}.
$$
The restriction $e=\vartheta|_{\mathfrak n^-}$ induces a complex linear equivalence
$$
q:U(\mathfrak n^-)/I_m^-\longrightarrow U(\mathfrak n)/I_m^+,
\qquad q(u+I_m^-)=U(e)(u)+I_m^+,
$$
with $q(ax)=U(e)(a)q(x)$ for every $a\in U(\mathfrak n^-)$ and every $x\in U(\mathfrak n^-)/I_m^-$. If $\mu\in\mathbb N^r$ is decreasing and $\lambda_\mu(\alpha_j^\vee)=m_j$, then $I_m^+=J_\mu$, so the target is the original quotient $Q_\mu$.

**Proof.** The preceding proposition places $e(F_j)$ in $\mathfrak g_{\alpha_j}$. Both $e(F_j)$ and $Y_j$ are nonzero. Apply the earlier root-space proportionality corollary with these two families and the prescribed exponents. The proved coroot evaluations give $m_j=\mu_j-\mu_{j+1}$ for $j<r$ and $m_r=\mu_r$. Reindexing the same simple roots therefore identifies $I_m^+$ with $J_\mu$. Composing with the equivalence between quotients by equal submodules gives the stated comparison with $Q_\mu$. $\square$

**Theorem.** Let $\chi\in\mathfrak h^*$ and let $N$ be any $U(\mathfrak g)$-submodule of $M(\chi)$. Write $\overline v$ for the image of $v_\chi$ in $M(\chi)/N$. Then
$$
\{x\in M(\chi)/N:H_0x=\chi(H_0)x\}=\mathbb C\overline v.
$$

**Proof.** The Poincaré--Birkhoff--Witt theorem expresses the quotient as the span of negative-root words applied to $\overline v$. The empty word is $\overline v$. A nonempty word has $H_0$-eigenvalue $\chi(H_0)+\sum_k\gamma_k(H_0)$, where every $\gamma_k$ is a negative root, so its real part is strictly smaller than $\operatorname{Re}\chi(H_0)$. Eigenspaces for distinct eigenvalues are independent. Consequently the $\chi(H_0)$-eigenspace is spanned by the empty word. This proves the equality. $\square$

**Theorem.** In the notation of the preceding theorem, every element of the center $Z(U(\mathfrak g))$ acts on $M(\chi)/N$ by a scalar. If $\overline v\neq0$, there exists a unique complex algebra homomorphism
$$
\psi:Z(U(\mathfrak g))\longrightarrow\mathbb C
$$
such that $zx=\psi(z)x$ for every $z\in Z(U(\mathfrak g))$ and every $x\in M(\chi)/N$.

**Proof.** A central element $z$ commutes with $H_0$, so $z\overline v$ lies in the preceding highest-weight line. Write $z\overline v=c_z\overline v$. Since $\overline v$ generates the quotient under $U(\mathfrak g)$ and $z$ commutes with this algebra, $z$ acts by $c_z$ everywhere. If $\overline v\neq0$, each $c_z$ is unique. Additivity, multiplicativity and compatibility with complex scalars follow by applying the corresponding operators to $\overline v$. Thus $z\mapsto c_z$ is the required unique complex algebra homomorphism. $\square$

**Lemma.** For every $\chi\in\mathfrak h^*$, there exists a complex linear functional $\ell:M(\chi)\to\mathbb C$ such that
$$
\ell(v_\chi)=1,\qquad \ell(Hx)=\chi(H)\ell(x),\qquad \ell(Xx)=0
\quad(H\in\mathfrak h,\ X\in\mathfrak n^-,\ x\in M(\chi)),
$$
where $\mathfrak n^-=\sum_{\gamma\in-\Phi^+}\mathfrak g_\gamma$.

**Proof.** Choose a basis of $\mathfrak n^-$ consisting of root vectors and the corresponding Poincaré--Birkhoff--Witt basis of $M(\chi)$. Define $\ell$ to be the coefficient of the empty word. Each basis word is a Cartan eigenvector, which gives the Cartan relation. A negative-root vector applied to any basis word has $H_0$-eigenvalue with real part strictly smaller than $\operatorname{Re}\chi(H_0)$. The Cartan relation at $H_0$ therefore forces its coefficient under $\ell$ to vanish. Linearity gives the assertion for all $X$ and $x$. $\square$

**Definition.** Let $p:Z(U(\mathfrak g))\to U(\mathfrak h)$ be the Harish--Chandra projection characterized by
$$
z-p(z)\in\mathfrak n^-U(\mathfrak g)\qquad(z\in Z(U(\mathfrak g))),
$$
where $U(\mathfrak h)$ is identified with its canonical image in $U(\mathfrak g)$. For $\chi\in\mathfrak h^*$, let $\operatorname{ev}_\chi:U(\mathfrak h)\to\mathbb C$ be the complex algebra homomorphism extending $\chi$.

**Theorem.** Every central element $z$ acts on every quotient of $M(\chi)$ by the scalar $\operatorname{ev}_\chi(p(z))$. More generally, let $V$ be a $U(\mathfrak g)$-module and let $v\in V$ satisfy $Hv=\chi(H)v$ for every $H\in\mathfrak h$ and $Xv=0$ for every $X\in\mathfrak n$. Then
$$
zv=\operatorname{ev}_\chi(p(z))v\qquad(z\in Z(U(\mathfrak g))).
$$
If $v\neq0$ and the center acts on $V$ through a character $\zeta:Z(U(\mathfrak g))\to\mathbb C$, then $\operatorname{ev}_\chi\circ p=\zeta$.

**Proof.** The preceding scalar-action theorem gives $zv_\chi=c_zv_\chi$. Applying the preceding functional to the defining congruence for $p$ gives
$$
c_z=\ell(zv_\chi)=\ell(p(z)v_\chi)=\operatorname{ev}_\chi(p(z)).
$$
This equality descends to every quotient of $M(\chi)$. The universal property of induction gives a $U(\mathfrak g)$-linear map $M(\chi)\to V$ taking $v_\chi$ to $v$. Passing to the quotient by its kernel and applying the induced map proves the formula on $v$. If $v\neq0$, comparison with $zv=\zeta(z)v$ gives equality of the two scalars for every $z$. $\square$

**Theorem.** Suppose that the center acts on a $U(\mathfrak g)$-module $V$ through one character. Let $v,w\in V$ be nonzero vectors annihilated by $\mathfrak n$, with Cartan weights $\chi,\psi\in\mathfrak h^*$, respectively. Put $\rho_-=-\tfrac12\sum_{\gamma\in\Phi^+}\gamma$. Then there exists an element $s$ of the Weyl group of $\Phi$ such that
$$
\chi-\rho_-=s(\psi-\rho_-).
$$

**Proof.** The preceding theorem identifies both $\operatorname{ev}_\chi\circ p$ and $\operatorname{ev}_\psi\circ p$ with the central character of $V$. Apply the established Harish--Chandra separation theorem for the positive-root subalgebra defined by $-H_0$. Its half-sum is $\rho_-$, because root negation bijects $\Phi^+$ with the roots positive on $-H_0$. Equality of the two evaluations therefore gives the displayed shifted Weyl-orbit relation. $\square$

**Corollary.** Let the center act on a $U(\mathfrak g)$-module $V$ through one character. Suppose that $v,w\in V$ are nonzero, are annihilated by $\mathfrak n$, and have Cartan weights $\lambda_\mu,\lambda_\nu$, respectively, where $\mu,\nu\in\mathbb N^r$ are decreasing. Then $\mu=\nu$. If $V$ is finite-dimensional, every nonzero Cartan eigenvector annihilated by $\mathfrak n$ has weight $\lambda_\mu$.

**Proof.** Each displayed Cartan weight extends to the nonnegative-root subalgebra by zero on $\mathfrak n$, so both vectors satisfy the Borel eigenvector hypotheses of the evaluation theorem. Negation of the root indices identifies the half-sum for $-H_0$ with $-\rho$. The preceding theorem therefore gives $\lambda_\mu+\rho=s(\lambda_\nu+\rho)$ for some $s\in W$. The proved uniqueness of a dominant shifted Weyl weight gives $\mu=\nu$. In finite dimension, the earlier dominance theorem writes every highest weight as such a dominant integral row, giving the final assertion. $\square$

**Definition.** In the following lemma, a highest vector of weight $\psi\in\mathfrak h^*$ means a nonzero vector $x$ satisfying $Yx=\psi(Y)x$ for every $Y\in\mathfrak h$ and $Xx=0$ for every $X\in\mathfrak n$.

**Lemma.** Let $V$ be a finite-dimensional $U(\mathfrak g)$-module, let $\chi\in\mathfrak h^*$, and let $v\in V$ be nonzero. Suppose that $V=U(\mathfrak g)v$, that the $\chi(H_0)$-eigenspace of $H_0$ is $\mathbb Cv$, and that every highest vector in $V$ has weight $\chi$. Then $V$ is irreducible.

**Proof.** Let $L\subseteq V$ be a nonzero submodule. The finite-dimensional highest-vector existence theorem supplies a highest vector $u\in L$. Its weight is $\chi$ by hypothesis, so $u=cv$ for some $c\in\mathbb C$. Since $u\neq0$, one has $c\neq0$, and therefore $v\in L$. The equality $V=U(\mathfrak g)v$ gives $L=V$. Thus every submodule is zero or equal to $V$, proving irreducibility. $\square$

**Theorem.** Let $\mu\in\mathbb N^r$ be decreasing, and let $N$ be a $U(\mathfrak g)$-submodule of $M(\lambda_\mu)$. If $M(\lambda_\mu)/N$ is finite-dimensional and the image $\overline v$ of $v_{\lambda_\mu}$ is nonzero, then $M(\lambda_\mu)/N$ is irreducible. In particular, the finite quotient $\mathcal V_\mu$ constructed above is irreducible.

**Proof.** The vector $\overline v$ generates the quotient and has weight $\lambda_\mu$. The earlier highest-line theorem identifies its $\lambda_\mu(H_0)$-eigenspace with $\mathbb C\overline v$. The center acts through one character. By the preceding highest-weight comparison, every highest vector in the finite quotient has weight $\lambda_\mu$. The irreducibility criterion therefore applies. The constructed quotient $\mathcal V_\mu$ satisfies both hypotheses by the earlier dominant Verma-quotient theorem. $\square$

**Proposition.** There exists a unique $U$-linear map $f:Q_\mu\to V$ satisfying $f(1+J_\mu)=v_i^\epsilon$ if and only if $\mu+\nu_i^\epsilon$ is dominant. Every such map is nonzero. In particular, a dominant lowering of an original row at content greater than one gives such a nonzero map for $\epsilon=-$. Moreover, for every left $U$-module $N$ and every surjective $U$-linear map $q:Q_\mu\to N$, the vector $q(1+J_\mu)$ generates $N$ as a $\mathfrak n$-module.

**Proof.** The $U$-linear map $a\mapsto av_i^\epsilon$ factors through $Q_\mu$ exactly when every displayed generator of $J_\mu$ annihilates $v_i^\epsilon$. The root-power criterion identifies this condition with dominance of $\mu+\nu_i^\epsilon$. Conversely, any $U$-linear map with the prescribed image of $1+J_\mu$ forces those annihilation relations. Such a map necessarily satisfies $f(a+J_\mu)=av_i^\epsilon$ for every $a\in U$, proving uniqueness. Nonvanishing follows because the prescribed image is a nonzero basis vector. The terminal-wall lemma gives nonnegativity of a dominant lowering above content one, so the same equivalence gives the required map. Finally, $1+J_\mu$ generates $Q_\mu$ over $U$, and its image generates every quotient $N$. Since $U$ is generated as an algebra by $\mathfrak n$, this image also generates $N$ as a $\mathfrak n$-module. $\square$

**Proposition.** Let $k$ be a field, let $\mathfrak l$ be a Lie algebra over $k$, and let $W$ be a finite-dimensional irreducible $\mathfrak l$-module. The contragredient module $W^*=\operatorname{Hom}_k(W,k)$, with action $(X\varphi)(w)=-\varphi(Xw)$, is irreducible.

**Proof.** For a submodule $A\subseteq W$, define $A^\perp=\{\varphi\in W^*: \varphi(A)=0\}$. For a submodule $B\subseteq W^*$, define $B^\perp=\{w\in W: \varphi(w)=0\text{ for every }\varphi\in B\}$. The contragredient identity shows that both annihilators are submodules. Finite-dimensional annihilator duality gives $(A^\perp)^\perp=A$ and $(B^\perp)^\perp=B$. Thus annihilators give mutually inverse order-reversing correspondences between the two submodule lattices. Since $W$ has precisely the two submodules $0$ and $W$, its dual has precisely the two submodules $0$ and $W^*$. $\square$

**Proposition.** Let $k$ be a field, let $A$ be an associative $k$-algebra with identity, and let $W$ be a finite-dimensional $k$-vector space. Suppose that $Q$ and $W^*$ are left $A$-modules whose scalar actions extend their $k$-vector-space structures. If $E:Q\to W$ is a $k$-linear isomorphism, then every surjective $A$-linear map $f:Q\to W^*$ is an $A$-linear isomorphism.

**Proof.** The isomorphism $E$ gives $\dim_k Q=\dim_k W=\dim_k W^*$. Surjectivity of $f$ and the dimension formula imply that $\ker f=0$. Thus $f$ is bijective, and its inverse is $A$-linear. $\square$

**Definition.** A lowest vector of weight $-\chi$ in a complex $\mathfrak g$-module $W$ is a nonzero vector $w\in W$ satisfying $Hw=-\chi(H)w$ for every $H\in\mathfrak h$ and $Xw=0$ for every $X\in\mathfrak n^-$.

**Proposition.** Let $W$ be a finite-dimensional complex $\mathfrak g$-module, and let $w\in W$ be a lowest vector of weight $-\chi$. If $\alpha\in\Phi^+$ and $\chi(\alpha^\vee)=m\in\mathbb N$, then
$$
X^{m+1}w=0\qquad(X\in\mathfrak g_\alpha).
$$
If $W$ is irreducible, then $U(\mathfrak n)w=W$.

**Proof.** Choose an $\mathfrak{sl}_2$-triple $(\alpha^\vee,E,F)$ with $E\in\mathfrak g_\alpha$ and $F\in\mathfrak g_{-\alpha}$. The opposite triple $(-\alpha^\vee,F,E)$ has primitive vector $w$ of eigenvalue $m$. The finite-dimensional $\mathfrak{sl}_2$ root-string theorem gives $E^{m+1}w=0$. Since $\mathfrak g_\alpha$ is one-dimensional and $E\neq0$, the same equality holds for every $X\in\mathfrak g_\alpha$. For the final assertion, the opposite Borel subalgebra preserves $\mathbb Cw$. The complementary-subalgebra generation theorem applied to $\mathfrak n$ and that Borel therefore gives $U(\mathfrak n)w=W$. $\square$

**Corollary.** Let $\mu\in\mathbb N^r$ be decreasing, and let $W$ be a finite-dimensional complex $\mathfrak g$-module with a lowest vector $w$ of weight $-\lambda_\mu$. If $U(\mathfrak n)w=W$, then there is a surjective $U(\mathfrak n)$-linear map
$$
f:Q_\mu\longrightarrow W,\qquad f(1+J_\mu)=w.
$$

**Proof.** The simple-coroot evaluations are $\mu_j-\mu_{j+1}$ for $j<r$ and $\mu_r$ for $j=r$. The preceding root-string bound therefore makes every defining generator of $J_\mu$ annihilate $w$. Thus $u\mapsto uw$ descends to $Q_\mu$. Its image contains $w$ and is a $U(\mathfrak n)$-submodule, so the cyclicity hypothesis gives surjectivity. $\square$

**Theorem.** The finite irreducible quotient $\mathcal V_\mu=M(\lambda_\mu)/N$ admits a functional $\ell\in\mathcal V_\mu^*$ such that
$$
\ell(\overline v_{\lambda_\mu})=1,\qquad
\ell(Hx)=\lambda_\mu(H)\ell(x),\qquad
\ell(Xx)=0
\quad(H\in\mathfrak h,\ X\in\mathfrak n^-,\ x\in\mathcal V_\mu).
$$
Under the contragredient action, $\ell$ is a lowest vector of weight $-\lambda_\mu$, and $U(\mathfrak n)\ell=\mathcal V_\mu^*$.

**Proof.** Let $\ell_0$ be the previously constructed highest-coefficient functional on $M(\lambda_\mu)$. It has value one on the highest vector, the stated Cartan covariance, and vanishes after every negative-root action. In particular, it vanishes on each $F_j^{m_j+1}v_{\lambda_\mu}$. Its kernel is preserved by $U(\mathfrak n^-)$: preservation by each canonical Lie generator follows from negative-root annihilation, and preservation by the enveloping algebra follows from its generation by those Lie generators and scalars. The proved Borel-stable-line comparison expresses $N$ as the complex span of the $U(\mathfrak n^-)$-translates of these relation vectors. Hence $N\subseteq\ker\ell_0$. The induced functional $\ell$ on the quotient has the displayed properties. The contragredient identity makes $\ell$ a lowest vector of weight $-\lambda_\mu$, and its value one proves nonvanishing. The dual is irreducible by annihilator duality, so the preceding proposition gives the final equality. $\square$

**Definition.** For the next proposition, let $\mathfrak g$ be a complex Lie algebra and let $M,E$ be complex $\mathfrak g$-modules, with $M$ finite-dimensional. Give $M^*$ its contragredient action $(X\varphi)(m)=-\varphi(Xm)$. On $\operatorname{Hom}_{\mathbb C}(M^*,E)$ use the action $(Xf)(\varphi)=Xf(\varphi)-f(X\varphi)$. The tensor action on $M\otimes E$ is $X(m\otimes e)=Xm\otimes e+m\otimes Xe$.

**Proposition.** Let $\mathfrak h,\mathfrak n\subseteq\mathfrak g$ be complex Lie subalgebras with $[\mathfrak h,\mathfrak n]\subseteq\mathfrak n$. Suppose that $\varphi_0\in M^*$ generates $M^*$ as a $\mathfrak n$-module. Let $\kappa,\nu\in\mathfrak h^*$, and let $f:M^*\to E$ be a complex linear map such that $f(\varphi_0)\neq0$ and
$$
f(X\varphi)=Xf(\varphi)\quad(X\in\mathfrak n,\ \varphi\in M^*),\qquad
H\varphi_0=\kappa(H)\varphi_0,\quad Hf(\varphi_0)=\nu(H)f(\varphi_0)\quad(H\in\mathfrak h).
$$
Then there exists a nonzero $t\in M\otimes E$ such that $Xt=0$ for every $X\in\mathfrak n$ and $Ht=(\nu-\kappa)(H)t$ for every $H\in\mathfrak h$.

**Proof.** The map
$$
\Psi:M\otimes E\longrightarrow\operatorname{Hom}_{\mathbb C}(M^*,E),\qquad
\Psi(m\otimes e)(\varphi)=\varphi(m)e,
$$
is a Lie-module isomorphism because $M$ is finite-dimensional. The stated actions verify its equivariance on pure tensors. The covariance of $f$ gives $Xf=0$ for every $X\in\mathfrak n$. For $H\in\mathfrak h$, put $q_H=Hf-(\nu-\kappa)(H)f$. The normalizer condition and the Jacobi identity imply $Xq_H=0$ for every $X\in\mathfrak n$. The two weight identities give $q_H(\varphi_0)=0$. Hence the kernel of $q_H$ is a $\mathfrak n$-submodule containing the generating vector $\varphi_0$, and therefore $q_H=0$. Thus $f$ has weight $\nu-\kappa$. Its inverse image under $\Psi$ is nonzero and has the required properties. $\square$

**Proposition.** Let $A,B$ be irreducible complex $\mathfrak g$-modules, where $\mathfrak g=\mathfrak{sp}_{2r}(\mathbb C)$. Suppose that $a\in A$ and $b\in B$ are highest vectors of the same weight $\chi\in\mathfrak h^*$. Then there exists a $\mathfrak g$-module isomorphism $e:A\to B$ with $e(a)=b$.

**Proof.** Use the established uniqueness theorem for irreducible highest-weight modules with complementary subalgebras $\mathfrak n^-$ and $\mathfrak b$. The negative-root spaces are eigenspaces of $\operatorname{ad}H_0$ with strictly negative real eigenvalues. Every element of $\mathfrak b$ has the form $Y+X$, with $Y\in\mathfrak h$ and $X\in\mathfrak n$, and acts on both specified vectors by the scalar $\chi(Y)$. Thus the hypotheses of that theorem hold, giving the required isomorphism and normalization. $\square$

**Theorem.** Let $\mu\in\mathbb N^r$ be decreasing. Let $Q_\mu=U(\mathfrak n)/J_\mu$ be the original positive-root quotient, and let $\mathcal V_\mu=M(\lambda_\mu)/N$ be the finite root-power quotient constructed above. There exists a $U(\mathfrak n)$-module isomorphism
$$
e:Q_\mu\longrightarrow\mathcal V_\mu^*,\qquad e(1+J_\mu)=\ell,
$$
where $\ell(\overline v_{\lambda_\mu})=1$, $H\ell=-\lambda_\mu(H)\ell$ for every $H\in\mathfrak h$, and $X\ell=0$ for every $X\in\mathfrak n^-$.

**Proof.** The preceding coefficient theorem supplies the normalized lowest vector $\ell$, which generates $\mathcal V_\mu^*$ over $U(\mathfrak n)$. The lowest-vector quotient theorem gives a surjection $f:Q_\mu\to\mathcal V_\mu^*$ taking $1+J_\mu$ to $\ell$. The opposite-root quotient equivalence, the coroot exponent identities and the negative-root presentation give a complex linear isomorphism $Q_\mu\cong\mathcal V_\mu$. Hence
$$
\dim_{\mathbb C}Q_\mu=\dim_{\mathbb C}\mathcal V_\mu
=\dim_{\mathbb C}\mathcal V_\mu^*.
$$
The proved finite-dimensional surjection criterion makes $f$ an isomorphism. Its prescribed value on $1+J_\mu$ gives the normalization. $\square$

**Theorem.** Let $E=\mathbb C^{2r}$ be the defining symplectic module, with signed weights $\nu_i^\epsilon=\epsilon e_i$, where $1\leq i\leq r$ and $\epsilon\in\{1,-1\}$. Let $\mu\in\mathbb N^r$ be decreasing. Suppose that $M$ is a finite-dimensional complex $\mathfrak g$-module and that $e:Q_\mu\to M^*$ is a $U(\mathfrak n)$-module isomorphism such that $\ell=e(1+J_\mu)$ has Cartan weight $-\lambda_\mu$. If $\mu+\nu_i^\epsilon$ is dominant, then $M\otimes E$ contains a highest vector of weight $\lambda_\mu+\nu_i^\epsilon$. In particular, this conclusion holds for $M=\mathcal V_\mu$.

**Proof.** The defining root-power criterion supplies a $U(\mathfrak n)$-linear map $a:Q_\mu\to E$ taking $1+J_\mu$ to the nonzero basis vector $v_i^\epsilon$ of weight $\nu_i^\epsilon$. Thus $f=a\circ e^{-1}:M^*\to E$ is $\mathfrak n$-equivariant and satisfies $f(\ell)=v_i^\epsilon$. The vector $\ell$ generates $M^*$ over $\mathfrak n$, and $[\mathfrak h,\mathfrak n]\subseteq\mathfrak n$. Apply the preceding tensor-dual proposition with $\kappa=-\lambda_\mu$ and $\nu=\nu_i^\epsilon$. It gives a nonzero highest tensor of weight $\nu_i^\epsilon-(-\lambda_\mu)=\lambda_\mu+\nu_i^\epsilon$. The normalized isomorphism of the preceding theorem gives the final assertion. $\square$

**Proposition.** Let $M$ be a finite-dimensional complex $\mathfrak{sp}_{2r}(\mathbb C)$-module. If $v\in M$ is a highest vector of weight $\chi\in\mathfrak h^*$, then the submodule $U(\mathfrak g)v$ is irreducible.

**Proof.** Put $S=U(\mathfrak g)v$. The finite-dimensional dominance theorem gives a decreasing row $\mu\in\mathbb N^r$ such that $\chi=\lambda_\mu$. The Borel subalgebra preserves $\mathbb Cv$ with character $\lambda_\mu$ on $\mathfrak h$ and zero on $\mathfrak n$. The universal property of $M(\lambda_\mu)$ therefore gives a surjective $U(\mathfrak g)$-linear map $F:M(\lambda_\mu)\to S$ taking the inducing generator to $v$. Hence $S\cong M(\lambda_\mu)/\ker F$. This quotient is finite-dimensional and its highest vector is nonzero. The proved irreducibility theorem for finite symplectic Verma quotients applies, proving the assertion. $\square$

**Theorem.** Let $M$ be a finite-dimensional irreducible complex $\mathfrak{sp}_{2r}(\mathbb C)$-module with highest weight $\lambda_\mu$, where $\mu\in\mathbb N^r$ is decreasing. Let $E=\mathbb C^{2r}$ be the defining module. For every $1\leq i\leq r$ and $\epsilon\in\{1,-1\}$ such that $\mu+\epsilon e_i$ is dominant, the tensor product $M\otimes E$ contains an irreducible submodule with highest weight $\lambda_\mu+\epsilon e_i$.

**Proof.** The constructed finite quotient $\mathcal V_\mu$ is irreducible and has highest weight $\lambda_\mu$. The highest-weight uniqueness theorem supplies an isomorphism $\mathcal V_\mu\to M$ taking the specified highest vectors to each other. Tensoring this isomorphism with the identity of $E$ preserves the Cartan weight, annihilation by $\mathfrak n$, and nonvanishing. The preceding tensor theorem for $\mathcal V_\mu$ thus gives a highest vector $t\in M\otimes E$ of weight $\lambda_\mu+\epsilon e_i$. The preceding proposition makes $U(\mathfrak g)t$ irreducible. $\square$

**Corollary.** Let $p\geq1$ and $q\geq0$, let $\alpha\in\mathbb N^p$ and $\beta\in\mathbb N^q$ be decreasing, and let $1\leq i\leq p$. Suppose that the row $\alpha-e_i$ is decreasing and that the content of the site $y_i=\alpha_i+2(p+1-i)$ in the original two-row site multiset is greater than one. If $M$ is a finite-dimensional irreducible complex $\mathfrak{sp}_{2p}(\mathbb C)$-module of highest weight $\lambda_\alpha$, then $M\otimes\mathbb C^{2p}$ contains an irreducible submodule of highest weight $\lambda_\alpha-e_i$.

**Proof.** The terminal-wall theorem gives nonnegativity of every entry of $\alpha-e_i$. The hypothesis that this row is decreasing therefore makes $\alpha-e_i$ dominant. Apply the preceding theorem with $\epsilon=-1$. $\square$

These results establish the stated Lie-algebra tensor occurrences. The comparison with the original compact group representations and the bottom-layer signature transfer remain necessary for Lemma 5.1. No assertion of tensor multiplicity or of the complete tensor decomposition is made here.

**Definition.** Let $K$ be a connected finite-dimensional real Lie group, let $\mathfrak k=\operatorname{Lie}(K)$, and let $\rho:K\to\operatorname{GL}_{\mathbb C}(M)$ be a smooth representation on a finite-dimensional complex vector space $M$. Write $d\rho_{\mathbb C}:\mathbb C\otimes_{\mathbb R}\mathfrak k\to\operatorname{End}_{\mathbb C}(M)$ for the complex-linear extension of the actual orbit differential. For a complex Lie algebra isomorphism $e:\mathbb C\otimes_{\mathbb R}\mathfrak k\to\mathfrak l$, give $M$ the $\mathfrak l$-action $Xv=d\rho_{\mathbb C}(e^{-1}X)v$.

**Theorem.** With the preceding notation, the assignments retaining the underlying complex subspace give mutually inverse order-preserving bijections between the $\mathfrak l$-submodules of $M$ and the $K$-subrepresentations of $\rho$. Irreducibility is preserved, both for $M$ and for every submodule.

**Proof.** A $K$-invariant complex subspace is finite-dimensional and closed. Differentiating its orbit maps shows that it is invariant under $d\rho$, hence under its complex-linear extension and the transported $\mathfrak l$-action. Conversely, a $\mathfrak l$-invariant subspace is preserved by every operator $d\rho(X)$ with $X\in\mathfrak k$. Its closedness and the exponential series imply invariance under $\exp(d\rho(X))=\rho(\exp X)$. The existing connected-generation theorem then gives invariance under all of $K$. Both assignments retain the same underlying subspace, so they are inverse and preserve inclusion. The subrepresentation and submodule lattices therefore have corresponding atoms, meaning nonzero elements with no strictly smaller nonzero element. Irreducibility of a submodule is equivalent to atomicity. For group representations, this equivalence follows from the existing correspondence with modules over the group algebra. Thus irreducibility is preserved as asserted. $\square$

**Theorem.** Let $K$ and $\rho$ be as above, suppose that $\rho$ is irreducible, and fix an isomorphism $e:\mathbb C\otimes_{\mathbb R}\mathfrak k\to\mathfrak{sp}_{2r}(\mathbb C)$, where $r\geq1$. Let $\eta:K\to\operatorname{GL}_{\mathbb C}(E)$ be smooth, where $E=\mathbb C^{2r}$, and suppose that
$$
d\eta_{\mathbb C}(e^{-1}X)w=Xw
\qquad\bigl(X\in\mathfrak{sp}_{2r}(\mathbb C),\ w\in E\bigr),
$$
with the usual defining matrix action on the right. If the transported differentiated action of $\rho$ has highest weight $\lambda_\mu$ for a decreasing $\mu\in\mathbb N^r$, then every dominant shift $\mu+\epsilon e_i$, with $1\leq i\leq r$ and $\epsilon\in\{1,-1\}$, occurs as the highest weight of the differentiated action on an irreducible $K$-subrepresentation of $\rho\otimes\eta$.

**Proof.** The preceding correspondence makes the differentiated action of $\rho$ irreducible. The symplectic tensor theorem supplies a nonzero highest tensor $t\in M\otimes E$ of weight $\lambda_\mu+\epsilon e_i$. The existing tensor-product differentiation formula gives
$$
d(\rho\otimes\eta)_{\mathbb C}(Z)(v\otimes w)
=d\rho_{\mathbb C}(Z)v\otimes w+v\otimes d\eta_{\mathbb C}(Z)w.
$$
The hypothesis on $d\eta_{\mathbb C}$ therefore identifies this actual differential with the tensor Lie action used to construct $t$. The vector $t$ remains a highest vector for the actual differentiated group representation. Its generated Lie submodule is irreducible by the finite symplectic highest-submodule theorem. Apply the preceding correspondence to obtain an irreducible $K$-subrepresentation with that underlying Lie submodule. This proves the required occurrence. $\square$

The last theorem retains the actual complexified Lie algebra identification and the defining differential identity as hypotheses. These identifications must still be proved for the original compact factors in Lemma 5.1, together with the noncompact tensor identification and bottom-layer signature comparison.

**Definition.** For $d\geq0$, let $K_d$ be the group of right-quaternionic-linear isometries of $\mathbb H^d$ with its standard Euclidean norm, and put $h(v,w)=\sum_{\ell=1}^d\overline{v_\ell}w_\ell$. Give $\mathbb H$ its complex vector-space structure by right multiplication through $\mathbb C=\mathbb R+\mathbb R\mathrm i\subseteq\mathbb H$. Define
$$
\chi(q_0+q_1\mathrm i+q_2\mathrm j+q_3\mathrm k)
=(q_0+q_1\mathrm i,\ q_2-q_3\mathrm i).
$$
For $v\in\mathbb H^d$, let $C_dv\in\mathbb C^{2d}$ consist of the first coordinates of $\chi(v_\ell)$ followed by the second coordinates. Put
$$
J_d=\begin{pmatrix}0&-I_d\\I_d&0\end{pmatrix}.
$$

**Lemma.** The maps $\chi:\mathbb H\to\mathbb C^2$ and $C_d:\mathbb H^d\to\mathbb C^{2d}$ are complex linear isomorphisms. For every $v,w\in\mathbb H^d$,
$$
\chi(h(v,w))=
\bigl(\overline{C_dv}^{\mathsf T}C_dw,
      -(C_dv)^{\mathsf T}J_dC_dw\bigr).
$$

**Proof.** The inverse of $\chi$ takes $(a,b)$ to $a+\mathrm j b$. Quaternion multiplication verifies $\chi(qz)=z\chi(q)$ for every $z\in\mathbb C$. Thus $\chi$ is complex linear and bijective, and applying it in each coordinate gives the assertion for $C_d$. Write $\chi(q)=(a,b)$ and $\chi(r)=(c,e)$. Direct multiplication gives
$$
\chi(\overline q r)=(\overline a c+\overline b e,\ ae-bc).
$$
Summing this identity over the $d$ coordinates gives the displayed Hermitian and symplectic formula. The same calculation applies when $d=0$, with empty sums. $\square$

**Theorem.** The defining action of the original quaternionic compact group gives a faithful homomorphism
$$
K_d\longrightarrow\operatorname{Sp}_{2d}(\mathbb C),\qquad
A\longmapsto M_A=C_dAC_d^{-1}.
$$
Its image is precisely $\operatorname U(2d)\cap\operatorname{Sp}_{2d}(\mathbb C)$. Consequently it gives an isomorphism of groups
$$
K_d\cong\operatorname U(2d)\cap\operatorname{Sp}_{2d}(\mathbb C)
$$
in every rank $d\geq0$.

**Proof.** The already proved quaternionic Hermitian invariance gives $h(Av,Aw)=h(v,w)$ for every $A\in K_d$. The preceding formula therefore yields
$$
M_A^*M_A=I_{2d},\qquad M_A^{\mathsf T}J_dM_A=J_d.
$$
Conjugation by $C_d$ preserves multiplication and is faithful, proving the first assertion and one inclusion of the image. Conversely, let $M$ satisfy the two displayed matrix identities, and put $A=C_d^{-1}MC_d$. The coordinate formula and injectivity of $\chi$ imply $h(Av,Aw)=h(v,w)$. Taking real parts with $v=w$ proves that $A$ is a real-linear isometry. The unitary identity makes $M$, and hence $A$, invertible. For $q\in\mathbb H$ and $v,w\in\mathbb H^d$, one has
$$
h(A(vq),Aw)=h(vq,w)=\overline q\,h(v,w)
=\overline q\,h(Av,Aw)=h((Av)q,Aw).
$$
Surjectivity of $A$ and nondegeneracy of $h$ give $A(vq)=(Av)q$. Hence $A\in K_d$, and its matrix is $M$. This proves the converse inclusion and the group isomorphism. $\square$

**Definition.** Let $\epsilon_1,\ldots,\epsilon_N\in\{1,-1\}$, and put
$$
D=\operatorname{diag}(\epsilon_1,\ldots,\epsilon_N),\qquad
H=\begin{pmatrix}D&0\\0&D\end{pmatrix},\qquad
S=\begin{pmatrix}I_N&0\\0&-I_N\end{pmatrix}.
$$
Use the signature-matrix group
$$
G_D=\{g\in\operatorname{Sp}_{2N}(\mathbb C):g^*Hg=H\},\qquad
L_D=\{g\in G_D:gS=Sg\},
$$
and write $\mathrm U(D)=\{A\in\operatorname{GL}_N(\mathbb C):A^*DA=D\}$. For $p$ positive signs and $q$ negative signs, this is the standard signature-matrix realization associated with $\operatorname{Sp}(p,q)$ and its Siegel Levi.

**Theorem.** There is an isomorphism of groups
$$
\mathrm U(D)\ \cong\ L_D,\qquad
A\longmapsto\begin{pmatrix}A&0\\0&(A^{-1})^{\mathsf T}\end{pmatrix}.
$$
Its inverse is the upper-left matrix block. In particular, the image is the full centralizer defining $L_D$.

**Proof.** Commutation with $S$ makes a matrix block diagonal. For an invertible symplectic block diagonal matrix, the symplectic equations identify the second block with the inverse transpose of the first. Thus every element of $L_D$ has the displayed form with $A\in\operatorname{GL}_N(\mathbb C)$. The upper-left part of $g^*Hg=H$ gives $A^*DA=D$. Conversely, suppose $A^*DA=D$. Since $D^2=I_N$, inverting this identity gives $A^{-1}D(A^*)^{-1}=D$. Transposition then gives
$$
\overline{A^{-1}}D(A^{-1})^{\mathsf T}=D,
$$
which is precisely the required lower-block Hermitian identity. The previously established symplectic Levi embedding therefore lies in $G_D$, and its block diagonal form commutes with $S$. The block formula preserves multiplication and determines $A$ uniquely, proving the assertion. $\square$

The theorem establishes the full Siegel Levi identification in the signature-matrix realization. The original algebraic Cartan pair and normalized inducing coefficients remain to be identified. The following two results establish the noncompact nilradical character and the positive-grading containment in these matrix coordinates.

**Definition.** Let $N=p+q$, $D=\operatorname{diag}(I_p,-I_q)$, and $H=\operatorname{diag}(D,D)$. For a symmetric matrix $B\in M_N(\mathbb C)$ and a rectangular matrix $X\in M_{p,q}(\mathbb C)$, put
$$
n(B)=\begin{pmatrix}0&B\\0&0\end{pmatrix},\qquad
b(X)=\begin{pmatrix}0&X\\X^{\mathsf T}&0\end{pmatrix},\qquad
\iota(X)=n(b(X)).
$$
Write $\mathfrak u=\{n(B):B^{\mathsf T}=B\}$ and
$$
\mathfrak u_{\mathrm{nc}}=\{Z\in\mathfrak u:HZH=-Z\}.
$$

**Theorem.** The map $\iota:M_{p,q}(\mathbb C)\to\mathfrak u_{\mathrm{nc}}$ is a complex linear isomorphism. Let $A\in M_p(\mathbb C)$, $B\in M_q(\mathbb C)$, and $C=\operatorname{diag}(A,B)$. Then
$$
[\operatorname{diag}(C,-C^{\mathsf T}),\iota(X)]
=\iota(AX+XB^{\mathsf T}),
$$
and the trace of this restricted adjoint action is
$$
q\operatorname{tr}A+p\operatorname{tr}B.
$$
If $A$ and $B$ are invertible, conjugation by $\operatorname{diag}(C,C^{-\mathsf T})$ acts by $X\mapsto AXB^{\mathsf T}$ and has determinant $(\det A)^q(\det B)^p$. Consequently, multiplication by the two symmetric-square determinant characters gives $(\det A\det B)^{N+1}$.

**Proof.** For a symmetric matrix $Y$, the equation $DYD=-Y$ forces the two diagonal blocks to vanish; symmetry identifies the lower-left block with the transpose of the upper-right block. Thus $Y=b(X)$ for a unique $X$, proving the isomorphism. The existing symplectic upper-block bracket and conjugation formulas give the two displayed actions. In the standard matrix basis, the matrix of $X\mapsto AXB^{\mathsf T}$ is the Kronecker product $A\otimes B$. Its determinant is $(\det A)^q(\det B)^p$. The infinitesimal action is the sum of the actions corresponding to $(A,I_q)$ and $(I_p,B)$, so its trace is $q\operatorname{tr}A+p\operatorname{tr}B$. Finally, apply the previously established common determinant-character identity to the two symmetric-square factors. $\square$

**Definition.** In $\mathfrak{sp}_{2N}(\mathbb C)$, let $\mathfrak q_{\mathrm S}$ be the Lie subalgebra consisting of matrices whose lower-left $N\times N$ block vanishes. For $a\in\mathbb R^N$, put $H(a)=\operatorname{diag}(a_1,\ldots,a_N,-a_1,\ldots,-a_N)$.

**Proposition.** Suppose $a_i>0$ for every $i$. For every real $c\geq0$, the $c$-eigenspace of $\operatorname{ad}H(a)$ is contained in $\mathfrak q_{\mathrm S}$.

**Proof.** Suppose $[H(a),X]=cX$. At the lower-left entry indexed by $(i,j)$, this equation gives
$$
-(a_i+a_j+c)X_{N+i,j}=0.
$$
The coefficient $a_i+a_j+c$ is positive, so every lower-left entry vanishes. Hence $X\in\mathfrak q_{\mathrm S}$. $\square$

The following results construct the signature real Lie algebra and its Cartan involution. Identification of the original rational compact action, positive content grading, normalized inducing coefficients and compact tensor occurrences remains necessary for the application of Theorem 2.3.

**Definition.** Let $\epsilon_i\in\{1,-1\}$ for $1\leq i\leq N$, and put $D=\operatorname{diag}(\epsilon_1,\ldots,\epsilon_N)$ and $H=\operatorname{diag}(D,D)$. Define the real Lie algebra
$$
\mathfrak g_\epsilon
=\{X\in\mathfrak{sp}_{2N}(\mathbb C):X^*H+HX=0\}.
$$
On $\mathfrak{sp}_{2N}(\mathbb C)$ put $\sigma(X)=-HX^*H$. Let $c$ denote the conjugate-linear involution of $\mathbb C\otimes_{\mathbb R}\mathfrak g_\epsilon$ defined by $c(z\otimes X)=\overline z\otimes X$.

**Theorem.** The map
$$
\Phi:\mathbb C\otimes_{\mathbb R}\mathfrak g_\epsilon
\longrightarrow\mathfrak{sp}_{2N}(\mathbb C),\qquad
\Phi(z\otimes X)=zX,
$$
is a complex Lie algebra isomorphism. For every $w\in\mathbb C\otimes_{\mathbb R}\mathfrak g_\epsilon$,
$$
\Phi(cw)=-H\Phi(w)^*H.
$$

**Proof.** The matrix $H$ is symmetric and Hermitian, satisfies $H^2=I$, and commutes with the standard symplectic matrix. Conjugate transpose preserves the complex symplectic Lie algebra, so $X\mapsto-HX^*H$ also preserves that algebra. The established unitary real-form results therefore restrict to the symplectic subalgebra. Explicitly,
$$
X_0=\frac{X+\sigma(X)}2,\qquad
X_1=\frac{X-\sigma(X)}{2\mathrm i}
$$
belong to $\mathfrak g_\epsilon$ and satisfy $X=X_0+\mathrm iX_1$, proving surjectivity. The inclusion of $\mathfrak g_\epsilon$ in the real unitary Lie algebra is injective, and scalar extension over $\mathbb R$ preserves injectivity. Composing that extended inclusion with the established unitary complexification proves injectivity of $\Phi$. The bracket identity follows from that same composition. The conjugation formula holds on pure tensors because $\sigma(X)=X$ for $X\in\mathfrak g_\epsilon$; additivity gives the general formula. $\square$

**Theorem.** The Lie algebra $\mathfrak g_\epsilon$ has zero center and nondegenerate Killing form. The map
$$
\theta:\mathfrak g_\epsilon\longrightarrow\mathfrak g_\epsilon,\qquad
\theta(X)=-X^*=HXH,
$$
is a Cartan involution. If $\theta_{\mathbb C}$ denotes its complex-linear extension, then
$$
\Phi(\theta_{\mathbb C}w)=H\Phi(w)H
\qquad
(w\in\mathbb C\otimes_{\mathbb R}\mathfrak g_\epsilon).
$$

**Proof.** Applying conjugate transpose to $-HX^*H=X$ gives $-X^*=HXH$. This identity shows that negative conjugate transpose preserves the real form. It is involutive and preserves the Lie bracket. An element central in $\mathfrak g_\epsilon$ commutes with its complex span, which is the full complex symplectic Lie algebra by the preceding theorem. The latter has zero center, so the real center is zero. Realification gives a faithful real matrix representation in which $\theta$ acts by negative transpose. The established faithful-matrix positivity theorem makes the twisted Killing form positive definite on the derived ideal and identifies the radical with the center. The vanishing of the center therefore gives a nondegenerate Killing form; the established derived Cartan criterion now proves that $\theta$ is a Cartan involution. Finally, the displayed identity with $\Phi$ holds on pure tensors by $\theta(X)=HXH$ and extends by complex linearity. $\square$

These results establish the real Lie algebra and Cartan-involution portion of the required comparison. The following construction supplies a real coordinate Hopf algebra and a rational symplectic defining representation. Its full comparison with the original quaternionic compact group remains necessary.

**Lemma.** Let $n\in\mathbb N$, let $S$ be a commutative complex algebra, let $F\in M_n(S)$, and put
$$
P=\begin{pmatrix}I_n&-\frac{\mathrm i}{2}I_n\\-\mathrm i I_n&\frac12 I_n\end{pmatrix}.
$$
Then
$$
P^{-1}\begin{pmatrix}F&0\\0&-F\end{pmatrix}P
=\begin{pmatrix}0&-\frac{\mathrm i}{2}F\\2\mathrm iF&0\end{pmatrix}.
$$
For $A\in\operatorname{GL}_n(S)$, put $X(A)=P\operatorname{diag}(A,A^{-\mathsf T})P^{-1}$. If $X(A)\operatorname{diag}(F,-F)X(A)^{\mathsf T}=\operatorname{diag}(F,-F)$, then $AFA^{\mathsf T}=F$.

**Proof.** The displayed change-of-coordinates formula follows by block multiplication. The previously established inverse compact construction gives $X(A)^{\mathsf T}X(A)=I$. Multiplying the preservation equation on the right by $X(A)$ therefore shows that $X(A)$ commutes with $\operatorname{diag}(F,-F)$. Apply the displayed change of coordinates to this commutation identity. Its upper-right block is
$$
-\frac{\mathrm i}{2}AF=-\frac{\mathrm i}{2}FA^{-\mathsf T}.
$$
Cancel the nonzero complex scalar and multiply on the right by $A^{\mathsf T}$. This gives the required identity. $\square$

**Definition.** For $r\in\mathbb N$, put $n=2r$ and
$$
J_m=\begin{pmatrix}0&-I_m\\I_m&0\end{pmatrix},\qquad
Q_r=\operatorname{diag}(J_r,-J_r).
$$
Let $K_r$ be the closed real algebraic subgroup of $\operatorname{GL}_{4r}$ defined by
$$
gTg^{\mathsf T}=T\qquad(T\in\{I_{4r},J_n,Q_r\}).
$$
Its real coordinate Hopf algebra $A_r$ is the quotient of $\mathcal O(\operatorname{GL}_{4r,\mathbb R})$ by the sum of the three bilinear-form stabilizer Hopf ideals. Write $B_r=\mathbb C\otimes_{\mathbb R}A_r$, and let $\mathcal G_r$ denote the universal matrix over $B_r$. Define $U_r$ to be the upper-left $n\times n$ block of $P^{-1}\mathcal G_rP$, with $P$ as in the preceding lemma.

**Theorem.** The restriction from the real coordinate algebra of $\mathrm U(2r)$ to $A_r$ is surjective. The matrix $U_r$ is invertible and satisfies
$$
U_rJ_rU_r^{\mathsf T}=J_r.
$$
There is a rational complex representation of $K_r$ on $\mathbb C^{2r}$ whose coefficient matrix is exactly $U_r$. Its action at every complex algebraic point is evaluation of that same matrix. Algebra homomorphisms out of $A_r$ are determined by the entries of its universal real matrix.

**Proof.** The defining Hopf ideal contains the two ideals presenting the existing real unitary coordinate algebra, so the restriction is the surjective map between the corresponding quotients. The existing unitary complexification constructs the invertible defining block and gives
$$
\mathcal G_r=P\operatorname{diag}(U_r,U_r^{-\mathsf T})P^{-1}.
$$
The third universal form equation and the preceding lemma, applied with $F=J_r$, imply $U_rJ_rU_r^{\mathsf T}=J_r$ over the whole coefficient algebra $B_r$. Compose the existing general-linear Hopf coordinate map with the actual restriction. Its comultiplication and counit identities construct the stated rational representation, and its defining coefficients give the asserted point action. Finally, two homomorphisms out of $A_r$ agreeing on the universal matrix agree after the surjective restriction from the unitary coordinate algebra. The established coefficient-determination theorem for that algebra makes the two homomorphisms equal. $\square$

**Proposition.** For every commutative real algebra $S$, evaluation of the universal matrix gives a bijection between real algebra homomorphisms $A_r\to S$ and matrices in $\operatorname{GL}_{4r}(S)$ preserving the three forms $I_{4r},J_{2r},Q_r$.

**Proof.** Every algebra homomorphism preserves the three universal form equations. Conversely, a matrix preserving those forms defines an evaluation homomorphism on the general-linear coordinate algebra. Preservation of the first two forms makes it factor through the existing unitary coordinate algebra. Preservation of $Q_r$ kills the additional form ideal, so the homomorphism factors through $A_r$. Its universal matrix evaluates to the prescribed matrix. The preceding coefficient-determination theorem proves uniqueness. $\square$

**Theorem.** The defining matrix $U_r$ induces an isomorphism of complex coordinate Hopf algebras
$$
\mathcal O(\operatorname{Sp}_{2r,\mathbb C})\ \xrightarrow{\ \sim\ }\ B_r.
$$
The isomorphism sends the universal symplectic matrix to $U_r$ and retains the complete general-linear coordinates, including the inverse determinant.

**Proof.** Since $U_rJ_rU_r^{\mathsf T}=J_r$, the universal property of the symplectic coordinate algebra gives a Hopf homomorphism $\varphi:\mathcal O(\operatorname{Sp}_{2r,\mathbb C})\to B_r$. Let $A$ be the universal symplectic matrix over its source. Both $AJ_rA^{\mathsf T}=J_r$ and $A^{\mathsf T}J_rA=J_r$ hold. Multiplication by the corresponding inverses gives
$$
AJ_r=J_rA^{-\mathsf T},\qquad A^{-\mathsf T}J_r=J_rA.
$$
By the preceding change-of-coordinates formula, these identities make $\operatorname{diag}(A,A^{-\mathsf T})$ commute with $P^{-1}Q_rP$. Hence $X(A)=P\operatorname{diag}(A,A^{-\mathsf T})P^{-1}$ commutes with $Q_r$. The existing inverse unitary construction makes $X(A)$ orthogonal and symplectic, so $X(A)Q_rX(A)^{\mathsf T}=Q_r$. The preceding proposition now gives a real algebra homomorphism $A_r\to\mathcal O(\operatorname{Sp}_{2r,\mathbb C})$; extending complex scalars gives a homomorphism $\psi:B_r\to\mathcal O(\operatorname{Sp}_{2r,\mathbb C})$.

The map $\psi\varphi$ fixes the universal symplectic matrix and is therefore the identity by the coefficient-determination theorem for the symplectic quotient. Conversely, $\varphi\psi$ fixes the full matrix $\mathcal G_r=P\operatorname{diag}(U_r,U_r^{-\mathsf T})P^{-1}$. Complex scalar extension of the coefficient-determination theorem for $A_r$ therefore makes $\varphi\psi$ the identity. Thus $\varphi$ is bijective. Its original Hopf structure gives the asserted Hopf isomorphism. $\square$

**Lemma.** For a complex matrix $U$, write
$$
R(U)=\begin{pmatrix}\operatorname{Re}U&-\operatorname{Im}U\\\operatorname{Im}U&\operatorname{Re}U\end{pmatrix}.
$$
If $U\in\operatorname U(2r)$, then
$$
P\operatorname{diag}(U,U^{-\mathsf T})P^{-1}=R(U).
$$
Consequently $R(U)$ preserves $I_{4r}$ and $J_{2r}$. If $U$ is also symplectic, then $R(U)$ preserves $Q_r$.

**Proof.** Unitarity gives $U^{-\mathsf T}=\overline U$. The established block formula for conjugation by $P$ identifies $P^{-1}R(U)P$ with $\operatorname{diag}(U,\overline U)$, proving the equality. The inverse unitary construction preserves the Euclidean and symplectic forms. When $U$ is symplectic, the extra-form identity proved in the preceding theorem gives preservation of $Q_r$. Since real scalar extension is injective, all three identities hold over $\mathbb R$. $\square$

**Theorem.** For every $r\geq0$, let $\operatorname{Sp}(r)$ denote the group of right-quaternionic-linear isometries of $\mathbb H^r$. The real points of the three-form group admit an isomorphism
$$
\Phi_r:K_r(\mathbb R)\ \xrightarrow{\ \sim\ }\ \operatorname{Sp}(r).
$$
For $k\in K_r(\mathbb R)$, let $U_r(k)$ be the evaluation of the rational defining matrix at the complex point induced by $k$. In the previously defined right-complex coordinates $C_r$, the original quaternionic action satisfies
$$
C_r\bigl(\Phi_r(k)v\bigr)=U_r(k)C_r(v)
\qquad(v\in\mathbb H^r).
$$
Thus the isomorphism identifies the constructed rational defining action with the original quaternionic defining action.

**Proof.** Let $X$ be the real matrix of $k$. The symplectic and orthogonal equations imply that $X$ commutes with $J_{2r}$. The established realification comparison therefore writes $X=R(U_r(k))$. Orthogonality implies that $U_r(k)$ is unitary, and the full complex coordinate comparison makes $U_r(k)$ symplectic. Conversely, every unitary symplectic matrix $U$ gives, by the preceding lemma, a real matrix $R(U)$ preserving all three forms. Evaluation at this matrix gives a real point whose defining matrix is $U$. Real points are uniquely determined by their universal real matrices, so the resulting map is injective and has image precisely $\operatorname U(2r)\cap\operatorname{Sp}_{2r}(\mathbb C)$.

The map is multiplicative because it is evaluation of the rational defining representation. The earlier faithful quaternionic matrix comparison identifies exactly the same image with $\operatorname{Sp}(r)$, proving the group isomorphism. That comparison also gives the displayed defining-action identity. The constructions and identities include the empty matrices at $r=0$. $\square$

**Lemma.** Let $S$ be any commutative complex algebra. Two complex algebra homomorphisms $f,g:B_r\to S$ are equal if $f(U_{r,ij})=g(U_{r,ij})$ for every $i,j$.

**Proof.** Compose the two homomorphisms with the established symplectic coordinate isomorphism. The resulting homomorphisms agree on the universal symplectic matrix. The coefficient-determination theorem for the general-linear coordinate algebra, followed by its quotient property, makes the compositions equal. Surjectivity of the symplectic coordinate isomorphism gives $f=g$. This argument allows an arbitrary target algebra $S$. $\square$

**Definition.** Let $\epsilon:B_r\to\mathbb C$ be the counit. An identity tangent is a complex linear map $Z:B_r\to\mathbb C$ satisfying
$$
Z(ab)=\epsilon(a)Z(b)+Z(a)\epsilon(b)\qquad(a,b\in B_r).
$$
Such maps form the algebraic Lie algebra of $K_{r,\mathbb C}$, with Lie bracket induced by their unique left-invariant extensions. Write $\rho_r$ for the constructed rational defining representation.

**Theorem.** In every rank $r\geq0$, the actual algebraic defining differential is a complex Lie algebra isomorphism
$$
d\rho_r:\operatorname{Lie}_{\mathrm{alg}}(K_{r,\mathbb C})
\ \xrightarrow{\ \sim\ }\ \mathfrak{sp}_{2r}(\mathbb C),
\qquad
d\rho_r(Z)=\bigl(Z(U_{r,ij})\bigr)_{i,j}.
$$
Every $X\in\mathfrak{sp}_{2r}(\mathbb C)$ has an explicitly constructed identity tangent with defining differential $X$.

**Proof.** The established differentiation theorem for rational representations identifies the displayed coefficient map with the actual comodule tangent action and proves that it preserves Lie brackets. Put $D=\mathbb C[\varepsilon]/(\varepsilon^2)$. For every identity tangent $Z$, the map
$$
p_Z:B_r\longrightarrow D,\qquad p_Z(b)=\epsilon(b)+\varepsilon Z(b),
$$
is a complex algebra homomorphism. Its defining matrix is $I_{2r}+\varepsilon d\rho_r(Z)$. Substitution in the universal symplectic equation and comparison of the coefficient of $\varepsilon$ give
$$
d\rho_r(Z)^{\mathsf T}J_r+J_rd\rho_r(Z)=0.
$$
Thus the differential takes values in the stated symplectic Lie algebra. If two tangents have the same defining differential, the preceding lemma applied to their maps into $D$ gives equality of those maps, hence equality of the tangents. The differential is therefore injective.

Conversely, let $X\in\mathfrak{sp}_{2r}(\mathbb C)$. Since $\varepsilon^2=0$, the matrix $I_{2r}+\varepsilon X$ is symplectic over $D$. The existing infinitesimal symplectic matrix construction and the universal property of the symplectic coordinate quotient give an evaluation homomorphism to $D$. Composition with the inverse of the full coordinate isomorphism gives $p_X:B_r\to D$ whose defining matrix is $I_{2r}+\varepsilon X$. Reduction modulo $\varepsilon$ agrees with the counit on every defining coefficient, hence on $B_r$ by the preceding lemma. The coefficient of $\varepsilon$ therefore defines an identity tangent $Z_X$, and direct evaluation gives $d\rho_r(Z_X)=X$. This proves surjectivity and the asserted Lie algebra isomorphism. $\square$

**Definition.** Fix $p,q\geq0$, put $I=\{1,\ldots,p\}$ and $J=\{1,\ldots,q\}$, and let $\epsilon$ have value $1$ on $I$ and $-1$ on $J$. Write $\mathcal E$ for the permutation of matrix coordinates induced by
$$
(I\sqcup J)\sqcup(I\sqcup J)\longrightarrow(I\sqcup I)\sqcup(J\sqcup J)
$$
that groups the two copies of $I$ and the two copies of $J$. Let $H$ be the doubled signature matrix defined above.

**Lemma.** The permutation satisfies
$$
\mathcal E(J_{p+q})=\operatorname{diag}(J_p,J_q),\qquad
\mathcal E(H)=\operatorname{diag}(I_{2p},-I_{2q}).
$$
The map
$$
b:\mathfrak{sp}_{2p}(\mathbb C)\times\mathfrak{sp}_{2q}(\mathbb C)
\longrightarrow\mathfrak{sp}_{2(p+q)}(\mathbb C),\qquad
b(A,B)=\mathcal E^{-1}\operatorname{diag}(A,B),
$$
is an injective complex Lie algebra homomorphism, and for every $X\in\mathfrak{sp}_{2(p+q)}(\mathbb C)$,
$$
X\in\operatorname{im}b\quad\Longleftrightarrow\quad HXH=X.
$$

**Proof.** Evaluation on the four index summands gives the two form identities. Consequently a block diagonal matrix is symplectic infinitesimally exactly when each diagonal block is symplectic infinitesimally. Block multiplication proves that $b$ preserves brackets, and extraction of the two diagonal blocks proves injectivity. Under $\mathcal E$, conjugation by $H$ preserves the diagonal blocks and negates the mixed blocks. Hence $HXH=X$ is equivalent to vanishing of the two mixed blocks, since $2\ne0$ in $\mathbb C$. The remaining two blocks satisfy the symplectic Lie equations by the form identity, proving the stated image characterization. $\square$

**Theorem.** Let $A=A_p\otimes_{\mathbb R}A_q$ be the real coordinate Hopf algebra of the product compact group, let $\mathfrak g_\epsilon$ be the signature symplectic real Lie algebra, and let $\theta$ be its established Cartan involution. Put $\mathfrak k_0=\{X\in\mathfrak g_\epsilon:\theta X=X\}$, and let
$$
\Psi:\mathbb C\otimes_{\mathbb R}\mathfrak g_\epsilon
\xrightarrow{\sim}\mathfrak{sp}_{2(p+q)}(\mathbb C)
$$
be the established complexification. There is an injective complex Lie homomorphism
$$
\iota:\operatorname{Lie}_{\mathrm{alg}}\bigl((K_p\times K_q)_{\mathbb C}\bigr)
\longrightarrow\mathbb C\otimes_{\mathbb R}\mathfrak g_\epsilon
$$
whose image is precisely $\mathbb C\otimes_{\mathbb R}\mathfrak k_0$, viewed through its natural inclusion. If $(Z_p,Z_q)$ is the image of $Z$ under the canonical tangent isomorphism for the product coordinate algebra, then
$$
\Psi(\iota Z)=b\bigl(d\rho_p(Z_p),d\rho_q(Z_q)\bigr).
$$

**Proof.** The existing product-coordinate tangent theorem and the two proved defining differentials give a Lie algebra isomorphism from the source to $\mathfrak{sp}_{2p}(\mathbb C)\times\mathfrak{sp}_{2q}(\mathbb C)$. Compose this isomorphism with $b$ and then with $\Psi^{-1}$ to define $\iota$. Each isomorphism is injective, and $b$ is injective by the preceding lemma, so $\iota$ is injective and has the displayed matrix formula.

The complexified Cartan involution is carried by $\Psi$ to $X\mapsto HXH$. The established fixed-subalgebra complexification theorem identifies the complexification of $\mathfrak k_0$ with all fixed vectors of that involution. The preceding lemma identifies those vectors with $\operatorname{im}b$. Finally, surjectivity of the product defining Lie isomorphism shows that every such vector is attained by $\iota$. This proves equality of the full image, including when either rank is zero. $\square$

**Proposition.** For every $r\geq0$, the complex coordinate algebra of $\operatorname{Sp}_{2r}$ is reduced, and its complex points separate its elements. The same separation property holds for $\mathbb C\otimes_{\mathbb R}A_r$ and for $\mathbb C\otimes_{\mathbb R}(A_p\otimes_{\mathbb R}A_q)$.

**Proof.** The established nonempty open symplectic chart is the spectrum of a polynomial algebra over the coordinate ring of $\operatorname{GL}_r$, and hence is reduced. The symplectic scheme is of finite type over $\mathbb C$, so its underlying space is Jacobson and every closed point is a complex point. Given a closed point $x$, translation carries $x$ into the chart and therefore gives a reduced open neighbourhood of $x$. The union of all reduced opens has closed complement; a nonempty complement would contain a closed point, contradicting the preceding construction. Thus the reduced opens cover the scheme, proving reducedness. The existing reduced finite-type point-separation theorem applies to its coordinate algebra. The established Hopf isomorphism with $\mathbb C\otimes_{\mathbb R}A_r$ transports separation. On a tensor product, evaluation in the second factor first distinguishes tensors and evaluation in the first factor then distinguishes the resulting coefficients. The existing product-coordinate isomorphism gives the final assertion. $\square$

**Theorem.** Let $A=A_p\otimes_{\mathbb R}A_q$, let $\mathfrak g_\epsilon$, $\theta$, $\Psi$ and $\iota$ be as above, and let $K_{\mathbb C}$ be the affine group with coordinate algebra $\mathbb C\otimes_{\mathbb R}A$. Its defining representation $T$ is the direct sum of the two actual defining symplectic representations, expressed in the original signature coordinates. There is a rational representation $\operatorname{Ad}$ of $K_{\mathbb C}$ on $\mathbb C\otimes_{\mathbb R}\mathfrak g_\epsilon$ satisfying, for every complex point $k$ and every $X$,
$$
\Psi(\operatorname{Ad}(k)X)=T(k)\Psi(X)T(k^{-1}).
$$
For all $X,Y$ and all algebraic tangents $Z$,
$$
\operatorname{Ad}(k)[X,Y]=[\operatorname{Ad}(k)X,\operatorname{Ad}(k)Y],
\qquad d\operatorname{Ad}(Z)X=[\iota(Z),X].
$$
Consequently $A$, $\mathfrak g_\epsilon$, $\theta$, $\iota$ and this adjoint action form the original quaternionic symplectic algebraic Cartan pair, in every pair of ranks.

**Proof.** The actual defining coefficient matrices of the two compact factors satisfy their established comultiplication and counit identities. Their block direct sum, followed by the original coordinate permutation, satisfies the same matrix identities and therefore defines $T$. Its evaluated matrices preserve the full symplectic form. Apply the existing rational endomorphism construction to $T$. Conjugation by every evaluated matrix preserves the symplectic Lie algebra; separation by complex points therefore restricts this rational action to that Lie algebra. Transport through $\Psi$ gives the asserted action and its displayed formula. Matrix conjugation preserves brackets, and point separation makes the bracket map rationally equivariant. The differentiated defining matrix is precisely $\Psi\iota(Z)$, by the established product tangent theorem and the two actual defining differentials. The existing endomorphism differentiation theorem now gives the commutator formula. The proved Cartan involution, injectivity of $\iota$, and equality of its image with the complete complexified fixed subalgebra supply the remaining Cartan-pair assertions. $\square$

**Definition.** Retain the signature real Lie algebra $\mathfrak g_\epsilon$, its Cartan involution $\theta$, and its original complexification $\Psi$. For a real coordinate family $a=(a_i)_{i\in I}$, put
$$
D(a)=\operatorname{diag}((a_i)_i,(-a_i)_i),\qquad H(a)=\Psi^{-1}D(a).
$$
Let $\mathfrak h$ be the established diagonal Cartan subalgebra of $\mathfrak{sp}_{2|I|}(\mathbb C)$. Define $\mathfrak q(a)$ to be the inverse image under $\Psi$ of the sum of the generalized root spaces $\mathfrak g_\chi$ for which $\operatorname{Re}\chi(D(a))\geq0$.

**Proposition.** For every real coordinate family $a$,
$$
\theta_{\mathbb C}H(a)=H(a),\qquad \overline{H(a)}=-H(a).
$$
There exists $T\in\mathfrak g_\epsilon$ with $\theta T=T$ and $H(a)=i\otimes T$.

**Proof.** The diagonal matrix $D(a)$ commutes with the signature matrix and is Hermitian. The previously proved formulas for the complexified Cartan involution and real conjugation therefore give the two identities. Real and imaginary tensor components write $H(a)=1\otimes R+i\otimes T$. The conjugation identity gives $R=-R$, hence $R=0$. Compatibility of the imaginary-component map with the complexified Cartan involution gives $\theta T=T$. This proves the asserted real compact realization. $\square$

**Proposition.** If $a_i>0$ for every $i\in I$, then $\mathfrak q(a)$ lies in the inverse image of the Siegel parabolic and is preserved by $\theta_{\mathbb C}$. If $I$ is nonempty, then $\mathfrak q(a)$ is proper.

**Proof.** For a nonzero matrix $X$ satisfying $[D(a),X]=tX$, choose a nonzero entry $X_{uv}$. Comparison of this entry gives $t=d_u-d_v$, where $d_u,d_v$ are real signed coordinates of $a$. Thus $t$ is real. The established semisimple root-space theorem makes each generalized root space an eigenspace for $D(a)$. Its nonnegative root spaces therefore satisfy the existing positive-diagonal Siegel-containment theorem. Their sum lies in the Siegel parabolic.

The complexified Cartan involution corresponds under $\Psi$ to conjugation by the signature matrix. This conjugation fixes the full diagonal Cartan pointwise. It consequently preserves every generalized root space and its nonnegative sum; the inverse conjugation gives equality. Finally, the opposite long-root vector at any index of $I$ has a nonzero lower-left diagonal entry and hence lies outside the Siegel parabolic. Its inverse image cannot belong to $\mathfrak q(a)$, proving properness. $\square$

**Theorem.** Let $\alpha\in\mathbb N^p$ and $\beta\in\mathbb N^q$ be decreasing. Assign to each original row position its content:
$$
a_i=c(y_i),\qquad a_j=c(z_j).
$$
Every coordinate is at least $\tfrac12$, and hence is strictly positive. In the original signature Cartan pair the element $H(a)$ has precisely these diagonal coordinates and is the imaginary multiple of a real compact element. Its root-defined parabolic is $\theta$-stable and lies in the original Siegel parabolic; it is proper when $p+q>0$.

**Proof.** Each row site belongs to the original site multiset, so the proved content bound gives $a_i\geq\tfrac12$. Apply the two preceding propositions and the defining matrix identity of $H(a)$. In positive rank there is an original row position, and the preceding opposite-root argument proves properness. The chamber-projection identification of these same contents is the established content-projection theorem above. $\square$

**Theorem.** Let $D=\operatorname{diag}(\epsilon_i)$, where each $\epsilon_i\in\{1,-1\}$, and let $\mathfrak g_\epsilon$ be the original signature symplectic real Lie algebra. Its real Siegel Levi algebra $\mathfrak l_0$ consists exactly of the elements whose two off-diagonal symplectic blocks vanish. The map
$$
\mathfrak u(D)\longrightarrow\mathfrak l_0,\qquad
A\longmapsto\operatorname{diag}(A,-A^{\mathsf T}),
$$
is an isomorphism of real Lie algebras. Its complexification gives an isomorphism
$$
\Phi:\mathbb C\otimes_{\mathbb R}\mathfrak l_0\xrightarrow{\sim}\mathfrak{gl}_{|I|}(\mathbb C)
$$
whose original ambient matrix is $\operatorname{diag}(\Phi(X),-\Phi(X)^{\mathsf T})$. For every $X$,
$$
\Phi(\overline X)=-D\Phi(X)^*D.
$$

**Proof.** Direct block multiplication shows that the original signature conjugation on $\operatorname{diag}(A,-A^{\mathsf T})$ is the symplectic Levi embedding of $-DA^*D$. The existing fixed-point characterization of the unitary real Lie algebra therefore gives the precise real membership condition. Extraction of the upper-left block proves injectivity. Conversely, the existing symplectic diagonal-block identity recovers the lower-right block as the negative transpose of the upper-left block. Thus every original real element with vanishing off-diagonal blocks belongs to the displayed image. Apply the established unitary complexification theorem to this real Lie isomorphism. Evaluation on generating tensors proves the original ambient matrix formula and the conjugation identity, including the full scalar centre. $\square$

**Proposition.** For signature $(p,q)$, the original complexified Siegel Lie algebra carries the rational compact unitary pair obtained from the established real coordinate algebra of $\mathrm U(p)\times\mathrm U(q)$. Its defining pair module has Lie matrix $\Phi(X)$ and the actual universal compact defining matrix $T$. For every $m\geq0$ this module constructs a pair character $\chi_m$ with
$$
d\chi_m(X)=m\operatorname{tr}\Phi(X),\qquad
k(\chi_m)=\det(T(k))^m
$$
for every complex compact point $k$.

**Proof.** Express $\Phi$ in the standard $p+q$ matrix ordering. Transport the existing compact unitary adjoint coaction through this Lie isomorphism and pull back its tangent inclusion. The established equivariant Lie pullback of pair modules supplies the actual defining pair module with its unchanged compact coaction. Apply the existing determinant-character construction to that finite-dimensional module. Its trace and full point-value formulas are precisely the previously proved compact unitary formulas, evaluated at $\Phi(X)$. $\square$

**Theorem.** Fix a unitary signature context $F$ on this original Siegel pair, unitary matrix coordinates $C$ for $F$, and a complete normalized unitary induction datum $Q$ for the recentered block datum $d_L$ with contents $c-(p+q+1)/2$. Suppose $d_L$ is valid and the complex points of the compact split Cartan coordinate algebra separate its elements. Then there exist full normalized one-dimensional inducing pair modules $W$ and $\widehat W$ for $d_L$ and its independent folded datum $\widehat d$, respectively, such that
$$
\widehat W\simeq W\otimes\det^{p+q+1}\bigm|_{\mathrm{inducing\ pair}}.
$$
The ambient determinant character is unitary for the prescribed real conjugation. Every specified constituent selected by $Q$ is carried by this determinant twist to the constituent selected by the translated datum, through both actual inductions. All assigned split parameters are retained, including zero parameters.

**Proof.** The existing canonical full-coefficient theorem constructs $W$. Integral translation preserves validity, so the same theorem independently constructs $\widehat W$ for the translated datum. The established full-datum identity identifies this datum with $\widehat d$. The defining pair module determined by $C$ constructs the ambient determinant character and supplies its trace differential and complete compact point values. Apply the existing full inducing-coefficient comparison with exponent $p+q+1$. The established unitary-coordinate determinant theorem proves unitarity, and the existing selected-constituent theorem transports the prescribed injection and quotient through principal-series and normalized cohomological induction. In particular, the character-twist correspondence retains every invariant Hermitian form without rescaling. $\square$

**Definition.** Put
$$
\mathfrak g_d=\{Z\in M_{2d}(\mathbb C):Z^{\mathsf T}J_d+J_dZ=0\},\qquad
\mathfrak k_d=\{X\in\mathfrak g_d:X^*=-X\}.
$$
The bracket is $[X,Y]=XY-YX$. We regard $\mathfrak g_d$ as a complex Lie algebra and $\mathfrak k_d$ as a real Lie subalgebra.

**Lemma.** The algebra $\mathfrak g_d$ is stable under conjugate transpose. For every $Z\in\mathfrak g_d$, the matrices
$$
P(Z)=\frac{Z-Z^*}{2},\qquad Q(Z)=-\frac{\mathrm i}{2}(Z+Z^*)
$$
belong to $\mathfrak k_d$ and satisfy $Z=P(Z)+\mathrm iQ(Z)$.

**Proof.** Since $J_d$ is real, entrywise conjugation preserves the defining equation of $\mathfrak g_d$. The previously proved negative-transpose involution preserves $\mathfrak g_d$; composing these operations and taking the negative gives conjugate transpose. Thus $P(Z)$ and $Q(Z)$ belong to $\mathfrak g_d$. Their conjugate transposes are their negatives, and substitution gives the displayed decomposition. The identity $[X,Y]^*=-[X,Y]$ for $X,Y\in\mathfrak k_d$ also verifies the asserted real Lie-subalgebra structure. $\square$

**Theorem.** Complex scalar extension of inclusion gives a complex Lie algebra isomorphism
$$
\mathbb C\otimes_{\mathbb R}\mathfrak k_d\ \cong\ \mathfrak g_d,\qquad
c\otimes X\longmapsto cX.
$$

**Proof.** Bilinearity and $[aX,bY]=ab[X,Y]$ show that the indicated map is a complex Lie homomorphism. Every tensor has the form $1\otimes X+\mathrm i\otimes Y$ with $X,Y\in\mathfrak k_d$. If its image vanishes, then $X+\mathrm iY=0$. Conjugate transpose gives $-X+\mathrm iY=0$, so $X=Y=0$. Thus the map is injective. The preceding decomposition proves surjectivity. $\square$

**Theorem.** For $X\in M_{2d}(\mathbb C)$, the following conditions are equivalent:

1. There exists a curve $A:\mathbb R\to M_{2d}(\mathbb C)$, differentiable at zero, such that $A(0)=I_{2d}$, $A'(0)=X$, and $A(t)\in\operatorname U(2d)\cap\operatorname{Sp}_{2d}(\mathbb C)$ for every $t\in\mathbb R$.
2. One has $X\in\mathfrak k_d$.

**Proof.** Differentiate $A(t)^*A(t)=I_{2d}$ and $A(t)^{\mathsf T}J_dA(t)=J_d$ at zero. The product rule gives $X^*+X=0$ and $X^{\mathsf T}J_d+J_dX=0$, respectively. Conversely, let $X\in\mathfrak k_d$ and put $A(t)=\exp(tX)$. The identity $X^*=-X$ gives $A(t)^*A(t)=I_{2d}$. The identity $J_dX=-X^{\mathsf T}J_d$ gives
$$
\exp(tX)^{\mathsf T}J_d\exp(tX)=J_d
$$
by the exponential identity for intertwined matrices. Hence $A(t)$ belongs to the required group for every $t$. Finally, differentiation of the exponential gives $A(0)=I_{2d}$ and $A'(0)=X$. $\square$

These results identify the matrix real form, its complexification, and all velocities of ambient matrix curves in the original compact group's matrix image. Identification with the chosen manifold Lie algebra of the original compact group and its defining differential remains necessary before applying the preceding group tensor theorem. No lifting of differentiable matrix curves to an independently specified group manifold is assumed.

**Definition.** Let $a,b,R\in\mathbb N$ satisfy $b+R\leq a$, and put $P=a-b$ and $m=P-R$. Let $r_0<\cdots<r_{R-1}$ be integers in $[1,P]$, and let $\epsilon_i\in\{0,1\}$ for $0\leq i<R$. The residual site multiset consists of two copies of $2,4,\ldots,2b$, the sites $2b+2,\ldots,2b+2P$, the sites $2b+2r_i+\epsilon_i$, and an exterior multiset. Define
$$
k_i=2(r_i-i-1)+\epsilon_i.
$$

**Lemma.** Suppose every exterior site exceeds $2b+2P+1$. Each retained pair has content $(k_i+1)/2$. The unmatched contents, in increasing order, are $1,\ldots,m$. Moreover, $0\leq k_i\leq2m+1$, and $k_i\geq1$ if $r_i>i+1$ or $\epsilon_i=1$. The retained paired and unmatched contents are strictly below the first exterior content under the multiplicity and boundary-spacing hypotheses of `residual_exterior_gap`.

**Proof.** Apply the existing paired-content, unmatched-position and first-exterior-site theorems with central rank $2b$ and plateau length $P$. Strict increase gives $i+1\leq r_i\leq i+1+m$, which proves the compact-weight bounds. $\square$

**Definition.** The zero length of a nonnegative integral row is the number of its zero coordinates.

For dominant rows with zero lengths $a\geq b$, put $s=\#\{j:z_j\leq2a+1\}$. The retained positions are the last $a$ first-row positions and the last $s$ second-row positions. All other positions are exterior. These terms apply to site occurrences through their original row positions.

**Lemma.** For the original dominant nonnegative rows, let $a$ and $b$ be their respective zero lengths, with $b\leq a$, and let $s$ count the second-row sites at most $2a+1$. Then $b\leq s\leq\min(a,q)$. The retained second row is its terminal subrow of length $s$; its coordinates are at most $2(a-s)+1$. Restriction to either retained terminal subrow preserves the shifted sites. Enumerate its $R=s-b$ positive coordinates in increasing site order as $(k_i)_{0\leq i<R}$. Then
$$
1\leq k_i\leq2(a-s)+1,\qquad
r_i=i+1+\lfloor k_i/2\rfloor,\qquad \epsilon_i=k_i\bmod2,
$$
and their original sites equal $2b+2r_i+\epsilon_i$. The positions $r_i$ are strictly increasing.

**Proof.** A lower level set of a decreasing finite sequence is a terminal interval. The zero-site interval lies below the cutoff. If $s=0$, the rank and coordinate assertions are immediate. Otherwise the first retained site is at least $2s$, so the cutoff gives $s\leq a$. Applying the cutoff to that first site bounds its compact coordinate by $2(a-s)+1$; dominance bounds every later coordinate by the same number. The shifted-site identity follows by substituting the original and terminal indices. Euclidean division by two gives the displayed formulas. Dominance of the original row makes the $k_i$ increasing in this enumeration, hence the $r_i$ strictly increasing. $\square$

**Proposition.** In the notation of the preceding lemma, put $R=s-b$, $P=a-b$, and let $M_{\mathrm{ext}}$ be the multiset of the two discarded row prefixes. Then the original site multiset is exactly
$$
M=2\{2,4,\ldots,2b\}+\{2b+2,\ldots,2a\}
 +\{2b+2r_i+\epsilon_i:0\leq i<R\}+M_{\mathrm{ext}},
$$
where the coefficient $2$ means that the indicated multiset occurs twice. Every exterior site is at least $2a+2$. On the original multiset $M$, each retained pair has content $(k_i+1)/2$, and the unmatched contents are $1,\ldots,a-s$.

**Proof.** Split each compact row into its retained terminal subrow and discarded prefix. Split the retained second row once more into its positive and zero coordinates. Reverse the positive coordinates to obtain the increasing site enumeration, and split the first zero tail after its first $b$ sites. The parity formulas identify the resulting multiset with the displayed expression. The discarded first-row sites are at least $2a+3$; the discarded second-row sites are at least $2a+2$ by the defining cutoff. The generic paired and unmatched content formulas therefore apply to the original multiset. $\square$

**Proposition.** Under the hypotheses of the preceding proposition, every retained content is strictly smaller than every exterior content. Every exterior content is greater than one. Consequently, every site of content at most one is retained, and the retained sites form unions of complete equal-content blocks.

**Proof.** Each discarded row prefix has multiplicity at most one at a given site. At $2a+2$, only the second row occurs. The spacing within the second row gives the boundary inequalities in the plateau separation theorem, which therefore separates all positive pairs and all unmatched contents from the least exterior content. Content is nondecreasing on the original site multiset by the chamber projection theorem, so the separation holds for every exterior site.

If the exterior multiset is nonempty, let $B$ be its least site. Exactly $a+s$ sites lie below $B$. If $B=2a+2$, its multiplicity is one and $s<a$: the exterior second-row coordinate is positive, so $2s+3\leq B$. Hence $c(B)=a-s+1\geq2$. If $B\geq2a+3$, its multiplicity is at most two and $c(B)\geq a-s+\tfrac32>1$. The common zero-tail contents are $\tfrac12$, so these contents are also strictly below the exterior contents. Strict separation gives the complete-block assertion, and the bound $c(B)>1$ gives retention of all contents at most one. If the exterior multiset is empty, both assertions are immediate. $\square$

**Proposition.** Let $m,s\in\mathbb N$, and let $\lambda,\xi,\eta\in\mathbb N^s$. Suppose $\lambda$ is decreasing, $\lambda_i\leq2m+1$ for every $i$, and
$$
\sum_{i<j}(\xi_i+\eta_i)\geq\sum_{i<j}\lambda_i\qquad(0\leq j\leq s).
$$
Then
$$
\sum_{i=0}^{s-1}\bigl(\lambda_i^2+4(s-i)\lambda_i\bigr)
\leq\sum_{i=0}^{s-1}\bigl(\xi_i^2+\eta_i^2+4(m+s-i)\xi_i+4(s-i)\eta_i\bigr).
$$

**Proof.** For nonnegative integers $u,v,k$ with $k\leq2m+1$, one has
$$
u^2+v^2+4mu\geq k^2+(2k-1)(u+v-k).
$$
Indeed, the difference is the sum of
$$
u(u-1),\qquad u(4m-2k+2),\qquad(v-k)(v-k+1),
$$
all of which are nonnegative. Apply this inequality at each coordinate. The coefficients $2\lambda_i-1+4(s-i)$ are decreasing and nonnegative. Finite Abel summation and the prefix inequalities show that their scalar product with $(\xi_i+\eta_i-\lambda_i)_i$ is nonnegative. Summing proves the proposition. $\square$

**Definition.** Let $V=\mathbb C^4$ have ordered basis $(e_1,e_2,e_3,e_4)=(a,b,\bar a,\bar b)$ and alternating form $B$ determined by $B(a,\bar a)=B(b,\bar b)=-1$, with all other pairings of distinct symplectic pairs zero. Let $J$ be the matrix of $B$ in this basis and let $\mathfrak g=\mathfrak{sp}(V,B)$. For $l\in\mathbb N$, let $P_l=\operatorname{Sym}^l(V)$ and define
$$
\mathrm{sym}(p\otimes v)=pv,\qquad
\mathrm{contr}(p\otimes v)=\partial_{B(v,\cdot)}p,\qquad
W_l=\ker(\mathrm{sym})\cap\ker(\mathrm{contr})\subseteq P_l\otimes V.
$$
Here $\partial_{B(v,\cdot)}$ is the derivation taking $w\in V$ to $B(v,w)$. Let
$$
\mathfrak p=\{D\in\operatorname{End}(V):B(Dv,w)=B(v,Dw)\text{ for all }v,w\in V,\quad\operatorname{tr}D=0\}.
$$
The action of $\mathfrak g$ on $\mathfrak p$ is the commutator action. For $M\in\operatorname{End}(V)$, let $\partial_M$ be the unique derivation of $\operatorname{Sym}(V)$ whose restriction to $V$ is $M$.

**Proposition.** For every $l\geq1$, the map
$$
\Phi_l:\mathfrak p\otimes W_l\longrightarrow P_{l+1},\qquad
\Phi_l(D\otimes w)=\mathrm{sym}((1\otimes D)w)
$$
is a nonzero homomorphism of finite-dimensional $\mathfrak g$-modules. The vector
$$
w_l=b^l\otimes a-ab^{l-1}\otimes b
$$
belongs to $W_l$. For $H(u,v)=\operatorname{diag}(v,u,-v,-u)$, one has $H(u,v)w_l=(lu+v)w_l$. Each of the four positive root matrices
$$
E_0=E_{ba}-E_{\bar a\bar b},\quad E_1=E_{a\bar a},\quad
E_2=E_{b\bar a}+E_{a\bar b},\quad E_3=E_{b\bar b}
$$
annihilates $w_l$, where $E_{xy}$ takes the basis vector $y$ to $x$ and annihilates the other basis vectors.

**Proof.** Multiplication is equivariant for the defining matrix action. Preservation of $B$ gives $[\partial_M,\partial_{B(v,\cdot)}]=\partial_{B(Mv,\cdot)}$, so contraction is symplectically equivariant. Thus $W_l$ is a submodule. The identity
$$
M\Phi_l(D\otimes w)=\Phi_l([M,D]\otimes w)+\Phi_l(D\otimes Mw)
$$
proves equivariance. Homogeneity gives the indicated finite-dimensional source and target. Multiplication and contraction both kill $w_l$. For $D=\operatorname{diag}(1,-1,1,-1)\in\mathfrak p$,
$$
\Phi_l(D\otimes w_l)=2ab^l\neq0.
$$
More generally, if $Ma=ua+cb$ and $Mb=vb$, then $Mw_l=(u+lv)w_l$. Substitution gives the Cartan and positive-root equations. $\square$

**Definition.** Put $F_i=E_i^{\mathsf T}$, $H_b=H(1,0)$ and $H_a=H(0,1)$. On any $\mathfrak g$-module define the quadratic operator
$$
\mathcal C=\tfrac12(H_b^2+H_a^2)+\tfrac12(E_0F_0+F_0E_0+E_2F_2+F_2E_2)
+E_1F_1+F_1E_1+E_3F_3+F_3E_3.
$$

**Proposition.** If $H_bw=Aw$, $H_aw=Bw$ and $E_iw=0$ for all $i$, then
$$
\mathcal Cw=\tfrac12\{A(A+4)+B(B+2)\}w.
$$
In particular,
$$
\mathcal Cw_l=\tfrac12\{l(l+4)+3\}w_l,\qquad
\mathcal Cb^d=\tfrac12d(d+4)b^d\quad(d\in\mathbb N).
$$

**Proof.** Direct matrix multiplication gives $[E_0,F_0]=H_b-H_a$, $[E_1,F_1]=H_a$, $[E_2,F_2]=H_b+H_a$ and $[E_3,F_3]=H_b$. Substitution in the definition of $\mathcal C$ proves the first assertion. The preceding highest-weight equations give the assertion for $w_l$, and the defining polynomial action gives the equations for $b^d$. $\square$

**Proposition.** Let $\mathcal E$ denote the Euler derivation of $\operatorname{Sym}(V)$, characterized by $\mathcal E(v)=v$ for $v\in V$. Then
$$
2\mathcal C=\mathcal E^2+4\mathcal E.
$$
Consequently, $\mathcal C$ acts on the entire space $P_d$ by $d(d+4)/2$ for every $d\in\mathbb N$, and on the defining representation $V$ by $5/2$.

**Proof.** Write $x_i$ for the four basis generators and $\partial_i$ for their partial derivatives. Substitution of the displayed root matrices, followed by commutation of the partial derivatives, gives
$$
2\mathcal C=\sum_{i,j}x_ix_j\partial_i\partial_j+5\sum_i x_i\partial_i
=\mathcal E^2+4\mathcal E.
$$
Euler's homogeneous identity gives $\mathcal Ep=dp$ for $p\in P_d$, which proves the asserted scalar. The defining representation has degree one. $\square$

**Proposition.** Let $U$ and $T$ be complex $\mathfrak g$-modules. Write $X_U$ and $X_T$ for the actions of $X\in\mathfrak g$, and put
$$
K_i=(E_i)_U\otimes(F_i)_T+(F_i)_U\otimes(E_i)_T,\qquad
\Omega_{U,T}=(H_b)_U\otimes(H_b)_T+(H_a)_U\otimes(H_a)_T+K_0+2K_1+K_2+2K_3.
$$
For the diagonal action on $U\otimes T$, one has
$$
\mathcal C_{U\otimes T}=\mathcal C_U\otimes1+1\otimes\mathcal C_T+\Omega_{U,T}.
$$

**Proof.** Substitute $X_{U\otimes T}=X_U\otimes1+1\otimes X_T$ in the definition of $\mathcal C$. Operators acting on distinct tensor factors commute, and expansion gives the displayed identity. $\square$

**Proposition.** For every $d\in\mathbb N$, the operator $\mathcal C$ acts on the entire space $W_d$ by
$$
\frac{d(d+4)+3}{2}.
$$
For $D\in\operatorname{End}(V)$ and $w\in W_d$, put $\Phi_D(w)=\mathrm{sym}((1\otimes D)w)$. Then
$$
\mathcal C\Phi_D(w)-\Phi_D(\mathcal Cw)=(d+1)\Phi_D(w).
$$

**Proof.** Let $P=\operatorname{Sym}(V)$, write $t=\sum_i f_i\otimes e_i\in P\otimes V$ in the fixed basis, and let $J$ be the matrix of $B$. If $x$ denotes the column of the four polynomial generators, direct substitution in the mixed operator gives
$$
(\Omega_{P,V}t)_i=\partial_i(\mathrm{sym}(t))-f_i-(Jx)_i\mathrm{contr}(t).
$$
Both multiplication and contraction vanish on $W_d$, so $\Omega_{P,V}w=-w$. The preceding tensor decomposition and the scalars on $P_d$ and $V$ give
$$
\mathcal Cw=\left(\frac{d(d+4)}2+\frac52-1\right)w.
$$
Since $\Phi_D(w)$ is homogeneous of degree $d+1$, subtraction of the two scalar formulas gives the second assertion. $\square$

**Definition.** For $A\in\operatorname{End}(V)$, define
$$
\mathcal T(A)=\sum_i(Ae_i)\otimes e_i\in P_1\otimes V,\qquad
\delta(D)=\mathcal T(-DJ),\qquad j=\mathcal T(-J).
$$
Vectors in the polynomial factor are identified with their images in $\operatorname{Sym}(V)$. Multiplication by a polynomial acts on the first tensor factor. For $d\in\mathbb N$, put
$$
\Pi_d(t)=t-\frac{1}{d+4}\,j\,\mathrm{contr}(t).
$$

**Proposition.** For every $d\in\mathbb N$, the map
$$
\Psi_d:\mathfrak p\otimes P_d\longrightarrow W_{d+1},\qquad
\Psi_d(D\otimes p)=\Pi_d(p\delta(D))
$$
is a nonzero homomorphism of finite-dimensional $\mathfrak g$-modules. Its Casimir difference is $d+4$: for every $D\in\mathfrak p$ and $p\in P_d$,
$$
\mathcal C\Psi_d(D\otimes p)-\Psi_d(D\otimes\mathcal Cp)=(d+4)\Psi_d(D\otimes p).
$$

**Proof.** The matrix-tensor correspondence satisfies
$$
M\mathcal T(A)=\mathcal T(MA+AM^{\mathsf T}).
$$
Since $MJ+JM^{\mathsf T}=0$ for $M\in\mathfrak g$, the map $\delta$ is equivariant and $j$ is invariant. If $D\in\mathfrak p$, then $-DJ$ is skew-symmetric, so $\mathrm{sym}(\delta(D))=0$.

The invariant tensor has the expression
$$
j=a\otimes\bar a-\bar a\otimes a+b\otimes\bar b-\bar b\otimes b.
$$
For $q\in P_d$, Euler's identity gives
$$
\mathrm{sym}(qj)=0,\qquad \mathrm{contr}(qj)=(\mathcal E+4)q=(d+4)q.
$$
It follows that $\Pi_d$ is equivariant, preserves homogeneous degree $d+1$, preserves the kernel of multiplication, and kills contraction on that degree. Thus $\Psi_d$ takes values in $W_{d+1}$.

Let $A=E_{ba}-E_{ab}$ and $D=AJ$. Then $D\in\mathfrak p$ and
$$
b^d\delta(D)=b^{d+1}\otimes a-ab^d\otimes b=w_{d+1}.
$$
Contraction kills this vector, so $\Psi_d(D\otimes b^d)=w_{d+1}\neq0$. Finally, the previously proved Casimir scalars on $P_d$ and $W_{d+1}$ have difference
$$
\frac{(d+1)(d+5)+3-d(d+4)}2=d+4.
$$
Equivariance of the inclusions of these homogeneous modules identifies their intrinsic quadratic operators with the restrictions of $\mathcal C$. This proves the stated identity. $\square$

**Definition.** Let $\mathbb H$ denote the real quaternion algebra, let $\overline q$ denote quaternionic conjugation, and put $N(q)=q\overline q=|q|^2$. For $x\in\mathbb R$, $d,m\in\mathbb N$ and $q,w\in\mathbb H$, define
$$
M_{x,d}(q)w=N(q)^{-x-d}q^{-1}w,
\qquad S_{x,m}(q)=N(q)^{-x-m-3/2}.
$$
In particular, $M_{x,d}(q)w=|q|^{-2x-2d}q^{-1}w$ for $q\ne0$.

**Proposition.** For every $x\in\mathbb R$, $d,m\in\mathbb N$ and $Q,w\in\mathbb H$, one has
$$
\left.\frac{d}{dt}\right|_{t=0}M_{x,d}(1-tQ)w
=\bigl((x+d+1)Q+(x+d)\overline Q\bigr)w,
$$
and
$$
\left.\frac{d}{dt}\right|_{t=0}S_{x,m}(1-tQ)
=(2x+2m+3)\operatorname{Re}Q.
$$

**Proof.** The derivatives of $N(1-tQ)$ and $(1-tQ)^{-1}$ at $t=0$ are $-2\operatorname{Re}Q$ and $Q$, respectively. The real power rule and the product rule give
$$
\left.\frac{d}{dt}\right|_{t=0}M_{x,d}(1-tQ)w
=\bigl(2(x+d)\operatorname{Re}Q+Q\bigr)w.
$$
The identity $2\operatorname{Re}Q=Q+\overline Q$ proves the first formula. The real power rule applied to $S_{x,m}$ proves the second. $\square$

**Definition.** Let $E$ be an $n$-dimensional real Euclidean space, where $n\ge1$, and let $\mathbb S(E)=\{z\in E:|z|=1\}$. The normalized spherical measure $\mu_E$ is the probability measure obtained from Euclidean volume by polar coordinates. For every Borel subset $A\subseteq\mathbb S(E)$,
$$
\mu_E(A)=\frac{\operatorname{vol}\{rz:0<r<1,\ z\in A\}}{\operatorname{vol}\{z\in E:|z|<1\}}.
$$
Write $\mathbb E_E(f)=\int_{\mathbb S(E)}f\,d\mu_E$. Write $\delta_{ij}$ for $1$ if $i=j$ and for $0$ otherwise.

**Proposition.** The measure $\mu_E$ is invariant under every orthogonal transformation of $E$. If $(z_1,\ldots,z_n)$ are orthonormal coordinates, then
$$
\mathbb E_E(z_i z_j)=\frac{\delta_{ij}}n
\qquad(1\le i,j\le n).
$$
For $E=\mathbb H^d$ with its usual real Euclidean structure and $d\ge1$, the quaternionic coordinate functions satisfy
$$
\mathbb E_E(\zeta_i\zeta_j)=-\frac{\delta_{ij}}{2d},\qquad
\mathbb E_E(\zeta_i\overline{\zeta_j})=\frac{\delta_{ij}}d,\qquad
\mathbb E_E(|\zeta_i|^2)=\frac1d.
$$

**Proof.** Orthogonal transformations preserve Euclidean volume and commute with radial dilation. The defining cone formula therefore proves invariance of $\mu_E$. If $i\ne j$, reflection in the $i$th coordinate changes the sign of $z_i z_j$ and preserves the measure; hence its integral is zero. Coordinate permutations give equality of all diagonal second moments. Since $\sum_i z_i^2=1$ on $\mathbb S(E)$ and $\mu_E$ has total mass one, each diagonal second moment is $1/n$.

Put $(e_0,e_1,e_2,e_3)=(1,\mathbf i,\mathbf j,\mathbf k)$ in $\mathbb H$. Expanding each quaternionic coordinate in this basis and applying the real second moments gives, for every real bilinear map $B$ with values in a real Banach space,
$$
\mathbb E_E\bigl(B(\zeta_i,\zeta_j)\bigr)
=\frac{\delta_{ij}}{4d}\sum_{a=0}^3B(e_a,e_a).
$$
The identities $\sum_a e_a^2=-2$, $\sum_a e_a\overline{e_a}=4$ and $\sum_a|e_a|^2=4$ give the three quaternionic formulas. $\square$

**Definition.** For $d\ge1$, regard $L^2(\mathbb S(\mathbb H^d),\mathbb H;\mu_{\mathbb H^d})$ as a real Hilbert space, with inner product
$$
\langle f,g\rangle=\int\operatorname{Re}\bigl(f(\zeta)\overline{g(\zeta)}\bigr)\,d\mu_{\mathbb H^d}(\zeta).
$$
Let $T$ be the image of the real linear map
$$
\mathbb H^d\longrightarrow L^2(\mathbb S(\mathbb H^d),\mathbb H;\mu_{\mathbb H^d}),\qquad
v\longmapsto\left[\zeta\longmapsto\sum_{r=1}^d\overline{\zeta_r}v_r\right].
$$
The subspace $T$ is finite-dimensional. Write $P_T$ for its orthogonal projection.

**Proposition.** For every $1\le j\le d$ and $w\in\mathbb H$, one has
$$
P_T(\zeta_jw)=-\tfrac12\overline{\zeta_j}w,\qquad
P_T(\overline{\zeta_j}w)=\overline{\zeta_j}w.
$$
Consequently, for every $x\in\mathbb R$, the displayed multiplier has pointwise first variation
$$
g_{x,j,w}(\zeta)=\bigl((x+d+1)\zeta_j+(x+d)\overline{\zeta_j}\bigr)w,
\qquad
P_Tg_{x,j,w}=\frac{x+d-1}{2}\overline{\zeta_j}w.
$$

**Proof.** For $v,w\in\mathbb H$, define the real bilinear form
$$
B_{v,w}(a,b)=\left\langle\overline a\,v,\bigl(b+\tfrac12\overline b\bigr)w\right\rangle_{\mathbb H},
\qquad \langle u,z\rangle_{\mathbb H}=\operatorname{Re}(u\overline z).
$$
Left multiplication by each of $\mathbf i,\mathbf j,\mathbf k$ is an isometry of $\mathbb H$. Hence
$$
\sum_{a=0}^3 B_{v,w}(e_a,e_a)
=\left(\frac32-\frac12-\frac12-\frac12\right)\langle v,w\rangle_{\mathbb H}=0.
$$
The preceding bilinear moment identity gives
$$
\int\left\langle\overline{\zeta_r}v,
\bigl(\zeta_j+\tfrac12\overline{\zeta_j}\bigr)w\right\rangle_{\mathbb H}\,d\mu_{\mathbb H^d}=0
$$
for every $r$. Summing over $r$ proves that $\zeta_jw+\tfrac12\overline{\zeta_j}w$ is orthogonal to $T$. Since $\overline{\zeta_j}w\in T$, uniqueness of orthogonal projection gives both projection formulas. The formula for $g_{x,j,w}$ is the previously proved multiplier derivative. Real linearity of $P_T$ gives the final identity. $\square$

**Corollary.** For every $1\le j\le d$ and $w\in\mathbb H$,
$$
\|\overline{\zeta_j}w\|_{L^2}^2=\frac{|w|^2}{d}.
$$
If $x>0$ and $w\ne0$, then $P_Tg_{x,j,w}\ne0$.

**Proof.** Multiplicativity of the quaternionic norm and the preceding spherical moment give
$$
\|\overline{\zeta_j}w\|_{L^2}^2
=\mathbb E_E(|\zeta_j|^2)|w|^2=\frac{|w|^2}{d}.
$$
Thus $w\ne0$ implies $\overline{\zeta_j}w\ne0$ in $L^2$. Since $d\ge1$ and $x>0$, the coefficient $(x+d-1)/2$ is positive. The projection formula proves nonvanishing. $\square$

**Proposition.** The coefficient map $\mathbb H^d\to T$ in the definition of $T$ is an isomorphism of real vector spaces. In particular, $\dim_{\mathbb R}T=4d$.

**Proof.** Every nonempty open subset of the unit sphere has positive angular measure, and normalization preserves this property. Consequently, two continuous quaternion-valued functions representing the same element of $L^2$ agree everywhere. Indeed, a nonzero value of their difference would give a nonempty open set on which the norm of that difference is bounded below by a positive number, contradicting equality almost everywhere.

Suppose that $v,u\in\mathbb H^d$ have the same image in $T$. The corresponding continuous functions therefore agree everywhere. Evaluating at the $j$th standard coordinate vector of $\mathbb H^d$ gives $v_j=u_j$ for every $j$. Thus the coefficient map is injective; surjectivity follows from the definition of $T$. Since $\dim_{\mathbb R}\mathbb H=4$, the dimension formula follows. $\square$

**Definition.** The group of unit quaternions is
$$
\mathrm{Sp}(1)=\{u\in\mathbb H:\overline u u=u\overline u=1\},
$$
with quaternionic multiplication. Let $C(\mathbb S(\mathbb H^d),\mathbb H)$ denote the real vector space of continuous quaternion-valued functions on the unit sphere. For $u\in\mathrm{Sp}(1)$, put
$$
R_u(\zeta)=\zeta u,\qquad
(\pi(u)f)(\zeta)=u\,f(R_u(\zeta)).
$$

**Proposition.** Each $R_u$ preserves normalized spherical measure, and $\pi$ is a real representation of $\mathrm{Sp}(1)$ on $C(\mathbb S(\mathbb H^d),\mathbb H)$. For every $w\in\mathbb H$ and $1\le j\le d$,
$$
\pi(u)(\zeta\mapsto w)=(\zeta\mapsto uw),\qquad
\pi(u)(\zeta\mapsto\overline{\zeta_j}w)=(\zeta\mapsto\overline{\zeta_j}w).
$$

**Proof.** Right multiplication by a unit quaternion is a real linear isometry of $\mathbb H$. Its diagonal action on $\mathbb H^d$ is therefore orthogonal, so the preceding invariance theorem proves that $R_u$ preserves spherical measure. Associativity gives $R_{uv}=R_v\circ R_u$ and
$$
\pi(u)\pi(v)f(\zeta)=uv\,f(R_v(R_u(\zeta)))=\pi(uv)f(\zeta).
$$
Also $\pi(1)=1$, and real linearity follows from real bilinearity of quaternionic multiplication. The constant-function formula is immediate. Finally,
$$
u\,\overline{\zeta_j u}\,w
=u\overline u\,\overline{\zeta_j}w
=\overline{\zeta_j}w,
$$
which proves the second formula. $\square$

**Proposition.** The preceding compact action extends to a real representation by isometries on $L^2(\mathbb S(\mathbb H^d),\mathbb H;\mu_{\mathbb H^d})$, given almost everywhere by the same formula. This representation fixes every vector of $T$.

**Proof.** Since $R_u$ preserves spherical measure, composition with $R_u$ preserves equality almost everywhere. Left multiplication by $u$ is a real linear isometry of $\mathbb H$. Consequently the formula $\pi(u)f(\zeta)=u f(R_u(\zeta))$ is well-defined on $L^2$ and satisfies
$$
\|\pi(u)f\|_{L^2}^2
=\int|f(R_u(\zeta))|^2\,d\mu_{\mathbb H^d}(\zeta)
=\|f\|_{L^2}^2.
$$
The previously proved group identities hold almost everywhere, giving the asserted representation. Its restriction to continuous functions agrees with the preceding action. Every vector of $T$ is a finite sum of conjugate-coordinate coefficients, each of which is fixed. Real linearity therefore gives pointwise fixation of $T$. $\square$

**Definition.** For $z,w\in\mathbb H^d$, put
$$
[z,w]_{\mathbb H}=\sum_{r=1}^d\overline{z_r}w_r.
$$
The quaternionic unitary group $\mathrm{Sp}(d)$ is the group of real linear isometries $A$ of $\mathbb H^d$ satisfying $A(zq)=(Az)q$ for all $z\in\mathbb H^d$ and $q\in\mathbb H$. For $v\in\mathbb H^d$, write $F_v(\zeta)=[\zeta,v]_{\mathbb H}$, and define
$$
(\rho(A)f)(\zeta)=f(A^{-1}\zeta)
\qquad\bigl(f\in C(\mathbb S(\mathbb H^d),\mathbb H)\bigr).
$$

**Proposition.** Every $A\in\mathrm{Sp}(d)$ preserves the quaternionic Hermitian form:
$$
[Az,Aw]_{\mathbb H}=[z,w]_{\mathbb H}
\qquad(z,w\in\mathbb H^d).
$$
The operators $\rho(A)$ form a real representation on continuous spherical functions and satisfy
$$
\rho(A)F_v=F_{Av}.
$$
Moreover, $v\mapsto[F_v]$ is an isomorphism of real vector spaces $\mathbb H^d\to T$.

**Proof.** The real part of $[z,w]_{\mathbb H}$ is the real Euclidean inner product of $z$ and $w$. Fix $A,z,w$, and put $h=[Az,Aw]_{\mathbb H}-[z,w]_{\mathbb H}$. For every $q\in\mathbb H$, right quaternionic linearity and preservation of the real inner product give
$$
\operatorname{Re}(\overline q h)
=\langle (Az)q,Aw\rangle_{\mathbb R}-\langle zq,w\rangle_{\mathbb R}
=\langle A(zq),Aw\rangle_{\mathbb R}-\langle zq,w\rangle_{\mathbb R}=0.
$$
Taking $q=h$ yields $|h|^2=0$, hence $h=0$. Applying this invariance with $z$ replaced by $A^{-1}\zeta$ gives
$$
[A^{-1}\zeta,v]_{\mathbb H}=[\zeta,Av]_{\mathbb H},
$$
which proves coefficient covariance. The group law for pullback follows from $(AB)^{-1}=B^{-1}A^{-1}$. Finally, the coefficient map is the preceding real vector-space isomorphism written in Euclidean quaternionic coordinates. $\square$

**Proposition.** The operators $\rho(A)$ extend to a real representation by isometries on $L^2(\mathbb S(\mathbb H^d),\mathbb H;\mu_{\mathbb H^d})$. This representation preserves $T$, and the coefficient map
$$
\mathbb H^d\longrightarrow T,\qquad v\longmapsto[F_v],
$$
is an equivariant real linear isomorphism from the defining representation of $\mathrm{Sp}(d)$ to the restriction of $\rho$ to $T$.

**Proof.** The real isometry $A^{-1}$ preserves spherical measure, so pullback by $A^{-1}$ is well-defined on $L^2$ and preserves its norm. The group law holds almost everywhere, and the resulting action agrees with the preceding action on continuous functions. Coefficient covariance gives
$$
\rho(A)[F_v]=[F_{Av}].
$$
Thus $T$ is invariant. The previously established real linear isomorphism $v\mapsto[F_v]$ is equivariant by this identity. $\square$

**Definition.** Put $K_d=\mathrm{Sp}(d)\times\mathrm{Sp}(1)$. For $(A,u)\in K_d$, define the operator on the real $L^2$ space by
$$
\Pi(A,u)=\rho(A)\pi(u).
$$

**Proposition.** The map $\Pi$ is a real representation of $K_d$ by isometries. Almost everywhere,
$$
(\Pi(A,u)f)(\zeta)=u\,f(A^{-1}\zeta u).
$$
For every $v\in\mathbb H^d$ and $w\in\mathbb H$,
$$
\Pi(A,u)[F_v]=[F_{Av}],\qquad
\Pi(A,u)[\zeta\mapsto w]=[\zeta\mapsto uw].
$$
The coefficient map identifies the restriction of $\Pi$ to $T$ with the real representation $(A,u)v=Av$ on $\mathbb H^d$.

**Proof.** Right quaternionic linearity of $A^{-1}$ gives
$$
A^{-1}(\zeta u)=(A^{-1}\zeta)u.
$$
It follows that the sphere maps commute. Pullback by $A^{-1}$ also commutes with left multiplication by $u$ in the function value. Consequently $\rho(A)\pi(u)=\pi(u)\rho(A)$ on $L^2$. The commuting representations therefore define a representation of the product group. Each factor preserves the norm, so their product preserves the norm. The formula for $\Pi(A,u)f$ follows from the defining formulas for the two factors. The identities on coefficients and constants follow from the preceding covariance and fixation formulas. Finally, the coefficient map is an equivariant real linear isomorphism onto $T$. $\square$

**Definition.** Let $\iota:\mathbb C\hookrightarrow\mathbb H$ be the embedding $a+bi\mapsto a+b\mathbf i$. Regard $\mathbb H$ as a complex vector space by the scalar action
$$
z\cdot w=w\iota(z).
$$

**Proposition.** This scalar action makes $\mathbb H$ a complex Hilbert space of complex dimension two, with its original quaternionic norm. Its restriction to real scalars is the usual real vector-space structure. For every $a,w\in\mathbb H$ and $z\in\mathbb C$,
$$
a(z\cdot w)=z\cdot(aw).
$$

**Proof.** The image of $\iota$ is commutative. Associativity and distributivity of quaternionic multiplication therefore give the complex vector-space axioms. Since real quaternions are central, restriction to real scalars gives the usual real action. The quaternionic norm satisfies $|\iota(z)|=|z|$ and is multiplicative, so
$$
|z\cdot w|=|w\iota(z)|=|z|\,|w|.
$$
The norm already satisfies the parallelogram identity. The Fréchet–von Neumann–Jordan theorem therefore supplies a compatible complex inner product. Completeness follows from completeness of the original norm. Finally,
$$
4=\dim_{\mathbb R}\mathbb H
=\dim_{\mathbb R}\mathbb C\,\dim_{\mathbb C}\mathbb H
=2\dim_{\mathbb C}\mathbb H,
$$
which gives complex dimension two. The last identity in the statement is associativity of quaternionic multiplication. $\square$

**Definition.** Give $L^2(\mathbb S(\mathbb H^d),\mathbb H;\mu_{\mathbb H^d})$ the pointwise complex scalar action induced by $z\cdot w=w\iota(z)$ on its values. The resulting complex Hilbert inner product is denoted by $\langle\ ,\ \rangle_{\mathbb C}$.

**Proposition.** Each operator $\Pi(A,u)$ is complex linear and preserves this complex Hilbert inner product. Its restriction to real scalars is the previously constructed operator. The formula $(A,u)w=uw$ also defines a complex representation of $K_d$ on the two-dimensional complex fiber $\mathbb H$.

**Proof.** For $z\in\mathbb C$, the almost-everywhere formula gives
$$
\begin{aligned}
\Pi(A,u)(z\cdot f)(\zeta)
&=u\bigl(f(A^{-1}\zeta u)\iota(z)\bigr)\\
&=\bigl(u f(A^{-1}\zeta u)\bigr)\iota(z)
=\bigl(z\cdot\Pi(A,u)f\bigr)(\zeta).
\end{aligned}
$$
Additivity follows from the real action, so the operator is complex linear. Its norm is the previously constructed $L^2$ norm, which is preserved. The complex polarization identity therefore gives preservation of $\langle\ ,\ \rangle_{\mathbb C}$. The real restriction agrees with the original action by construction. Finally, left multiplication by $u$ commutes with right complex scalars, and associativity gives the group law on the fiber. $\square$

**Definition.** For $w\in\mathbb H$, let $c_w$ be the constant function with value $w$, and put $C_0=\{[c_w]:w\in\mathbb H\}$ in the complex $L^2$ space.

**Proposition.** The map $w\mapsto[c_w]$ is a complex linear isometry onto $C_0$. The subspace $C_0$ is invariant under $K_d$, has complex dimension two, and this isometry intertwines the fiber representation $(A,u)w=uw$ with the restriction of $\Pi$ to $C_0$.

**Proof.** Complex linearity follows from the pointwise scalar action. Since spherical measure is a probability measure,
$$
\|[c_w]\|_2^2=\int |w|^2\,d\mu_{\mathbb H^d}=|w|^2.
$$
The preceding transformation formula gives $\Pi(A,u)[c_w]=[c_{uw}]$, proving invariance and equivariance. The isometry identifies $C_0$ with the complex vector space $\mathbb H$, whose dimension is two. $\square$

**Definition.** Give $\mathbb H^d$ the componentwise right complex scalar action, and let $D(A,u)v=Av$. Let $T_{\mathbb C}$ be the complex range of $v\mapsto[F_v]$.

**Proposition.** The operators $D(A,u)$ define a complex representation by isometries. The coefficient map is an equivariant complex linear isomorphism
$$
(\mathbb H^d,D)\xrightarrow{\ \sim\ }(T_{\mathbb C},\Pi|_{T_{\mathbb C}}).
$$
The restriction of $T_{\mathbb C}$ to real scalars is exactly $T$, and $\dim_{\mathbb C}T_{\mathbb C}=2d$.

**Proof.** Right quaternionic linearity implies $A(v\iota(z))=(Av)\iota(z)$ for every $z\in\mathbb C$. Thus $D$ is complex linear; its group law and preservation of the norm follow from the defining real representation. Associativity gives $F_{z\cdot v}=z\cdot F_v$, so the coefficient map is complex linear. Its injectivity and covariance are the preceding real injectivity and covariance assertions. Its range, after restriction to real scalars, is precisely the previously defined range $T$. Finally,
$$
\dim_{\mathbb C}T_{\mathbb C}=\dim_{\mathbb C}\mathbb H^d
=d\dim_{\mathbb C}\mathbb H=2d.
$$
This completes the proof. $\square$

**Proposition.** The complex orthogonal projection onto $T_{\mathbb C}$ equals the real orthogonal projection onto $T$. In particular, for $1\leq j\leq d$, $w\in\mathbb H$, and $x\in\mathbb R$,
$$
\begin{aligned}
P_{T_{\mathbb C}}[\zeta\mapsto\zeta_jw]
 &=-\tfrac12[\zeta\mapsto\overline{\zeta_j}w],\\
P_{T_{\mathbb C}}[\zeta\mapsto\overline{\zeta_j}w]
 &=[\zeta\mapsto\overline{\zeta_j}w],\\
P_{T_{\mathbb C}}[\zeta\mapsto((x+d+1)\zeta_j+(x+d)\overline{\zeta_j})w]
 &=\tfrac{x+d-1}{2}[\zeta\mapsto\overline{\zeta_j}w].
\end{aligned}
$$
The last vector is nonzero if $x>0$ and $w\neq0$. The projection is $K_d$-equivariant:
$$
P_{T_{\mathbb C}}\Pi(A,u)=\Pi(A,u)P_{T_{\mathbb C}}.
$$

**Proof.** Both Hilbert structures have the same norm. Polarization therefore gives $\langle f,h\rangle_{\mathbb R}=\operatorname{Re}\langle f,h\rangle_{\mathbb C}$. Let $r=f-P_Tf$. Real orthogonality gives $\operatorname{Re}\langle r,h\rangle_{\mathbb C}=0$ for every $h\in T_{\mathbb C}$. Applying the same equality to $i h\in T_{\mathbb C}$ gives $\operatorname{Im}\langle r,h\rangle_{\mathbb C}=0$. Thus $r$ is complex orthogonal to $T_{\mathbb C}$. Uniqueness of orthogonal projection gives the assertion. The formulas and nonvanishing now follow from the previously proved real formulas.

For equivariance, the operator $\Pi(A,u)$ is a complex linear isometry. Invariance under $\Pi(A,u)$ and its inverse gives $\Pi(A,u)T_{\mathbb C}=T_{\mathbb C}$. An isometry carries the orthogonal projection onto a subspace to the orthogonal projection onto its image. The image subspace here is $T_{\mathbb C}$ itself, proving the asserted identity. $\square$

**Proposition.** The complex fiber representation of $K_d$ on $\mathbb H$, and consequently the constant subrepresentation $C_0$, are irreducible.

**Proof.** Let $M\subseteq\mathbb H$ be a complex invariant subspace. Regard $M$ as a real subspace. Every nonzero $a\in\mathbb H$ has the form $a=|a|u$ with $u\in\mathrm{Sp}(1)$. Invariance under left multiplication by $u$, followed by real scalar multiplication by $|a|$, shows that $aM\subseteq M$ for all $a\in\mathbb H$. If $v\in M$ is nonzero, then every $w\in\mathbb H$ satisfies $w=(wv^{-1})v\in M$. Thus $M=0$ or $M=\mathbb H$, and $\mathbb H\neq0$. The equivariant isomorphism $\mathbb H\cong C_0$ gives irreducibility of $C_0$. $\square$

**Proposition.** For every $d\geq1$, the complex defining representation $D$ on $\mathbb H^d$, and consequently the coefficient subrepresentation $T_{\mathbb C}$, are irreducible.

**Proof.** Let $M\subseteq\mathbb H^d$ be a nonzero complex invariant subspace, and choose $v\in M$ with $v_j\neq0$. For each index $j$, the diagonal transformation $s_j$ acting by $-1$ in coordinate $j$ and by $1$ in every other coordinate belongs to $\mathrm{Sp}(d)$. Hence
$$
\tfrac12(v-s_jv)=e_jv_j\in M,
$$
where $e_jw$ denotes the vector with value $w$ in coordinate $j$ and zero elsewhere. The real subspace $N_j=\{w\in\mathbb H:e_jw\in M\}$ is nonzero and is invariant under left multiplication by unit quaternions, since diagonal left multiplication by unit quaternions belongs to $\mathrm{Sp}(d)$. The argument in the preceding proposition gives $N_j=\mathbb H$. Coordinate permutations also belong to $\mathrm{Sp}(d)$, so $e_kw\in M$ for every index $k$ and every $w\in\mathbb H$. Every vector in $\mathbb H^d$ is the sum of its coordinate vectors, whence $M=\mathbb H^d$. Since $d\geq1$, the defining space is nonzero. The equivariant coefficient isomorphism gives irreducibility of $T_{\mathbb C}$. $\square$

**Definition.** For $z\in\mathbb H^d$ and $(A,u)\in K_d$, put
$$
Z(A,u)z=A(zu^{-1}),\qquad B_z w=[F_{zw}]\in T_{\mathbb C}.
$$
Here $zw$ denotes componentwise right quaternionic multiplication of $z$ by $w$.

**Proposition.** The operators $Z(A,u)$ form a real representation of $K_d$. For every $z\in\mathbb H^d$, the map $B_z:\mathbb H\to T_{\mathbb C}$ is complex linear, and it is injective if $z\neq0$. For every $(A,u)\in K_d$, $z\in\mathbb H^d$, and $w\in\mathbb H$,
$$
\Pi(A,u)B_z w=B_{Z(A,u)z}(uw).
$$
Moreover, $B_{e_j}w=[\zeta\mapsto\overline{\zeta_j}w]$. In particular, $B_z w\neq0$ whenever $z\neq0$ and $w\neq0$.

**Proof.** Right multiplication by $u^{-1}$ is a real representation because inversion reverses products, while the corresponding right multiplication operators compose in the opposite order. Right quaternionic linearity of $A$ implies commutation with these operators, giving the product representation $Z$. The map $w\mapsto zw$ is complex linear for right complex scalars, and the coefficient map is complex linear and injective. If $z\neq0$, some coordinate $z_j$ is nonzero; cancellation in $\mathbb H$ then proves injectivity of $w\mapsto zw$. Finally,
$$
(Z(A,u)z)(uw)=A(zu^{-1})(uw)=A(zw),
$$
so coefficient covariance gives the asserted identity. The formula for $B_{e_j}$ follows from the definition of $F_v$, and injectivity gives the last assertion. $\square$

**Definition.** For $x\in\mathbb R$, $z\in\mathbb H^d$, and $w\in\mathbb H$, define the continuous spherical function
$$
V_x(z,w)(\zeta)=\bigl((x+d+1)[z,\zeta]_{\mathbb H}+(x+d)[\zeta,z]_{\mathbb H}\bigr)w.
$$

**Proposition.** For every $x\in\mathbb R$, $z\in\mathbb H^d$, and $w\in\mathbb H$,
$$
P_{T_{\mathbb C}}[V_x(z,w)]=\frac{x+d-1}{2}B_z w.
$$
This vector is nonzero if $x>0$, $z\neq0$, and $w\neq0$. For each $\zeta\in\mathbb S(\mathbb H^d)$, the quaternion-valued function
$$
t\longmapsto N(1-t[z,\zeta]_{\mathbb H})^{-x-d}(1-t[z,\zeta]_{\mathbb H})^{-1}w
$$
has derivative $V_x(z,w)(\zeta)$ at $t=0$.

**Proof.** For $a,v,w\in\mathbb H$ and the quaternionic basis $(e_0,e_1,e_2,e_3)=(1,\mathbf i,\mathbf j,\mathbf k)$, direct multiplication gives
$$
\sum_{r=0}^3 e_r a e_r=-2\overline a,\qquad
\sum_{r=0}^3 e_r\overline{e_r}=4.
$$
Taking the real part after multiplication by $\overline v$ on the left and $w$ on the right yields
$$
\sum_{r=0}^3\left\langle\overline{e_r}v,
  \left(a e_r+\tfrac12\overline{e_r}\,\overline a\right)w\right\rangle_{\mathbb R}=0.
$$
The proved bilinear spherical moment formula therefore implies
$$
P_{T_{\mathbb C}}[\zeta\mapsto a\zeta_jw]
=-\tfrac12[\zeta\mapsto\overline{\zeta_j}\,\overline a w].
$$
Expand $[z,\zeta]_{\mathbb H}=\sum_j\overline{z_j}\zeta_j$ and apply this identity termwise. The other summand $[\zeta,z]_{\mathbb H}w=F_{zw}(\zeta)$ already lies in $T_{\mathbb C}$. Hence the projected coefficient is $-(x+d+1)/2+(x+d)=(x+d-1)/2$. This coefficient is positive for $x>0$ and $d\geq1$, and $B_zw\neq0$ for $z,w\neq0$. The derivative assertion is the previously proved multiplier derivative with $Q=[z,\zeta]_{\mathbb H}$, using $\overline{[z,\zeta]_{\mathbb H}}=[\zeta,z]_{\mathbb H}$. $\square$

**Definition.** On $\mathbb H^d\oplus\mathbb H$, define
$$
Q(z,c)=|z|^2-|c|^2.
$$
Let $G_d$ be the group of invertible real linear maps $g$ on this space satisfying $g(vq)=(gv)q$ and $Q(gv)=Q(v)$ for every $v\in\mathbb H^d\oplus\mathbb H$ and $q\in\mathbb H$. For $\zeta\in\mathbb S(\mathbb H^d)$, write $g(\zeta,1)=(a_g(\zeta),c_g(\zeta))$.

**Proposition.** The formula
$$
(A,u)(z,c)=(Az,uc)
$$
defines a group homomorphism $K_d\to G_d$. For every $g\in G_d$ and every $\zeta\in\mathbb S(\mathbb H^d)$, the denominator $c_g(\zeta)$ is nonzero.

**Proof.** The defining conditions of $G_d$ are preserved by composition and inversion. The displayed compact transformation is right quaternionic linear and preserves both norms, hence preserves $Q$; its multiplication law is the product multiplication law of $K_d$. Since $Q(\zeta,1)=0$, preservation of $Q$ gives $|a_g(\zeta)|^2=|c_g(\zeta)|^2$. If $c_g(\zeta)=0$, then $a_g(\zeta)=0$. Invertibility of $g$ would imply $(\zeta,1)=0$, a contradiction. $\square$

**Definition.** The indefinite quaternionic Hermitian form on $\mathbb H^d\oplus\mathbb H$ is
$$
\mathcal H((z,c),(v,e))=[z,v]_{\mathbb H}-\overline c e.
$$

**Proposition.** Every element of $G_d$ preserves $\mathcal H$.

**Proof.** The diagonal value is $\mathcal H(v,v)=Q(v)$, regarded as a real quaternion. Real polarization gives
$$
\operatorname{Re}\mathcal H(v,w)=\tfrac12\bigl(Q(v+w)-Q(v)-Q(w)\bigr).
$$
Thus preservation of $Q$ implies preservation of the real part of $\mathcal H$. Moreover, $\mathcal H(vq,w)=\overline q\mathcal H(v,w)$. Right quaternionic linearity of $g$ therefore gives
$$
\operatorname{Re}\bigl(\overline q\mathcal H(gv,gw)\bigr)
=\operatorname{Re}\bigl(\overline q\mathcal H(v,w)\bigr)
\qquad(q\in\mathbb H).
$$
Take $q=\mathcal H(gv,gw)-\mathcal H(v,w)$. The squared norm of this difference is zero, proving the assertion. $\square$

**Definition.** For $g\in G_d$ and $\zeta\in\mathbb S(\mathbb H^d)$, put
$$
\beta_g(\zeta)=a_g(\zeta)c_g(\zeta)^{-1}.
$$

**Proposition.** Each map $\beta_g$ is a homeomorphism of $\mathbb S(\mathbb H^d)$. For all $g,h\in G_d$ and $\zeta\in\mathbb S(\mathbb H^d)$,
$$
\begin{aligned}
g(\zeta,1)&=(\beta_g(\zeta),1)c_g(\zeta),\\
c_{gh}(\zeta)&=c_g(\beta_h(\zeta))c_h(\zeta),\\
\beta_{gh}(\zeta)&=\beta_g(\beta_h(\zeta)),\qquad \beta_1(\zeta)=\zeta.
\end{aligned}
$$
For the compact homomorphism above, $c_{(A,u)}(\zeta)=u$.

**Proof.** Multiplicativity of the quaternionic norm gives $|zq|^2=|z|^2N(q)$ for $z\in\mathbb H^d$ and $q\in\mathbb H$. Since $|a_g(\zeta)|^2=N(c_g(\zeta))$ and $c_g(\zeta)\neq0$, the vector $\beta_g(\zeta)$ has norm one. Its definition gives the first factorization. Apply $g$ to the corresponding factorization for $h$ and use right quaternionic linearity:
$$
gh(\zeta,1)
=(\beta_g(\beta_h(\zeta)),1)c_g(\beta_h(\zeta))c_h(\zeta).
$$
The last coordinate gives the denominator identity. Comparing the first coordinates and cancelling the nonzero last coordinate gives the composition identity. The identity transformation gives $\beta_1=1$, so $\beta_{g^{-1}}$ is the inverse of $\beta_g$. Finite-dimensional real linear maps are continuous, quaternionic inversion is continuous away from zero, and each denominator is nonzero. Hence both $\beta_g$ and $\beta_{g^{-1}}$ are continuous. The compact denominator formula follows by evaluation on $(\zeta,1)$. $\square$

**Definition.** For $x\in\mathbb R$, $g\in G_d$, and $\zeta\in\mathbb S(\mathbb H^d)$, put
$$
W_x(g,\zeta)=N(c_g(\zeta))^{-x-d}c_g(\zeta)^{-1},\qquad
(\Pi_x(g)f)(\zeta)=W_x(g^{-1},\zeta)f(\beta_{g^{-1}}(\zeta)).
$$

**Proposition.** The operators $\Pi_x(g)$ form a complex representation of $G_d$ on $C(\mathbb S(\mathbb H^d),\mathbb H)$. Each operator is a continuous complex linear automorphism with inverse $\Pi_x(g^{-1})$. The multiplier is exactly
$$
(\Pi_x(g)f)(\zeta)=N(c_{g^{-1}}(\zeta))^{-x-d}
\bigl(c_{g^{-1}}(\zeta)^{-1}f(\beta_{g^{-1}}(\zeta))\bigr).
$$
For every $(A,u)\in K_d$,
$$
(\Pi_x(A,u)f)(\zeta)=u f(A^{-1}\zeta u).
$$
After passage to $L^2$, this compact restriction agrees with the previously constructed complex representation $\Pi$.

**Proof.** Nonvanishing of the denominators and continuity of real powers on positive real numbers make $W_x(g,\cdot)$ continuous. The denominator identity, multiplicativity of $N$, and the inverse-product identity give
$$
W_x(gh,\zeta)=W_x(h,\zeta)W_x(g,\beta_h(\zeta)).
$$
Combining this identity with $\beta_{gh}=\beta_g\beta_h$ gives $\Pi_x(gh)=\Pi_x(g)\Pi_x(h)$ and $\Pi_x(1)=1$. Left quaternionic multiplication commutes with right complex scalars, proving complex linearity. Multiplication by a fixed continuous function and pullback by a fixed continuous sphere map are continuous on the space of continuous functions. Thus $\Pi_x(g)$ is continuous; the group law supplies the continuous inverse $\Pi_x(g^{-1})$.

For $(A,u)\in K_d$, the inverse denominator is $u^{-1}$ and the inverse boundary map is $\zeta\mapsto A^{-1}\zeta u$. Since $N(u)=1$, the multiplier reduces to left multiplication by $u$, giving the displayed compact formula. The established compatibility between continuous functions and $L^2$ identifies this restriction with $\Pi$. $\square$

**Definition.** Write $d=m+1$, where $m\geq0$ is an integer. On $\mathbb H^d\oplus\mathbb H$, with coordinates $(z_1,z',c)$ and $z'\in\mathbb H^m$, define
$$
g_t(z_1,z',c)=\bigl(\cosh(t)z_1+\sinh(t)c,\ z',\ \sinh(t)z_1+\cosh(t)c\bigr)
\qquad(t\in\mathbb R).
$$

**Proposition.** Every $g_t$ belongs to $G_d$, and
$$
g_0=1,\qquad g_{s+t}=g_sg_t,\qquad g_{-t}=g_t^{-1}
\qquad(s,t\in\mathbb R).
$$
Its denominator and inverse denominator are
$$
c_{g_t}(\zeta)=\cosh(t)+\sinh(t)\zeta_1,\qquad
c_{g_t^{-1}}(\zeta)=\cosh(t)-\sinh(t)\zeta_1.
$$

**Proof.** For $a,b\in\mathbb R$ and $q,w\in\mathbb H$, expansion of the norm gives
$$
N(aq+bw)-N(bq+aw)=(a^2-b^2)\bigl(N(q)-N(w)\bigr).
$$
Apply this with $a=\cosh(t)$ and $b=\sinh(t)$, using $\cosh^2(t)-\sinh^2(t)=1$. The remaining coordinates are unchanged, so $Q$ is preserved. The transformation is right quaternionic linear because its coefficients are real. The same matrix with $b$ replaced by $-b$ is its inverse. The hyperbolic addition formulas give $g_{s+t}=g_sg_t$ and $g_0=1$, hence $g_{-t}=g_t^{-1}$. Evaluation on $(\zeta,1)$ gives the denominator formulas. $\square$

**Proposition.** For every $x\in\mathbb R$ and $w\in\mathbb H$, the actual group orbit has derivative
$$
\left.\frac{d}{dt}\right|_{t=0}\Pi_x(g_t)c_w=V_x(e_1,w)
$$
in the uniform norm. Its image in $L^2$ has the corresponding derivative, and
$$
\left.\frac{d}{dt}\right|_{t=0}P_{T_{\mathbb C}}[\Pi_x(g_t)c_w]
=\frac{x+m}{2}[\zeta\mapsto\overline{\zeta_1}w].
$$

**Proof.** In the uniform norm on continuous quaternionic functions, the inverse denominator curve is
$$
q_t(\zeta)=\cosh(t)-\sinh(t)\zeta_1,\qquad q_0=1,\quad q'_0(\zeta)=-\zeta_1.
$$
The quaternionic multiplier is Fréchet differentiable at $1$. Composition with a differentiable curve of continuous functions through a constant function is differentiable in the uniform norm: the Fréchet remainder estimate at the constant value holds uniformly over the compact sphere. Applying this fact gives the asserted derivative from the already proved multiplier derivative. The inclusion into $L^2$ and orthogonal projection are continuous linear maps, so their derivatives follow by composition. The projection formula for $V_x(e_1,w)$ gives the last equality. $\square$

**Definition.** A continuous normalized weight-one intertwiner at $x\in\mathbb R$ is a continuous complex linear map $J_x:C(\mathbb S(\mathbb H^d),\mathbb H)\to C(\mathbb S(\mathbb H^d),\mathbb H)$ such that
$$
J_x\Pi_x(g)=\Pi_{-x}(g)J_x\quad(g\in G_d),\qquad J_xc_w=c_w\quad(w\in\mathbb H).
$$
For any such map, put $\mathcal Q_{J_x}(f)=\langle[f],[J_xf]\rangle_{\mathbb R}$.

**Theorem.** Let $J_x$ be a continuous normalized weight-one intertwiner. If $x+m\neq0$, then
$$
J_xF_v=\frac{m-x}{m+x}F_v\qquad(v\in\mathbb H^d).
$$
If $x>m$, the restriction of $J_x$ to $\{F_v:v\in\mathbb H^d\}$ is injective and
$$
\mathcal Q_{J_x}(F_v)<0\quad(v\neq0),\qquad
\mathcal Q_{J_x}(c_w)=|w|^2>0\quad(w\neq0).
$$

**Proof.** Continuity and the intertwining identity allow differentiation of the actual group orbit, giving
$$
J_xV_x(e_1,w)=V_{-x}(e_1,w).
$$
For the quaternionic basis $(u_0,u_1,u_2,u_3)=(1,\mathbf i,\mathbf j,\mathbf k)$, let $A_r\in\mathrm{Sp}(d)$ act by left multiplication by $u_r$ in every coordinate. The compact restriction is independent of $x$, so $J_x$ commutes with every $\rho(A_r)$. Quaternionic multiplication gives the proved averaging identity
$$
\sum_{r=0}^3\rho(A_r)V_x(e_1,\overline{u_r}w)
=2(x+m)[\zeta\mapsto\overline{\zeta_1}w].
$$
Applying $J_x$ and the differentiated identity yields
$$
2(x+m)J_x[\zeta\mapsto\overline{\zeta_1}w]
=2(m-x)[\zeta\mapsto\overline{\zeta_1}w].
$$
Division proves the scalar formula on the first coordinate. Compact coordinate permutations give the same formula on every coordinate, and linearity gives the formula for $F_v$. For $x>m\geq0$, the scalar is negative and nonzero. Injectivity of the coefficient map therefore proves injectivity of the restriction. Moreover,
$$
\mathcal Q_{J_x}(F_v)=\frac{m-x}{m+x}\|[F_v]\|_2^2,
$$
which is negative for $v\neq0$. Normalization on constants and the probability normalization of spherical measure give $\mathcal Q_{J_x}(c_w)=|w|^2$. $\square$

**Definition.** On complex-valued continuous spherical functions, define
$$
W_x^0(g,\zeta)=\|W_x(g,\zeta)\|,\qquad
(\Pi_x^0(g)f)(\zeta)=W_x^0(g^{-1},\zeta)f(\beta_{g^{-1}}(\zeta)),\qquad
f_1(\zeta)=\operatorname{Re}\zeta_1.
$$
Regard $f_1$ as complex valued, and let
$$
\mathcal L_1=\operatorname{span}_{\mathbb C}\{\Pi_0^0(k)f_1:k\in K_d\}.
$$

**Proposition.** The operators $\Pi_x^0$ form a complex representation by continuous operators, with
$$
W_x^0(g,\zeta)=N(c_g(\zeta))^{-x-m-3/2},\qquad
(\Pi_x^0(A,u)f)(\zeta)=f(A^{-1}\zeta u).
$$
The actual constant orbit has uniform-norm derivative
$$
\left.\frac{d}{dt}\right|_{t=0}\Pi_x^0(g_t)1=(2x+2m+3)f_1.
$$

**Proof.** Multiplicativity of the quaternionic norm carries the weight-one cocycle identity to the scalar cocycle identity. The representation law follows as before. Since the denominator is nonzero,
$$
\|N(q)^{-x-d}q^{-1}\|=N(q)^{-x-d-1/2},
$$
giving the stated exponent when $d=m+1$. The compact multiplier has norm one, which gives the compact restriction. Finally, the spherical constant orbit is the pointwise complex-valued norm of the weight-one constant orbit with $w=1$. The norm is Fréchet differentiable at $1$, with derivative $q\mapsto\operatorname{Re}q$. The uniform composition result and the preceding actual orbit derivative therefore give $(2x+2m+3)f_1$. $\square$

**Definition.** A continuous normalized spherical intertwiner at $x\in\mathbb R$ is a continuous complex linear map $J_x^0:C(\mathbb S(\mathbb H^d),\mathbb C)\to C(\mathbb S(\mathbb H^d),\mathbb C)$ satisfying
$$
J_x^0\Pi_x^0(g)=\Pi_{-x}^0(g)J_x^0\quad(g\in G_d),\qquad J_x^0 1=1.
$$
Set $\kappa_0=m+3/2$ and $\mathcal Q_{J_x^0}(f)=\langle[f],[J_x^0f]\rangle_{\mathbb R}$.

**Theorem.** Let $J_x^0$ be a continuous normalized spherical intertwiner. If $x+\kappa_0\neq0$, then
$$
J_x^0f=\frac{\kappa_0-x}{\kappa_0+x}f\qquad(f\in\mathcal L_1).
$$
For $x>\kappa_0$, this restriction is injective and $\mathcal Q_{J_x^0}(f)<0$ for every nonzero $f\in\mathcal L_1$. For every constant complex-valued function $c_w$, one has $\mathcal Q_{J_x^0}(c_w)=|w|^2$.

**Proof.** Differentiate the actual constant orbit through the intertwining identity and use $J_x^0 1=1$. This gives
$$
2(x+\kappa_0)J_x^0f_1=2(\kappa_0-x)f_1.
$$
Division gives the scalar on $f_1$. Independence of the compact restriction from $x$ implies commutation of $J_x^0$ with $K_d$, so the same scalar acts on every compact translate of $f_1$. Complex linearity gives the formula on $\mathcal L_1$. Above $\kappa_0$, the scalar is negative and nonzero, proving injectivity. Full support of spherical measure makes the continuous-function inclusion into $L^2$ injective. Thus
$$
\mathcal Q_{J_x^0}(f)=\frac{\kappa_0-x}{\kappa_0+x}\|[f]\|_2^2<0
$$
for nonzero $f\in\mathcal L_1$. Complex linearity and $J_x^0 1=1$ fix all constants; their $L^2$ norms give the final assertion. $\square$

**Scope.** Both exchange maps, their nonzero highest vectors, and their Casimir differences are proved for the stated finite-dimensional symplectic Lie modules. The local numerical weight classification assumes the stated interlacing and degree inequalities. The moving-end, exchange and sum inequalities, and the sign, analyticity and nonvanishing of the displayed end scalars are proved. The residual spectral assertions assume that upper endpoints of lines of compact weight greater than one lie below the spectral gap; under this hypothesis they give $m\leq\ell$, a nonempty set of moving lines of compact weights zero or one, the fixed-line bounds, and the strict moving-line bounds.

The actual compact minuscule tensor occurrences and Lemma 5.1 are established separately. Construction of the residual cutoff parabolic, identification of the quaternionic inducing coefficient with the selected residual representation, compact restriction of the actual standard module and compact multiplicity one, irreducible-constituent and highest-weight identifications for the exchanges and spherical first-degree space, local branching and ambient detecting projections, comparison of the constructed boundary representations with normalized parabolic induction, construction and global regularity of the normalized intertwining operators, and ambient bottom-layer comparison remain to be established. The end-scalar and pairing theorems quantify over actual continuous normalized group intertwiners; they do not assert existence of those operators or identify an intertwiner image with the selected Langlands quotient. Thus Propositions 5.2–5.3 and the family conclusion are not marked proved.


## The residual shift and compact norm in Proposition 5.2

**Proposition (vanishing of the residual shift).** Let $Q$ be a proper
$\theta$-stable parabolic for the original quaternionic symplectic Cartan
pair, and let $\mathfrak h_c$ be its chosen compact Cartan. Let $Z$ be the
parabolic grading element. Suppose that the original coordinates of $Z$
are zero at the sites retained by the cutoff $2a+1$ and one at the exterior
sites. Let $\mathfrak h_c^{\mathrm{res}}$ be the span of the retained
coordinate vectors. Then the determinant weight
$$
T\longmapsto\operatorname{tr}\bigl(\operatorname{ad}(T)
      \vert_{\mathfrak u\cap\mathfrak p}\bigr)
$$
vanishes on $\mathfrak h_c^{\mathrm{res}}$. The trace is the differential
of the actual rational determinant representation.

**Proof.** At a zero coordinate of $Z$, the compact long-root vectors for
$2e_i$ and $-2e_i$ both belong to the Levi algebra. Their bracket is the
corresponding coordinate Cartan vector. The represented bracket is a
commutator, whose trace is zero. Linearity proves the assertion on the
retained span. $\square$

**Proposition (diagonal weight bound).** Let $a\geq s\geq1$, put $m=a-s$,
and let $V_\xi$ and $V_\eta$ be irreducible highest-weight representations
of $\mathfrak{sp}(2a,\mathbb C)$ and $\mathfrak{sp}(2s,\mathbb C)$,
respectively, with highest weights $\xi\in\mathbb N^a$ and
$\eta\in\mathbb N^s$. Let $H_j^{(r)}$ be the diagonal Cartan element
whose first $j$ coordinates are one and whose remaining coordinates are
zero. Suppose that a nonzero vector $u\in V_\xi\otimes V_\eta$ satisfies
$$
(H_j^{(a)}\otimes1+1\otimes H_j^{(s)})u
  =\left(\sum_{i=1}^j\lambda_i\right)u
  \qquad(1\leq j\leq s).
$$
Then
$$
\sum_{i=1}^j\lambda_i\leq
\sum_{i=1}^j(\xi_i+\eta_i)\qquad(1\leq j\leq s).
$$
If $\lambda$ is decreasing and $0\leq\lambda_i\leq2m+1$ for every $i$,
then the original compact norm satisfies
$$
\lVert(0^a\mid\lambda)+2\rho_c\rVert^2
 \leq\lVert(\xi\mid\eta)+2\rho_c\rVert^2.
$$

**Proof.** Apply the highest-weight eigenvalue bound used in Section 4 to
$H_j^{(a)}$ and $H_j^{(s)}$. The eigenvalues of the two factor actions
have real parts bounded above by the corresponding highest-weight prefix
sums. Their eigenspaces span the representations. Pure tensors of these
eigenvectors give the same bound, with the bounds added, for the diagonal
action. Applying this bound to $u$ proves the prefix inequalities.
The discrete supporting-line inequality and Abel summation give the norm
comparison on the first $s$ coordinates. Every remaining coordinate
contributes a nonnegative term. The established shifted-site formula
identifies this sum with the original compact norm. $\square$

The vanishing proposition is initially stated for a specified parabolic
and bottom-layer Cartan. The construction below supplies both for every
proper original cutoff. The diagonal
proposition assumes the actual weight vector; it does not obtain that
vector from occurrence in the standard module of Proposition 5.2.
Identification of that standard module and its selected constituent, and
multiplicity one, remain to be proved. The quotient form below removes
the need to lift a weight vector once Frobenius reciprocity gives a
surjective map onto the inducing coefficient.

**Corollary (equivariant quotients).** Retain the notation and hypotheses
on the compact highest weights in the preceding proposition. Let $E$ be
a complex vector space with endomorphisms $T_j$, $1\leq j\leq s$, and let
$f:V_\xi\otimes V_\eta\twoheadrightarrow E$ be a surjective linear map
satisfying
$$
f\circ(H_j^{(a)}\otimes1+1\otimes H_j^{(s)})=T_j\circ f.
$$
If $u\in E$ is nonzero and $T_j u=(\sum_{i=1}^j\lambda_i)u$ for every
$j$, then the prefix inequalities and compact norm comparison of the
preceding proposition hold.

**Proof.** The source is spanned by eigenvectors of each diagonal prefix
endomorphism, with eigenvalues bounded above by the sum of the two
highest-weight prefixes. Surjectivity carries this spanning collection
to a spanning collection of eigenvectors of $T_j$ with the same bound.
Distinct eigenspaces are linearly independent, so the eigenvalue of $u$
satisfies this bound. The established discrete norm inequality gives the
conclusion. $\square$

**Proposition (the quaternionic line coefficient).** Regard $\mathbb H$
as a complex vector space by $z\cdot v=vz$. For $k\in\mathbb N$ and
$x\in\mathbb R$, let $R_{k,x}$ be the representation of $\mathbb H^\times$
on $\operatorname{Sym}^k_{\mathbb C}\mathbb H$ induced by
$q\cdot v=qv/|q|$ and multiplied by $|q|^{2x}$. The complex linear
equivalence
$$
c:\mathbb H\longrightarrow\mathbb C^2,\qquad
c(q)=(q_0+iq_1,q_2-iq_3)
$$
induces an equivalence identifying $R_{k,x}$ with
$\operatorname{Sym}^k\mathbb C^2\operatorname{Nrd}^x$. On a norm-one
quaternion with $c(q)=(z,w)$, the defining matrix is
$$
\begin{pmatrix}z&-\overline w\\w&\overline z\end{pmatrix}.
$$
A positive real scalar $r$ acts by $(r^2)^x$. The vector
$e_1^{\odot k}$ is nonzero and, on diagonal norm-one quaternions, has
torus character $z^k$, independently of $x$.

**Proof.** Quaternionic multiplication in the coordinates $c$ gives the
displayed matrix. Applying $c$ in each symmetric tensor factor gives the
intertwining identity with the character $\operatorname{Nrd}^x$.
Normalization by $|q|$ makes every positive real scalar act trivially in
the defining representation. Evaluation against the symmetric tensor
power of the first coordinate functional takes value one on
$e_1^{\odot k}$, proving nonvanishing. The defining diagonal action on
$e_1$ is multiplication by $z$, so its $k$th symmetric power acts on
$e_1^{\odot k}$ by $z^k$. $\square$

**Proposition (irreducibility of the line coefficient).** For every
$k\in\mathbb N$ and $x\in\mathbb R$, the restriction of $R_{k,x}$ to the
original compact quaternionic line group is irreducible. Consequently
$R_{k,x}$ itself is irreducible.

**Proof.** Every nonzero vector in $\mathbb C^2$ is a positive real scalar
multiple of the first column of a norm-one quaternion. Polarization,
in the form already used for symmetric powers in Section 4, therefore
shows that the compact orbit of $e_1^{\odot k}$ spans the symmetric power.
Choose a primitive $2(k+1)$th root of unity $\zeta$. The diagonal compact
element with defining eigenvalues $\zeta,\zeta^{-1}$ acts on a basis tensor
with $r$ second-coordinate factors by $\zeta^{k-2r}$. For $0\leq r\leq k$,
this equals $\zeta^k$ only if $r=0$. The Section 4 theorem
`spanning_eigenline_of_unique_index` thus identifies the corresponding
eigenspace with $\mathbb C e_1^{\odot k}$.

The matrix coefficients are continuous by their finite multilinear
expansion. Haar averaging gives complete reducibility of the compact
representation. Any equivariant projection carries $e_1^{\odot k}$ into
its one-dimensional eigenspace. A nonzero projection cannot annihilate
this vector, since its orbit spans the representation; hence the image
of the projection contains the generating vector and equals the whole
representation. This proves irreducibility on norm-one quaternions.
The prescribed quaternionic line equivalence gives the assertion for
the original compact group. The character $\operatorname{Nrd}^x$ is
trivial there. Every invariant subspace for $R_{k,x}$ is invariant for
this irreducible restriction, proving the final assertion. $\square$


**Proposition.** For every $s,m\in\mathbb N$, every family of degrees $k_i\in\mathbb N$ and real parameters $x_i\in\mathbb R$ indexed by $1\leq i\leq s$, the actual external tensor coefficient
$$
\boxtimes_{i=1}^s\bigl(\operatorname{Sym}^{k_i}\mathbb C^2\operatorname{Nrd}^{x_i}\bigr)\boxtimes\mathbf1_{\operatorname{Sp}(m)}
$$
is irreducible. Its restriction to the original compact line groups and $\operatorname{Sp}(m)$ is irreducible, is generated by its prescribed extremal tensor, and is independent of the parameters $x_i$.

**Proof.** The preceding line-coefficient theorem proves irreducibility of each compact line factor. Apply the existing binary external-tensor irreducibility theorem successively, using the existing decomposition of an indexed external tensor into one factor and its complement. The empty family gives the trivial one-dimensional representation. Inflation along the projection away from the trivially acting $\operatorname{Sp}(m)$ factor preserves irreducibility. The full coefficient is irreducible because its compact restriction is irreducible. Polarization in each line factor and the spanning property of pure tensors prove cyclicity of the distinguished tensor. The reduced norm is one on each compact line group, which proves independence of the parameters. $\square$

**Proposition.** Let $p,q\in\mathbb N$, and let $\alpha\in\mathbb N^p$ and $\beta\in\mathbb N^q$ be decreasing compact rows. Let $a$ be the number of terminal zero coordinates of $\alpha$, and put
$$
y_i=\alpha_i+2(p+1-i),\qquad z_j=\beta_j+2(q+1-j).
$$
In the full diagonal Cartan of $\mathfrak{sp}(p,q)_{\mathbb C}$, let $H$ have coordinate zero at sites at most $2a+1$ and coordinate one at sites greater than $2a+1$. Suppose that at least one coordinate of $H$ is one. The sum of the Cartan and the root spaces on which $H$ has nonnegative eigenvalue is a proper theta-stable parabolic. Its zero-grade Levi and positive-grade radical carry the restricted original rational adjoint action of the actual centralizer of $H$ in $\operatorname{Sp}(p)\times\operatorname{Sp}(q)$, and the zero-grade projection is a Levi projection.

**Proof.** Use the previously constructed adapted positive Cartan. The actual matrix centralizer fixes the grading element rationally. By rational invariance of the eigenspaces of a fixed Lie action, each sum of grading eigenspaces is invariant under the full centralizer. The Section 4 identity expressing an adjoint eigenspace as the sum of root spaces with the prescribed eigenvalue identifies these sums with the parabolic, Levi, and radical. Differentiating the fixed-element equation puts the compact tangent algebra in the zero-grade Levi. The existing root-grading projection supplies the Levi projection and its kernel. Theta stability and properness were proved for the original cutoff. These statements give the required parabolic structure. $\square$


**Corollary.** With the notation of the preceding proposition, the inclusion of the original compact Cartan in the Levi algebra lifts linearly to the tangent Lie algebra of the actual compact centralizer of $H$.

**Proof.** The existing compact-Levi tangent theorem identifies the image of the tangent inclusion with the intersection of the compact Lie algebra and the zero-grade Levi. The original compact Cartan belongs to this intersection. Restrict the tangent inclusion to its image and apply the projective lifting property of vector spaces to the compact Cartan inclusion. The resulting linear lift has the required composite. $\square$


**Proposition (cutoff matrix centralizer).** Let $S$ be a commutative real algebra, and let $Z$ and $N$ be finite sets. On the symplectic space with positive coordinate set $Z\sqcup N$, let $H$ have eigenvalue zero on both copies of $Z$, eigenvalue one on the positive copy of $N$, and eigenvalue minus one on the negative copy of $N$. Every symplectic matrix commuting with $H$ is, after grouping the two copies of $Z$ and the two copies of $N$, of the form
$$
A\oplus\operatorname{diag}(g,(g^{-1})^{\mathsf T}),\qquad
A\in\operatorname{Sp}(Z,S),\quad g\in\operatorname{GL}(N,S).
$$
Here $\operatorname{Sp}(Z,S)$ denotes the matrices preserving the standard alternating form on $S^{Z\sqcup Z}$.

**Proof.** The Section 4 diagonal-centralizer support theorem makes every coefficient between distinct eigenvalues vanish. The zero block is symplectic by the direct-sum criterion. On the two exterior halves, the two eigenvalues are distinct; hence this block is diagonal by halves. The existing symplectic block theorem identifies its upper half as an invertible matrix $g$ and its lower half as $(g^{-1})^{\mathsf T}$. $\square$

**Proposition (integral parameters).** For all $p_0,q_0,p_1,q_1\in\mathbb N$, the complexification of the original compact coordinate algebra for $\operatorname{Sp}(p_0)\times\operatorname{Sp}(q_0)$, with independent general-linear matrix coordinates of sizes $p_1$ and $q_1$ and their inverse determinants adjoined, is an integral domain.

**Proof.** Point separation and connectedness of the original compact product were proved earlier. The existing theorem for connected point-separated Hopf algebras therefore makes its complex coordinate algebra an integral domain. A matrix polynomial algebra over an integral domain is integral, and localization at its nonzero generic determinant preserves integrality. Apply this fact twice. All zero ranks are allowed. The full symplectic coordinate evaluation and its compatibility with specialization identify the resulting matrix family in the original compact product. $\square$


**Proposition (the actual cutoff centralizer).** Let $p,q\in\mathbb N$, and let $H$ be the original diagonal Cartan grading of $\mathfrak{sp}(p,q)_{\mathbb C}$ with each positive coordinate equal to zero or one. Let $K=\operatorname{Sp}(p)\times\operatorname{Sp}(q)$. The complex coordinate algebra of the actual centralizer of $H$ in $K_{\mathbb C}$ is an integral domain. Its idempotents are zero and one, and its complex points separate its coordinate functions. No positive-rank hypothesis is required.

**Proof.** Partition the coordinates in each compact factor into the zero and one sets. The preceding matrix decomposition gives a symplectic factor on each zero set and a general-linear factor on each exterior positive half. Evaluate the original compact coordinate algebra on the integral parameter algebra of these four factors. Its matrix commutator equations vanish, so this homomorphism descends to the original centralizer quotient.

Apply the same block decomposition to the universal matrix of that quotient. Its symplectic and general-linear factors define a specialization from the parameter algebra back to the quotient. The composite fixes the universal defining matrix; the defining-coordinate extensionality theorem therefore makes this composite the identity. The descended homomorphism is injective. The original quotient consequently embeds in an integral domain and is itself integral. Since it is a finite-type complex algebra, reducedness gives point separation. The assertion about idempotents follows from $x(x-1)=0$. $\square$


**Corollary (the actual residual determinant weight).** Let the original compact rows, site cutoff, and grading $H$ be as in the preceding propositions, and suppose that an exterior site exists. The associated proper theta-stable parabolic admits a bottom-layer Cartan with the original compact Cartan inclusion, projection, tangent lift, positive compact roots, and normalized invariant form. Its noncompact determinant weight vanishes on the span of the retained compact Cartan coordinates.

**Proof.** The preceding centralizer theorem supplies connectedness and point separation for the actual compact Levi; the corresponding assertions for the ambient compact product were established earlier. Use the original compact-to-full Cartan equivalence for the inclusion and its inverse for the projection. The established tangent-lifting theorem gives the compact Cartan tangent map. The adapted positive full Cartan restricts to the original compact positive system, and the previously proved invariant-form identity identifies the two weight forms. These assertions construct the required bottom-layer Cartan. Its compact grading has precisely the prescribed zero and one coordinates. Apply the established trace-of-bracket theorem on the retained Cartan span. $square$


**Corollary (absence of exterior sites).** If every original site is at most $2a+1$, then the cutoff grading is zero, the residual parabolic and its Levi equal the whole original complexified Lie algebra, and their radical is zero. Conversely, the residual parabolic equals the whole Lie algebra only if no exterior site exists. These assertions include zero ranks.

**Proof.** Every grading coordinate is zero. The eigenspace decomposition therefore places the whole Lie algebra in degree zero and no vectors in positive degree. This gives the three asserted subalgebras. Conversely, an exterior site supplies a positive grading coordinate, and the previously established properness theorem excludes equality with the whole Lie algebra. $\square$


**Proposition (ordinary split tangent identities).** Let $s,m\in\mathbb N$, and let $d_1,\ldots,d_s\in\mathbb R$. On the positive quaternionic coordinates of $\operatorname{Sp}(s+m,s)$ pair the first $s$ coordinates with the negative coordinates, with coefficients $d_j$, and let $S$ be the resulting real off-diagonal element. Let $H=1\otimes S$ in the original complexified Lie algebra $\mathfrak g$, and let $\theta$ be the complexified Cartan involution. Then $\theta H=-H$, the real adjoint eigenspaces span $\mathfrak g$, and their nonnegative sum $\mathfrak q_H$ is a Lie subalgebra satisfying
$$
\mathfrak q_H+\mathfrak g^\theta=\mathfrak g,\qquad
\mathfrak q_H\cap\mathfrak g^\theta
 =\{X\in\mathfrak g^\theta:[H,X]=0\}.
$$
No nonzero-rank assumption is required.

**Proof.** In the defining complex symplectic coordinates, the upper block of $S$ is the Hermitian off-diagonal matrix with entries $d_j$ at the paired positive and negative positions; the lower block is its negative transpose. These matrices belong to the original real form, and the original Cartan involution negates them. Invariance of the Killing form makes $\operatorname{ad}H$ self-adjoint for the existing positive Cartan Hermitian form. The existing Hermitian spectral theorem gives the spanning assertion, and self-adjointness makes every eigenvalue real.

The bracket of vectors of adjoint degrees $r,t$ has degree $r+t$, so the nonnegative sum is a Lie subalgebra. The involution sends degree $r$ to degree $-r$. For a negative-degree vector $X$, write $X=-\theta X+(X+\theta X)$; the first term has positive degree and the second is fixed. This proves the tangent-sum identity. If a fixed vector belongs to the nonnegative sum, its bracket with $H$ belongs to the positive sum. Its involution is the negative of that bracket and belongs to the negative sum. Independence of distinct adjoint eigenspaces makes the bracket zero. The converse follows from the zero eigenspace. $\square$


**Corollary (the original rational ordinary parabolic).** The full algebraic compact stabilizer of $H$ acts on $\mathfrak q_H$ through the restriction of the original adjoint action. Its tangent inclusion takes values in $\mathfrak q_H$.

**Proof.** The original compact centralizer quotient fixes $H$ rationally. Restrict the original adjoint module to that quotient. The existing fixed-action eigenspace theorem makes every adjoint eigenspace a rational subrepresentation; take the sum over nonnegative real degrees. Differentiating the fixed-element equation shows that the compact stabilizer tangent commutes with $H$, so its image belongs to the zero eigenspace and hence to $\mathfrak q_H$. $\square$


**Corollary (the actual compact tangent intersection).** Let $C_H$ be the full algebraic centralizer of $H$ in the original complexified compact group. The image of its tangent inclusion is exactly $\mathfrak q_H\cap\mathfrak k$, where $\mathfrak k$ is the original compact Lie algebra. Thus every compact tangent vector in $\mathfrak q_H$ belongs to the tangent image of the compact group in the preceding rational parabolic pair.

**Proof.** Differentiating the rational stabilizer equation shows that every tangent vector of $C_H$ centralizes $H$; hence its image belongs to the asserted intersection. Conversely, a vector of the intersection centralizes $H$ by the preceding proposition. Lift this vector to the original compact tangent algebra. Its tangent functional annihilates every coefficient of the stabilizer equation. The product identity for tangent functionals then makes the functional annihilate the entire stabilizer ideal. Apply the existing tangent descent theorem for the actual surjective Hopf quotient, exactly as in Section 4. The descended tangent vector has the required original image. The prescribed inclusion identities give the final assertion. $\square$


The ordinary zero-grade Levi is the actual centralizer of the paired real split element. Its Lie projection is the existing root-space projection applied to the abelian algebra generated by that element. The zero and positive summands are rational under the full compact stabilizer, and the projection respects that rational action. The relative induction datum is constructed by the general Section 4 Levi-retraction theorem, with radical exactly the positive adjoint eigenspaces. The positive radical is defined over the original real form; the existing compact trace theorem therefore supplies the normalized half-density. The original defining pair representation and its finite-dimensional split-eigenspace representations are also constructed, with their prescribed Lie and full rational compact actions.


**Definition (homogeneous symmetric coefficient).** Let $(\mathfrak l,C)$ be an algebraic pair over $\mathbb C$, let $V$ be a finite-dimensional module for this pair, and let $S(V)$ denote the symmetric algebra of $V$. Let $\iota:V\to S(V)$ be the canonical linear map. The Euler derivation $E$ is the unique derivation satisfying $E(\iota(v))=\iota(v)$ for every $v\in V$. For every integer $n\geq0$, put
$$
S_n(V)=\{a\in S(V):E(a)=na\}.
$$

**Proposition.** The derivation extension of the $\mathfrak l$-action and the multiplicative extension of the rational $C$-coaction make $S(V)$ a module for the original algebraic pair. Each subspace $S_n(V)$ is preserved by both actions and is finite-dimensional.

**Proof.** Extend the coaction multiplicatively by the universal property of the symmetric algebra. Coassociativity and the counit identity follow by checking the two algebra homomorphisms on $\iota(V)$. Each endomorphism of $V$ extends uniquely to a derivation of $S(V)$; uniqueness on $\iota(V)$ proves preservation of Lie brackets. The differential and rational covariance identities likewise extend from $\iota(V)$ by the Leibniz rule. The Euler derivation commutes with the extended Lie action and intertwines the rational coaction, so its eigenspaces are stable under both actions. In any basis of $V$, the Euler derivation becomes $\sum_i X_i\partial/\partial X_i$. Its eigenspace with eigenvalue $n$ is precisely the space of homogeneous polynomials of degree $n$, which is finite-dimensional. $\square$

**Application to the ordinary quaternionic Levi.** Fix the regular split element already chosen independently of the weights and continuous exponents. Let $U_i$ be its actual two-dimensional defining line coefficients. For every family $\lambda_i\in\mathbb N$, the coefficient
$$
Z_\lambda=\bigotimes_{i=1}^s S_{\lambda_i}(U_i)
$$
with trivial residual coefficient is now constructed as a finite-dimensional module for the original ordinary Levi pair, including the empty family. The continuous trace character with parameters $x_i-\lambda_i/2$ is also constructed. Its compact character is trivial, and its differential on $X$ is
$$
\sum_{i=1}^s\left(x_i-\frac{\lambda_i}{2}\right)
\operatorname{tr}_{U_i}(\pi X),
$$
where $\pi$ is the actual Levi projection. The comparison of this pair coefficient with the prescribed quaternionic group representation, the selected residual representation, and the multiplicity-one assertion of Proposition 5.2 remain open.


**Proposition (literal symmetric tensors and the actual line coordinates).** Let $V$ be a finite-dimensional module for an algebraic pair, and let $S_n(V)$ be its homogeneous symmetric coefficient as defined above. For every $n\geq0$, there is a canonical linear equivalence
$$
\operatorname{Sym}^n V\simeq S_n(V)
$$
which sends the symmetric tensor of $v_1,\ldots,v_n$ to $\prod_{j=1}^n\iota(v_j)$. This equivalence intertwines every algebraic point of the full compact inducing group. Every prescribed linear equivalence $V\simeq W$ induces the corresponding symmetric coordinates on $S_n(V)$.

**Proof.** The universal property of symmetric tensors gives the product map. Evaluation at each linear functional agrees with the existing diagonal evaluation of symmetric tensors. The separation theorem for these evaluations proves injectivity. In a basis, every homogeneous monomial of degree $n$ is the product of $n$ linear generators, counted with multiplicity. Such monomials span the homogeneous subspace, so the product map is surjective. The rational coaction is multiplicative; hence the map intertwines the point actions on pure symmetric tensors, and therefore on their span. Applying the prescribed linear equivalence in every tensor factor gives the asserted coordinates. $\square$

**Application.** For each actual quaternionic defining line $U_i$, the prescribed two-dimensional coordinates now give
$$
S_k(U_i)\simeq\operatorname{Sym}^k\mathbb C^2.
$$
The inverse image of the original highest symmetric tensor is nonzero, including in degree zero. The chosen original split element acts on $U_i$ by $d_i$ and on $S_k(U_i)$ by $kd_i$. Its trace on $U_i$ is $2d_i$. Twisting by the already constructed trace character with parameter $x-k/2$ therefore changes this scalar to $kd_i+(x-k/2)2d_i=2xd_i$. This proves the required scalar compensation on the original chosen split element. It does not yet identify all the prescribed quaternionic Levi group maps.

**Proposition (actual ordinary reciprocity).** For the original quaternionic ordinary parabolic and its full compact split-element centralizer, evaluation at the identity is bijective on every compact intertwiner space of normalized ordinary induction, for every inducing coefficient and every inducing pair character.

**Proof.** The actual parabolic and original compact tangent algebras span the ambient Lie algebra, and their intersection is the actual compact inducing tangent algebra. The proved Section 4 ordinary reciprocity theorem therefore applies. $\square$


**Proposition (full compact point action on the actual line).** In the prescribed coordinates on the actual ordinary quaternionic defining line $U_i$, the homogeneous coefficient of degree $k$ has the literal action $\operatorname{Sym}^k(A_i(p))$ at every complex algebraic point $p$ of the full actual compact inducing group. Here $A_i(p)$ denotes the defining line action transported through the already prescribed two-dimensional coordinates. The compensated coefficient with parameter $x-k/2$ has this same compact point action for every $x\in\mathbb R$.

**Proof.** Apply the canonical symmetric-coordinate point identity to $U_i$ and its prescribed defining equivalence. The compensating pair character has compact value one. The Section 4 point-action formula for a character twist therefore leaves the compact action unchanged. $\square$

**Proposition (the prescribed compact product centralizes the original split element).** Let $s,m\in\mathbb N$, let $d_i\in\mathbb R$ for every $i\in\{1,\ldots,s\}$, and let $S$ be the original paired split element. Put $D=\operatorname{diag}(I_s,-I_s)$. For $g=(g_1,\ldots,g_s)\in\operatorname{Sp}(2,\mathbb C)^s$, let $L$ be its direct sum on the paired line coordinates. For every $T\in\operatorname{Sp}(2m,\mathbb C)$, the product with positive factor $L\oplus T$ and prescribed negative factor $DLD$ commutes with $S$. The resulting homomorphism into $\operatorname{Sp}(2(s+m),\mathbb C)\times\operatorname{Sp}(2s,\mathbb C)$ is injective, including when either rank is zero.

**Proof.** Reorder the original defining coordinates as the paired positive lines, the residual space, and the negative lines. In these prescribed coordinates, put $W=\operatorname{diag}(d_1,\ldots,d_s,d_1,\ldots,d_s)$. The compact product and split operator become
$$
\begin{pmatrix}L&0&0\\0&T&0\\0&0&DLD\end{pmatrix},\qquad
\begin{pmatrix}0&0&WD\\0&0&0\\DW&0&0\end{pmatrix}.
$$
The independent line factors commute with $W$, and $D^2=I$. Thus $L(WD)=(WD)(DLD)$ and $(DLD)(DW)=(DW)L$, which prove commutation. Injectivity follows from the injectivity of the independent line product, symplectic direct sum, and prescribed coordinate reordering. $\square$

**Corollary (points of the actual compact centralizer).** Let $C_S$ be the full algebraic centralizer of $S$ in the original complexified compact group, and let $\mathcal O(C_S)$ be its complex coordinate algebra. Every element of the prescribed product in the preceding proposition defines an algebra homomorphism $\mathcal O(C_S)\to\mathbb C$. The original defining matrix evaluated at this point is exactly the matrix of that prescribed product.

**Proof.** Apply the established evaluation homomorphism for the original compact product. By the preceding proposition, its defining matrix commutes with $S$. The matrix centralizer equations therefore belong to the kernel of this homomorphism. The established identification of their ideal with the ideal of the actual centralizer gives the asserted homomorphism from the quotient. The original defining matrix identity follows from the original compact product evaluation formula. $\square$

**Proposition (the original quaternionic compact line action).** Fix $s,m\in\mathbb N$ and the regular split parameters $d_i=i+1$, chosen independently of the symmetric degrees and real continuous exponents. Let $U_i$ be the actual defining eigenspace with eigenvalue $d_i$, let $E_i:U_i\simeq\mathbb C^2$ be its prescribed coordinates, and let $C_{i,k}:S_k(U_i)\simeq\operatorname{Sym}^k\mathbb C^2$ be the induced symmetric coordinates. For every $g=(g_1,\ldots,g_s,T)\in\operatorname{Sp}(1)^s\times\operatorname{Sp}(m)$, use the preceding centralizer point defined by its faithful complex defining matrices. Let $q_i$ be the norm-one quaternion corresponding to $g_i$ under the prescribed quaternionic line equivalence. On $U_i$, this point acts, in the coordinates $E_i$, by left multiplication by $q_i$. For every $k\geq0$ and $x\in\mathbb R$, the actual degree-$k$ symmetric coefficient, compensated by the trace parameter $x-k/2$, consequently acts in the coordinates $C_{i,k}$ by $\operatorname{Sym}^k(q_i)$.

**Proof.** The Section 4 coefficient-matrix identity expresses the actual defining point action as multiplication by the evaluated original defining matrix. The preceding block identity shows that its restriction to the $i$th defining eigenspace is exactly the $i$th rank-one symplectic matrix. The established faithful quaternionic defining coordinates identify this matrix action with left multiplication by $q_i$; since $|q_i|=1$, the normalized quaternionic line action agrees with this multiplication. Apply the established symmetric-coordinate point identity. Both definitions of the symmetric power agree on pure symmetric tensors and hence on their span. Finally, the compensating trace character has compact value one, so the Section 4 character-twist identity leaves this compact action unchanged. $\square$

**Corollary (the full actual compact inducing coefficient).** Let $\lambda_i\in\mathbb N$ for every $i\in\{1,\ldots,s\}$, and let $Z_\lambda$ be the actual finite inducing coefficient defined above. The prescribed symmetric line coordinates determine a linear equivalence
$$
C_\lambda:Z_\lambda\simeq\bigotimes_{i=1}^{s}\operatorname{Sym}^{\lambda_i}\mathbb C^2.
$$
For every $g\in\operatorname{Sp}(1)^s\times\operatorname{Sp}(m)$ and every family $x_i\in\mathbb R$, this equivalence intertwines the actual point action with the original external compact inducing coefficient. The inverse image under $C_\lambda$ of its distinguished highest tensor is cyclic for these compact points. The empty family is included.

**Proof.** Apply the existing tensor point-action identity successively to the finite ordered tensor product of actual line coefficients. The preceding proposition identifies each factor action. The canonical finite tensor equivalences give precisely the indexed tensor product displayed above; the empty tensor is $\mathbb C$. The previously proved cyclicity of the original external quaternionic compact coefficient therefore implies cyclicity of the inverse image of its highest tensor under $C_\lambda$. $\square$

**Corollary (the actual standard-module multiplicity reduction).** Let $N$ be the actual normalized ordinary induction datum constructed above, let $Z_\lambda$ be its finite symmetric inducing coefficient, and compensate the trace parameter on the $i$th line by $x_i-\lambda_i/2$. Let $S_{\lambda,x}$ be the resulting normalized standard module. For every rational representation $V$ of the original compact group, evaluation at the identity gives
$$
\dim_{\mathbb C}\operatorname{Hom}_{K_{\mathbb C}}(V,S_{\lambda,x})
=\dim_{\mathbb C}\operatorname{Hom}_{C_S}(V,Z_\lambda).
$$
Here the action of $C_S$ on $V$ is the restriction through the original compact-centralizer inclusion.

**Proof.** The actual tangent sum and tangent intersection proved above satisfy the hypotheses of the Section 4 ordinary reciprocity theorem. Apply its normalized parameter-evaluation isomorphism. The compensating trace character has compact value one, so the Section 4 character-twist identity identifies the inducing compact coefficient with $Z_\lambda$. $\square$

**Proposition (irreducibility for the full actual compact inducing group).** The nonzero rational $C_S$-representation $Z_\lambda$ has no proper nonzero rational subrepresentation. Every nonzero rational $C_S$-intertwiner from any representation to $Z_\lambda$ is surjective.

**Proof.** Every rational $C_S$-subrepresentation is stable under the prescribed compact product points. Under $C_\lambda$, its image is therefore invariant under the original external quaternionic compact coefficient, which was proved irreducible. The subrepresentation is consequently zero or all of $Z_\lambda$. The inverse image of the distinguished original highest tensor is nonzero. Finally, the image of a nonzero intertwiner is a nonzero rational subrepresentation, hence the whole coefficient. $\square$

**Proposition (the complex diagonal torus).** The prescribed coordinates $C_\lambda$ intertwine every point of $\operatorname{Sp}(2,\mathbb C)^s\times\operatorname{Sp}(2m,\mathbb C)$ with the tensor of the literal symmetric powers of its line matrices; the residual factor acts trivially. For units $z_i,w_j\in\mathbb C^\times$, let $p(z,w)$ be the actual centralizer point obtained by taking line matrices $\operatorname{diag}(z_i,z_i^{-1})$ and residual matrix $\operatorname{diag}(w_1,\ldots,w_m,w_1^{-1},\ldots,w_m^{-1})$. Put $h_\lambda=C_\lambda^{-1}(\bigotimes_i e_1^{\lambda_i})$. Then
$$
p(z,w)h_\lambda=\left(\prod_{i=1}^s z_i^{\lambda_i}\right)h_\lambda.
$$

**Proof.** The already proved defining-line matrix identity applies to every complex symplectic product point. Apply the symmetric-coordinate point identity in every factor, followed by the Section 4 tensor point-action theorem. The existing diagonal symplectic matrix theorem supplies the displayed torus points. Each first defining vector has eigenvalue $z_i$, so its degree-$\lambda_i$ symmetric tensor has eigenvalue $z_i^{\lambda_i}$. Multiplication of these eigenvalues gives the asserted character. $\square$

**Proposition (the actual one-factor highest line).** Fix $i$ and $k\geq0$. Let $p_i(2)$ be the point $p(z,w)$ with $z_i=2$ and every other torus coordinate equal to one. Its eigenspace with eigenvalue $2^k$ on the actual degree-$k$ line coefficient is precisely the line spanned by the prescribed highest symmetric tensor. In its tensor product with any complex vector space $V$, every vector with this eigenvalue has the form $h_{i,k}\otimes v$, where $v\in V$ and $h_{i,k}$ is that prescribed highest vector.

**Proof.** In symmetric tensors of the two defining basis vectors, the eigenvalue is the product of $k$ factors, each equal to $2$ or $2^{-1}$. If $r$ factors equal $2$, multiplication of this eigenvalue by $2^k$ gives $2^{2r}$. Equality with the highest eigenvalue therefore implies $2^{2r}=2^{2k}$, hence $r=k$. The Section 4 spanning-eigenvector theorem shows that the entire eigenspace is the stated line. Transport this equality through the prescribed symmetric coordinates. Tensoring over a field preserves the exact sequence whose middle kernel is this eigenspace. Its tensor kernel is consequently the tensor product of the stated line with $V$, which proves the final assertion. $\square$

**Corollary (the actual inducing character space).** With $p(z,w)$ and $Z_\lambda$ as above, define
$$
E_\lambda=\left\{v\in Z_\lambda:
 p(z,w)v=\left(\prod_{i=1}^s z_i^{\lambda_i}\right)v
 \text{ for all }z\in(\mathbb C^\times)^s,
 w\in(\mathbb C^\times)^m\right\}.
$$
Then $\dim_{\mathbb C}E_\lambda=1$, including when $s=0$.

**Proof.** For each $i$, the point $p_i(2)$ acts trivially on every other line coefficient and on the residual trivial coefficient. The preceding tensor eigenspace statement supplies precisely the one-factor hypothesis of the finite-tensor prescribed-line theorem from Section 4. That theorem places every simultaneous vector of the indicated eigenvalues in the image of a linear map $\mathbb C\to Z_\lambda$. Every vector of $E_\lambda$ satisfies these simultaneous conditions, so $\dim E_\lambda\leq1$. The vector $h_\lambda$ is nonzero and belongs to $E_\lambda$ by the established full torus character identity. Thus $\dim E_\lambda\geq1$, as required. $\square$

**Definition.** Let $r\geq1$, let $K=\operatorname{Sp}(r)$, and identify the complexification of $K$ with $\operatorname{Sp}_{2r}(\mathbb C)$ by the established defining-coordinate equivalence. For $z=(z_1,\ldots,z_r)\in(\mathbb C^\times)^r$, put
$$
t(z)=\operatorname{diag}(z_1,\ldots,z_r,z_1^{-1},\ldots,z_r^{-1}).
$$
If $V$ is a rational representation of this complexification and $\beta\in\mathbb Z^r$, define
$$
V_\beta^T=\{w\in V:t(z)w=z_1^{\beta_1}\cdots z_r^{\beta_r}w
\text{ for all }z\in(\mathbb C^\times)^r\}.
$$

**Proposition.** Let $V$ be an irreducible rational representation of the complexification of $K$. Let $v\in V$ be a nonzero highest-weight vector of integral weight $\beta\in\mathbb Z^r$, relative to the prescribed positive roots of the standard diagonal Cartan subalgebra. Then
$$
V_\beta^T=\mathbb Cv,
\qquad \dim_{\mathbb C}V_\beta^T=1.
$$

**Proof.** The existing symplectic diagonal-torus morphism, composed with the defining-coordinate equivalence, identifies the original compact torus with $t(z)$. The tangent dual to the $i$th Laurent exponent is the diagonal symplectic matrix with entries $1$ and $-1$ in the $i$th paired positions and zero elsewhere. The Laurent-character results from Section 4 therefore identify $V_\beta^T$ with the simultaneous eigenspace of these Cartan elements of eigenvalues $\beta_1,\ldots,\beta_r$. These elements form a basis of the Cartan subalgebra, so this simultaneous eigenspace is the differential weight space of weight $\beta$. The established irreducibility theorem for the differentiated original compact action and the existing highest-weight-space theorem identify this weight space with $\mathbb Cv$. Since $v\neq0$, the dimension is one. $\square$

**Definition.** Let $s\geq0$ and $m\geq0$. Put
$$
K_{\mathbb C}=\operatorname{Sp}_{2(s+m)}(\mathbb C)\times\operatorname{Sp}_{2s}(\mathbb C).
$$
For $z\in(\mathbb C^\times)^s$ and $w\in(\mathbb C^\times)^m$, let $t_+(z,w)$ be the standard symplectic diagonal whose first half is $(z_1,\ldots,z_s,w_1,\ldots,w_m)$, and let $t_-(z)$ be the standard symplectic diagonal whose first half is $(z_1,\ldots,z_s)$. The established defining-matrix identity identifies $(t_+(z,w),t_-(z))$ with the corresponding point of the actual compact inducing group.

**Proposition.** Let $U$ be a finite-dimensional irreducible rational representation of $K_{\mathbb C}$ with prescribed highest weight $(0^{s+m}\mid\lambda)$, where $\lambda\in\mathbb N^s$. Then the subspace
$$
E_\lambda^U=\left\{u\in U:
 (t_+(z,w),t_-(z))u=
 \left(\prod_{i=1}^s z_i^{\lambda_i}\right)u
 \text{ for every }z\in(\mathbb C^\times)^s,
 w\in(\mathbb C^\times)^m\right\}
$$
has complex dimension one.

**Proof.** If $s=0$, the prescribed highest weight is zero. The existing highest-weight uniqueness theorem identifies the differentiated original compact type with the one-dimensional trivial representation. The original compact group is connected, so the established theorem on rational equivariance of Lie intertwining maps identifies the full rational representation with the trivial representation. The character space is therefore all of $U$ and has dimension one.

Suppose that $s>0$. The established rational product decomposition writes $U$ as an external tensor product of irreducible representations of its two compact factors. The factor highest-weight theorem assigns highest weights $0$ and $\lambda$ to these two representations. Highest-weight uniqueness identifies the differentiated first factor with the one-dimensional trivial representation. Connectedness and the established theorem on rational equivariance of Lie intertwining maps show that this identification intertwines every original complex compact point. Consequently, $U$ is rationally equivalent to its second factor inflated along the second projection of $K_{\mathbb C}$.

The second component of the actual inducing torus point is exactly $t_-(z)$, independently of $w$. The preceding equivalence therefore identifies $E_\lambda^U$ with the highest-character space of the second factor. The preceding proposition shows that this space has dimension one. $\square$

**Definition.** Let $I$ and $Z$ be finite sets, let $R$ be a commutative real algebra, and let $d:I\to\mathbb R$. On the coordinates indexed by $I\sqcup I$, let $W$ be the diagonal matrix whose two entries labelled by $i$ are the image of $d(i)$ in $R$, and put $D=\operatorname{diag}(1,-1)$, with identity blocks indexed by $I$. Relative to the ordered decomposition
$$
R^{I\sqcup I}\oplus R^Z\oplus R^{I\sqcup I},
$$
define
$$
S=\begin{pmatrix}0&0&WD\\0&0&0\\DW&0&0\end{pmatrix}.
$$
Let $\ell:I\sqcup I\to I$ denote the map which forgets the choice of summand.

**Proposition.** Suppose that $d(i)\neq0$ for every $i\in I$ and that $i\mapsto d(i)^2$ is injective. Let $A$ be a square matrix on $R^{I\sqcup I}\oplus R^Z$, and let $N$ be a square matrix on $R^{I\sqcup I}$. If $\operatorname{diag}(A,N)$ commutes with $S$, then there exist square matrices $L$ on $R^{I\sqcup I}$ and $T$ on $R^Z$ such that
$$
\operatorname{diag}(A,N)=\operatorname{diag}(L,T,DLD),
\qquad L_{uv}=0\quad\text{whenever }\ell(u)\neq\ell(v).
$$

**Proof.** The square of $S$ is diagonal. Its entries are $d(i)^2$ on both copies of each line labelled by $i$ and zero on the residual space. A matrix commuting with $S$ commutes with $S^2$. The diagonal-centralizer theorem of Section 4 therefore makes every coefficient joining unequal squared weights vanish. This argument holds over every real algebra: a nonzero real weight difference has invertible image in $R$. Thus $A=\operatorname{diag}(L,T)$, and the asserted vanishing of the entries of $L$ follows from injectivity of the squared weights.

The matrix $L$ commutes with $W$, since $W$ is constant on each labelled line. The remaining off-diagonal block equation is $LWD=WDN$. Every diagonal entry of $W$ is invertible. Cancelling $W$ gives $LD=DN$. Since $D^2=1$, it follows that $N=DLD$. This proves the assertion. $\square$

**Corollary.** In the preceding proposition, suppose that $Z=J\sqcup J$ for a finite set $J$ and that $A$ and $N$ preserve the prescribed symplectic forms on their compact factors. Then the corresponding compact pair is obtained from independent matrices in $\operatorname{Sp}_2(R)^I$ and a residual matrix in $\operatorname{Sp}_{2|J|}(R)$, with negative factor $DLD$.

**Proof.** The existing symplectic direct-sum criterion implies that $L$ and $T$ preserve their respective symplectic forms. The vanishing just proved writes $L$ as the direct sum of its two-dimensional labelled-line matrices. Restricting the symplectic identity to each such summand shows that each line matrix belongs to $\operatorname{Sp}_2(R)$. The prescribed independent-line homomorphism reconstructs $L$ from these matrices. The negative factor is exactly $DLD$ by the proposition. $\square$

**Proposition.** Let $s,m\in\mathbb N$, let $H$ be the prescribed regular split element, and let $B$ be the coordinate algebra of its actual compact centralizer in $K_{\mathbb C}$. Write
$$
r:\mathcal O(K_{\mathbb C})\longrightarrow B
$$
for the defining quotient homomorphism. Let $R$ be a commutative complex algebra, with its induced real algebra structure. For every complex algebra homomorphism $p:B\to R$, there exist $g_1,\ldots,g_s\in\operatorname{Sp}_2(R)$ and $T\in\operatorname{Sp}_{2m}(R)$ such that
$$
p\circ r=\operatorname{ev}_{\iota(g_1,\ldots,g_s,T)}.
$$
Here $\iota$ is the prescribed compact product homomorphism: its positive factor is the direct sum of the labelled symplectic lines and the residual symplectic space, and its negative factor is the independent-line product conjugated by $D$. Evaluation at this $R$-valued compact point is denoted by $\operatorname{ev}$.

**Proof.** The defining quotient relations imply that the original compact defining matrix evaluated by $p\circ r$ commutes with $H$. The prescribed coordinate permutation identifies $H$ with the paired weighted split matrix of the preceding proposition. The fixed regular parameters are nonzero and have pairwise distinct squares. The preceding corollary therefore supplies the line matrices $g_i$ and the residual matrix $T$, with the exact prescribed negative sign conjugation. The resulting product point and $p\circ r$ agree on the original defining matrix. The established coordinate-extensionality theorem for the original compact product implies equality of these algebra homomorphisms. No reducedness assumption on $R$ is required. $\square$


**Proposition.** Retain the preceding notation, and let
$$
D=\mathcal O(\operatorname{Sp}_{2m,\mathbb C})\otimes_{\mathbb C}
  \bigotimes_{i=1}^s\mathcal O(\operatorname{Sp}_{2,\mathbb C}).
$$
The prescribed product homomorphism induces a complex algebra homomorphism
$\rho:B\to D$. There exists a complex algebra homomorphism $\sigma:D\to B$
such that $\sigma\circ\rho=\operatorname{id}_B$. In particular, $\rho$ is
injective, and complex points separate $B$.

**Proof.** The defining matrix of the independent symplectic product commutes
with the prescribed split element. The existing point-separation theorem for
finite tensors of coordinate algebras shows that its universal matrix kills
the defining centralizer ideal. Thus evaluation descends to $\rho$.
Apply the preceding proposition with $R=B$ and $p=\operatorname{id}_B$.
Its symplectic factors define $\sigma$. Naturality of the prescribed defining
matrix under change of coefficients and equality on the original defining
coordinates give $\sigma\circ\rho=\operatorname{id}_B$. Hence $\rho$ is
injective. If $b\in B$ vanishes at every complex point, then $\rho(b)$ vanishes
at every complex point of $D$. The existing finite-tensor point-separation
theorem gives $\rho(b)=0$, and injectivity gives $b=0$. $\square$

**Corollary.** Let $V$ and $W$ be rational representations of the actual
compact centralizer, and let $f:V\to W$ be a complex linear map. Then $f$ is
a rational intertwining map if and only if $f$ intertwines every point of the
prescribed complex product $\operatorname{Sp}_2(\mathbb C)^s\times
\operatorname{Sp}_{2m}(\mathbb C)$.

**Proof.** A rational intertwining map intertwines every complex point.
Conversely, every complex point of the actual centralizer is a prescribed
product point by the preceding exhaustion proposition. Thus the stated
condition holds at every complex point. Since complex points separate $B$,
the established rational point-separation criterion implies equality of the
two coaction maps. $\square$

**Proposition.** Let $T=(\mathbb C^\times)^n$, let $V$ be a rational representation
of $T$, and let $W$ be a complex vector space. Suppose that $e_t\in
\operatorname{End}_{\mathbb C}(W)$ is prescribed for every $t\in T$, and that
$f:V\to W$ is complex linear with $f(tv)=e_t f(v)$ for every $t\in T$ and
$v\in V$. Let $\chi:T\to\mathbb C$ and $w\in\operatorname{im}f$ satisfy
$e_t w=\chi(t)w$ for every $t\in T$. Then there exists $v\in V$ such that
$f(v)=w$ and $tv=\chi(t)v$ for every $t\in T$.

**Proof.** The existing compact-torus theorem makes the Laurent coordinate
algebra linearly reductive. Full complex diagonal evaluations separate this
algebra: the distinct integer rows give distinct multiplicative characters,
which are linearly independent. Consequently $V$ is completely reducible as
a representation of $T$. The subspace $\ker f$ is $T$-invariant, so choose
a $T$-invariant complement $C$. There is a unique $v\in C$ with $f(v)=w$.
For every $t\in T$, the vector $tv-\chi(t)v$ belongs both to $C$ and to
$\ker f$. It is therefore zero. $\square$

**Proposition.** Let $s,m\in\mathbb N$, let $\lambda\in\mathbb N^s$, and
let $U$ be an original compact type of highest weight
$(0^{s+m}\mid\lambda)$. Let $B$ be the coordinate algebra of the actual
compact centralizer of the prescribed regular split element, and let $Z$
be the actual inducing coefficient whose prescribed coordinates are
$\bigotimes_{i=1}^s\operatorname{Sym}^{\lambda_i}\mathbb C^2$ with trivial
residual symplectic action. Then
$$
\dim_{\mathbb C}\operatorname{Hom}_B(U,Z)\leq1.
$$
Every nonzero rational intertwining map $U\to Z$ is nonzero on every nonzero
vector of the source highest-character line.

**Proof.** Write $E_\lambda^U$ and $E_\lambda^Z$ for the simultaneous
character spaces of the prescribed line and residual diagonal tori, with
line character $\prod_i z_i^{\lambda_i}$ and trivial residual character.
Both spaces are one-dimensional by the preceding established results.
Fix $0\ne u\in E_\lambda^U$. Every rational intertwining map carries $u$
into $E_\lambda^Z$.

Suppose that $f:U\to Z$ is nonzero. The established rational irreducibility
of $Z$ makes $f$ surjective. Choose $0\ne y\in E_\lambda^Z$. If $s>0$,
the established negative-factor equivalence identifies $U$ with its
original negative symplectic factor; the positive factor acts trivially.
Restriction to its original Cartan torus is a rational Laurent
representation. The preceding proposition lifts $y$ to a vector
$x\in E_\lambda^U$. Since $E_\lambda^U=\mathbb C u$, the identity
$f(x)=y\ne0$ implies $f(u)\ne0$. If $s=0$, the original highest weight is
zero, and the established zero-highest-weight theorem makes $U$
one-dimensional. The same conclusion follows immediately.

Thus evaluation $f\mapsto f(u)$ is an injective complex linear map from
$\operatorname{Hom}_B(U,Z)$ to the one-dimensional space $E_\lambda^Z$.
This proves both assertions. $\square$

**Corollary.** For every real continuous parameter $x$, let $S_x$ be the
actual normalized ordinary standard module induced from $Z$ with the
prescribed compensating trace character. Then $[S_x:U]\leq1$.

**Proof.** The established Section 4 Frobenius-reciprocity theorem identifies
the compact multiplicity with $\dim_{\mathbb C}\operatorname{Hom}_B(U,Z)$.
Apply the preceding proposition. $\square$

**Remark.** These assertions establish an upper bound. They do not establish
the existence of a nonzero branching map, which is still required for the
equality $[S_x:U]=1$ in Proposition 5.2.

**Lemma.** Let $I$ be a finite set and let
$$
\mathfrak l=\bigoplus_{i\in I}\mathfrak{sl}_2(\mathbb C).
$$
Every finite-dimensional complex $\mathfrak l$-module is completely reducible.

**Proof.** We quote the established rank-one complete-reducibility theorem.
It suffices to prove the following standard invariant-vector criterion: if
$V$ is finite-dimensional and $N\subsetneq V$ is a submodule containing
$[\mathfrak l,V]$, then an invariant vector lies outside $N$.

Take invariants successively in the factors. Suppose that the invariants of
the factors already considered contain a vector outside $N$. Every remaining
factor preserves this invariant subspace, since distinct factors commute.
Its intersection with $N$ is proper, and the remaining factor carries the
invariant subspace into that intersection. Rank-one complete reducibility
therefore supplies a vector outside the intersection invariant under the
next factor. The new vector remains invariant under all earlier factors.
After every factor has been considered, the resulting vector is annihilated
by every summand of $\mathfrak l$, hence by $\mathfrak l$. This proves the
criterion. The empty family is included. $\square$

**Lemma.** Let $V$ be a finite-dimensional completely reducible module over
a complex Lie algebra $\mathfrak l$. Fix a family $(H_j)_{j\in J}$ in
$\mathfrak l$ and scalars $(\chi_j)_{j\in J}$. Suppose that the joint weight space
$$
E_\chi=\{v\in V:[H_j,v]=\chi_jv\text{ for every }j\in J\}
$$
is one-dimensional. For every $0\ne u\in E_\chi$, the Lie submodule generated
by $u$ is irreducible.

**Proof.** Let $S$ denote the submodule generated by $u$, and let $T$ be a
nonzero submodule of $S$. Complete reducibility gives an equivariant projection
$p:S\to T$. Since $u$ generates $S$, the identity $p(u)=0$ would imply $p=0$,
contrary to $p|_T=\operatorname{id}_T$. Thus $p(u)\ne0$. Equivariance implies
$p(u)\in E_\chi=\mathbb C u$, so $p(u)=cu$ for a nonzero scalar $c$. Hence
$u\in T$. Since $u$ generates $S$, it follows that $T=S$. $\square$

**Proposition.** Let $r>0$, let $\eta$ be an original rational compact type
of the compact symplectic group of rank $r$, and suppose that $\eta$ has
the prescribed integral highest weight $\beta\in\mathbb Z^r$. Restrict its
differentiated action to the copies of $\mathfrak{sl}_2(\mathbb C)$ given by
the original long-root triples. Then the original highest-character line
generates an irreducible constituent for the direct sum of these factors.

**Proof.** The established long-root bracket identities define the individual
$\mathfrak{sl}_2$ homomorphisms. Their matrix coefficients lie on distinct
symplectic coordinate lines, so different factors commute. The standard
direct-sum homomorphism therefore gives the restricted action. The first
lemma makes this restricted action completely reducible. The Cartan elements
of the long-root triples are exactly the original diagonal Cartan axes.
Their joint weight space of weight $\beta$ is the established one-dimensional
original highest-character space. Apply the preceding lemma to a nonzero
vector in that line. $\square$

**Remark.** This proposition establishes irreducibility of an actual source
constituent. Its identification with the literal external tensor of symmetric
powers, and the required rational intertwining map to the actual inducing
coefficient, remain to be established.


**Proposition.** Let $I$ be a finite set and put
$\mathfrak g=\bigoplus_{i\in I}\mathfrak{sl}_2(\mathbb C)$.
Write $E_i,F_i,H_i$ for its standard generators. Let $V$ and $W$ be
irreducible $\mathfrak g$-modules, and let $u\in V$ and $v\in W$ be nonzero.
Suppose that there is a function $\lambda:I\to\mathbb C$ such that, for
every $i\in I$, $H_i u=\lambda_i u$, $H_i v=\lambda_i v$, and
$E_i u=E_i v=0$. Then there is a $\mathfrak g$-module isomorphism
$e:V\to W$ satisfying $e(u)=v$.

**Proof.** Let $\mathfrak n$ be the span of the commuting elements $F_i$,
and put $H=\sum_i H_i$. Then $[H,X]=-2X$ for every $X\in\mathfrak n$.
Let $\mathfrak b$ consist of the elements $X\in\mathfrak g$ for which
there exists $c\in\mathbb C$ such that $Xu=cu$ and $Xv=cv$. This is a Lie
subalgebra containing every $E_i$ and $H_i$. The standard basis of each
summand gives $\mathfrak n+\mathfrak b=\mathfrak g$. The established
highest-weight uniqueness theorem now gives the stated normalized
isomorphism. $\square$

**Corollary.** In the preceding proposition concerning an original compact
symplectic type of highest weight $\beta$, the highest-character vector
$u$ may be chosen so that $H_i u=\beta_i u$ and $E_i u=0$ for every
independent long-root factor.

**Proof.** The Cartan elements are the original diagonal axes. The original
positive simple-root inequalities imply positivity of every Cartan
coordinate. Hence every positive long root belongs to the original
positive-root subalgebra and annihilates the highest vector. $\square$

**Proposition.** Let $B$ be a complex bialgebra whose complex algebraic
points separate its elements, and let $V$ be a finite-dimensional rational
$B$-comodule. For every integer $n\geq0$, the literal symmetric tensor
power $\operatorname{Sym}^n V$ has a rational coaction such that its canonical
inclusion into $\operatorname{Sym}V$ is colinear. Every complex algebraic
point acts by the $n$-th symmetric power of its action on $V$.

**Proof.** Extend the coaction on $V$ multiplicatively to the symmetric
algebra. Its action at each complex point preserves the image of
$\operatorname{Sym}^n V$, since a product of $n$ linear generators is sent
to the product of their images. Separation by algebraic points makes this
image a subcomodule. Transport its coaction along the established injective
symmetric-tensor inclusion. Naturality of that inclusion gives the asserted
pointwise formula. $\square$


**Proposition.** For every integer $k\geq0$, the literal space
$\operatorname{Sym}^k\mathbb C^2$ carries the original rational compact
quaternionic line representation. Its action at a complex symplectic
point is the $k$-th symmetric power of the prescribed defining matrix.
This rational representation is simple. Under the prescribed long-root
$\mathfrak{sl}_2$ action it is irreducible, and the tensor
$v_k=(1,0)^{\odot k}$ is nonzero and satisfies $H v_k=kv_k$ and $E v_k=0$.

**Proof.** Transfer the established rational defining action to the ordered
pair of complex coordinates and apply the rational symmetric-power
construction. The formula at complex points follows from the established
defining matrix identity. On the original compact quaternionic group this
is exactly the previously proved irreducible line coefficient; hence every
rational subrepresentation is zero or the whole space. The complexified
original compact coordinate algebra is connected, so rational simplicity
implies irreducibility under its tangent algebra. The prescribed long-root
triple spans the rank-one symplectic tangent algebra, giving irreducibility
for the stated $\mathfrak{sl}_2$ action. The differential on the symmetric
algebra is the derivation extending the defining differential. Therefore
an eigenvector of eigenvalue $c$ has pure $k$-th symmetric tensor of
eigenvalue $kc$. Apply this with $c=1$ for $H$ and $c=0$ for $E$.
Nonvanishing is the established diagonal symmetric-tensor pairing. $\square$

**Corollary.** Let $s\geq0$ and let $\lambda_1,\ldots,\lambda_s$ be
nonnegative integers. The literal tensor
$\bigotimes_{i=1}^s\operatorname{Sym}^{\lambda_i}\mathbb C^2$ has commuting
prescribed $\mathfrak{sl}_2$ actions on its factors. Its distinguished
tensor $v=\bigotimes_i v_{\lambda_i}$ is nonzero and satisfies
$H_i v=\lambda_i v$ and $E_i v=0$ for every $i$.

**Proof.** Separate one tensor factor by the established tensor-product
equivalence and take its rational action with trivial action on the
complement. Naturality and the tensor product rule show that differentiation
acts on that factor alone. Distinct factor actions commute. The preceding
proposition and multilinearity give the asserted identities, while the
tensor product of the established nonzero line vectors is nonzero. The
same argument includes the empty tensor, which is $\mathbb C$. $\square$


**Proposition.** Let $r>0$, let $\lambda\in\mathbb N^r$, and let $V$
be an original irreducible rational compact symplectic representation of
highest weight $\lambda$. Restrict its differential to the prescribed
independent long-root factors
$\mathfrak g=\bigoplus_{i=1}^r\mathfrak{sl}_2(\mathbb C)$.
Give $W=\bigotimes_{i=1}^r\operatorname{Sym}^{\lambda_i}\mathbb C^2$
the prescribed independent-factor action. There are a nonzero highest
vector $u\in V$ and a nonzero $\mathfrak g$-module homomorphism
$f:V\to W$ such that $f(u)=\bigotimes_i v_{\lambda_i}$.

**Proof.** First, $W$ is irreducible as a $\mathfrak g$-module. Indeed, a
$\mathfrak g$-stable subspace is stable under the full tangent algebra of
each original compact quaternionic line, since its prescribed long-root
triple is surjective. Connectedness makes the subspace rationally stable
under each such factor. The coordinate factors generate the finite product,
so the subspace is invariant under the original external compact tensor
representation. The established irreducibility of that representation
therefore proves the claim. This argument also applies to the empty tensor.

Choose the established original highest vector $u$, whose cyclic
$\mathfrak g$-submodule $S$ is irreducible. The vectors $u\in S$ and
$\bigotimes_i v_{\lambda_i}\in W$ are nonzero primitive vectors of the
same joint weight. The established normalized highest-weight uniqueness
theorem gives an isomorphism $F:S\to W$ sending one to the other.
Complete reducibility gives a $\mathfrak g$-equivariant projection
$p:V\to S$ that restricts to the identity on $S$. Set $f=F\circ p$.
Then $f(u)=\bigotimes_i v_{\lambda_i}\ne0$, so $f\ne0$. $\square$

**Remark.** The proposition concerns the independent long-root Lie algebra
action. Rational equivariance for the actual compact inducing subgroup,
with its prescribed negative-factor sign conjugation, remains to be proved.


**Proposition.** Let $r>0$, let $\lambda\in\mathbb N^r$, and let $V$
be an original irreducible rational compact symplectic representation of
highest weight $\lambda$. Put
$W=\bigotimes_{i=1}^r\operatorname{Sym}^{\lambda_i}\mathbb C^2$.
Let $j:\operatorname{Sp}(1,\mathbb C)^r\to\operatorname{Sp}(r,\mathbb C)$
be the prescribed independent coordinate-line inclusion, and let
$S=\operatorname{diag}(I_r,-I_r)$. There is a nonzero complex-linear map
$f:V\to W$ satisfying, for every $g=(g_i)$ and every $v\in V$,
$$
f\bigl(\rho(Sj(g)S)v\bigr)
=\left(\bigotimes_i\operatorname{Sym}^{\lambda_i}(g_i)\right)f(v),
$$
where $\rho$ is the action of all complex algebraic points of the original
rational compact representation.

**Proof.** The original defining matrix identifies its complex point group
with the prescribed complex symplectic group. Pullback along each coordinate
line is an algebra homomorphism preserving multiplication and the identity
on points. Since the original rank-one complex points separate their
coordinate algebra, this pullback preserves the counit and comultiplication.
Its differential is exactly the established long-root inclusion, as follows
from the defining matrix identity on each standard rank-one basis vector.
The preceding normalized Lie intertwiner is therefore rationally equivariant
for each coordinate line by original rank-one connectedness. The coordinate
factors generate their finite product, so the same map intertwines every
complex point of the full product. This last deduction is the existing
finite-product argument from Section 4.

Finally, put $Q=iS\in\operatorname{Sp}(r,\mathbb C)$. Since $S^2=I$,
$Q(Sj(g)S)=j(g)Q$. If $f_0$ is the preceding intertwiner for $j$, set
$f=f_0\circ\rho(Q)$. Then the displayed identity follows from the group
law. The operator $\rho(Q)$ is invertible, so $f\ne0$. $\square$


**Proposition.** Let $s,m\in\mathbb N$, put
$K=\operatorname{Sp}(s+m)\times\operatorname{Sp}(s)$, and let
$\lambda\in\mathbb N^s$. Let $V_\delta$ be an irreducible rational
$K$-representation of highest weight $(0^{s+m}\mid\lambda)$. Let
$L=\operatorname{Sp}(m)\times\operatorname{Sp}(1)^s$ be the prescribed
compact subgroup of the ordinary residual Levi, and let
$Z_\lambda=\bigotimes_{i=1}^s\operatorname{Sym}^{\lambda_i}\mathbb C^2$,
with trivial residual action. Then
$$
\dim_{\mathbb C}\operatorname{Hom}_L(V_\delta,Z_\lambda)=1.
$$
Consequently, the actual normalized ordinary standard module defined above
has compact multiplicity one at $\delta$ for every $x\in\mathbb R^s$.

**Proof.** If $s>0$, the original zero-left-factor theorem identifies
$V_\delta$ with the negative compact factor of highest weight $\lambda$.
Compose this identification with the preceding nonzero intertwiner for the
prescribed sign-conjugate product inclusion and the inverse of the established
tensor coordinates of the actual inducing coefficient. The existing
product-point criterion gives full rational $L$-equivariance. If $s=0$,
zero-highest-weight triviality identifies $V_\delta$ with $\mathbb C$;
the empty inducing tensor is also $\mathbb C$. Thus the rational Hom space
is nonzero in every rank. Its dimension is at most one by the established
highest-character calculation, so its dimension equals one. The compact
multiplicity in normalized ordinary induction equals this dimension by the
Section 4 Frobenius reciprocity theorem. This completes the proof. $\square$


**Proposition.** Let $s,m\in\mathbb N$, let $T=(\mathbb C^\times)^s$,
and put $G=\operatorname{Sp}(s+m,\mathbb C)\times\operatorname{Sp}(s,\mathbb C)$.
The homomorphism $T\to G$ whose two components have diagonal coordinates
$(z_1,\ldots,z_s,1,\ldots,1)$ and $(z_1,\ldots,z_s)$ is a rational
restriction of the original compact product. At every $z\in T$, its point
in the original compact group equals the actual inducing diagonal point
with residual coordinates equal to one.

**Proof.** The established complexified product coordinate equivalence
preserves the bialgebra structure: its algebra homomorphism is multiplication
composed with the tensor product of the two factor inclusions. On character
lattices, inclusion of the first torus coordinates restricts an integer
row to its first $s$ entries. The induced homomorphism of Laurent coordinate
algebras preserves counit and comultiplication, and its evaluation is
$(z_1,\ldots,z_s,1,\ldots,1)$. Apply these maps to the two existing compact
Cartan restrictions and combine them by the product coordinate equivalence.
The established identities for the left and right factors of each actual
inducing diagonal point identify the resulting point on both factors.
Equality follows on pure tensors, hence on the product coordinate algebra.
This completes the proof. $\square$


**Proposition.** Let $s,m\in\mathbb N$, let $\lambda\in\mathbb N^s$, and let
$V$ be an original irreducible rational compact representation of
$\operatorname{Sp}(s+m)\times\operatorname{Sp}(s)$. Suppose that there is a
nonzero rational map from its actual inducing compact restriction to
$Z_\lambda=\bigotimes_{i=1}^s\operatorname{Sym}^{\lambda_i}\mathbb C^2$,
with trivial residual action. Then $V$ contains a nonzero vector $v$ such that
$$
j(z)v=\left(\prod_{i=1}^s z_i^{\lambda_i}\right)v
\qquad\text{for every }z\in(\mathbb C^\times)^s,
$$
where $j$ is the shared torus inclusion of the preceding proposition.

**Proof.** The established irreducibility of the actual compact coefficient
makes the nonzero map surjective. Let $w\ne0$ be its prescribed highest
symmetric tensor, transported through the actual coefficient coordinates.
The actual inducing torus acts on $w$ by $\prod_i z_i^{\lambda_i}$. The
preceding rational torus restriction and its point identity make the
surjective map equivariant for the rational Laurent torus. The existing
character-lifting theorem therefore supplies a preimage $v$ of $w$ with the
same character. Since $w\ne0$, also $v\ne0$. This completes the proof. $\square$

The differential of the $i$th shared torus coordinate is the $i$th compact
Cartan coordinate in each factor. Indeed, pullback to the two factors is
respectively the first-coordinate torus restriction and the identity torus
restriction. On a Laurent monomial the corresponding tangent functional
extracts the $i$th exponent. The established compact Cartan tangent identity
then gives the asserted two coordinate Cartan elements.


**Proposition.** Let $s,m\in\mathbb N$, and let $V_1,V_2$ be rational
representations of the two original compact symplectic factors. Let
$\beta\in\mathbb Z^s$ and let $w\in V_1\otimes_{\mathbb C}V_2$ have
shared torus character $z\mapsto\prod_i z_i^{\beta_i}$. For $r,j\in\mathbb N$,
write $H_{r,j}$ for the symplectic Cartan element whose first $j$ coordinates
are one and whose remaining coordinates are zero. Then, for every $j\le s$,
$$
\bigl(d\rho_1(H_{s+m,j})\otimes1+1\otimes d\rho_2(H_{s,j})\bigr)w
=\left(\sum_{i<j}\beta_i\right)w.
$$

**Proof.** The shared torus character determines the Laurent coaction of
$w$. Applying the $i$th exponent functional gives the eigenvalue $\beta_i$.
By the proved two-factor tangent identities and the existing tensor
differential theorem of Section 4, this differential is the sum of the two
$i$th coordinate Cartan actions. Sum these identities over $i<j$. The
coordinate Cartan sums are $H_{s+m,j}$ and $H_{s,j}$, respectively; this
follows by evaluating each coordinate, including the residual coordinates
in the first factor. This completes the proof. $\square$

**Corollary.** Suppose an original compact type admits a nonzero rational
map to the actual inducing coefficient of highest row $\lambda$, and fix
any rational decomposition of that type as a tensor of its two compact
factors. Then the factor tensor contains a nonzero vector satisfying the
preceding prefix identities with $\beta=\lambda$.

**Proof.** The established character-lifting theorem gives a nonzero
vector of shared character $\lambda$ in the original compact type. Pull
this vector back through the rational tensor isomorphism. Naturality of
rational point actions preserves its character, and injectivity preserves
nonvanishing. Apply the preceding proposition. $\square$


**Proposition.** Let $s,m\in\mathbb N$, let $\lambda\in\mathbb N^s$ be
decreasing, and suppose $\lambda_i\le2m+1$ for every $i$. Let $V_\delta$
be an original compact type with highest natural rows
$\xi\in\mathbb N^{s+m}$ and $\zeta\in\mathbb N^s$. Suppose there is a
nonzero rational map from its actual inducing compact restriction to
$Z_\lambda$. Then
$$
\left\|(0\mid\lambda)+2\rho_c\right\|^2
\le \left\|(\xi\mid\zeta)+2\rho_c\right\|^2.
$$

**Proof.** The general rational product theorem decomposes $V_\delta$ into
its two original compact factor types, including empty factors. The
preceding actual quotient theorem supplies a nonzero vector in their tensor
product with the diagonal prefix eigenvalues of $\lambda$. If $s>0$, both
compact factors have positive rank. The established highest-weight factor
theorem identifies their highest rows with $\xi$ and $\zeta$. Their original
rational irreducibility gives irreducibility under the standard complex
symplectic Lie algebras. Apply the existing diagonal weight theorem to the
prefix vector and then the established residual norm comparison. All tail
terms in the first row are retained. If $s=0$, the prefix inequality has only
the empty prefix and is immediate; the same residual norm theorem gives the
result directly. This completes the proof. $\square$
