---
id: classical_fpp.bernstein_compact_shapiro
title: Compact multiplicities over the inducing Lie algebra
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.bernstein_compact_incoming
- classical_fpp.lie_induction_shapiro
- classical_fpp.lie_restriction_induction
- classical_fpp.normalized_hermitian_factorization
source:
  spans:
  - artifact: proof-classicalfpp-bernsteincompactshapiro
    locator: ClassicalFPP.PairHecke.bernsteinCompactHomIsoInducedDerivedCoinvariant
  - artifact: proof-classicalfpp-compactbottomlayershapiro
    locator: ClassicalFPP.ProperThetaStableParabolic.compactBottomLayer_compactHomIsoDerivedCoinvariant
  - artifact: proof-classicalfpp-compactbottomlayerhomology
    locator: ClassicalFPP.ProperThetaStableParabolic.compactBottomLayer_compactHomIsoRelativeHomology
  - artifact: proof-classicalfpp-compactoppositeleviquotient
    locator: ClassicalFPP.ProperThetaStableParabolic.compactOppositeRelativeHomology_isZero_above_degree
  - artifact: proof-classicalfpp-compactoppositenilradicalcoaction
    locator: ClassicalFPP.ProperThetaStableParabolic.compactOppositeLeviQuotientRadicalEquiv_colinear
  - artifact: proof-classicalfpp-compactoppositenilradicalchains
    locator: ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalChainIso
  - artifact: proof-classicalfpp-compactoppositenilradicalhomology
    locator: ClassicalFPP.ProperThetaStableParabolic.compactBottomLayer_compactHomIsoNilradicalHomology
  - artifact: proof-classicalfpp-compactoppositenilradicalhomology
    locator: ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradical_trace_ad_eq_zero
  - artifact: proof-classicalfpp-compacttopliehomology
    locator: ClassicalFPP.LieCochain.compactTopHomologyIso
  - artifact: proof-classicalfpp-compactoppositetophomology
    locator: ClassicalFPP.ProperThetaStableParabolic.compactBottomLayer_compactHomIsoTopInvariants
  - artifact: proof-classicalfpp-compactoppositetophomology
    locator: ClassicalFPP.ProperThetaStableParabolic.compactBottomLayer_compactHomIsoFactoredInvariants
  - artifact: proof-classicalfpp-pairfinitedualcoinvariants
    locator: ClassicalFPP.PairModule.finiteDualSubalgebraInvariantsEquiv
  - artifact: proof-classicalfpp-compactbottomlayerlevimultiplicity
    locator: ClassicalFPP.ProperThetaStableParabolic.compactBottomLayer_compactHomIsoLeviHom
  - artifact: proof-classicalfpp-compactoppositecoinvariantdual
    locator: ClassicalFPP.ProperThetaStableParabolic.compactOppositeTypeCoinvariantDualHom
  - artifact: proof-classicalfpp-compactbottomlayerdeterminantcancellation
    locator: ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerNormalizedCoefficientEquiv_colinear
  - artifact: proof-classicalfpp-parabolicdeterminantcancellation
    locator: ClassicalFPP.ProperThetaStableParabolic.radicalDeterminantCancellationEquiv_colinear
  - artifact: proof-classicalfpp-noncompactradicalcoaction
    locator: ClassicalFPP.ProperThetaStableParabolic.radical_det_mul_compactOpposite_det
  - artifact: proof-classicalfpp-compactbottomlayerhermitiancoefficient
    locator: ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerNormalizedCoefficient_isometry
  - artifact: proof-classicalfpp-compactbottomlayerhermitiancoefficient
    locator: ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerCoefficientTargetForm_atPoint
  - artifact: proof-classicalfpp-compactoppositedeterminanthermitian
    locator: ClassicalFPP.ProperThetaStableParabolic.compactOpposite_det_conjugate_mul
  - artifact: proof-classicalfpp-cartanhermitianform
    locator: ClassicalFPP.CartanPair.cartanHermitianForm_atPoint
  - artifact: proof-classicalfpp-compactleviquotientsplit
    locator: ClassicalFPP.ProperThetaStableParabolic.compactLeviQuotientSplit
  - artifact: proof-classicalfpp-compactlevivolumenormalization
    locator: ClassicalFPP.ProperThetaStableParabolic.compactLeviNormalizedDualDeterminant_pair
  - artifact: proof-classicalfpp-compactlevinormalizedcontraction
    locator: ClassicalFPP.ProperThetaStableParabolic.compactLeviNormalizedContraction_coefficient
  - artifact: proof-classicalfpp-compactrelativedualityterm
    locator: ClassicalFPP.LieCochain.compactRelativeDualityTerm_projection
  - artifact: proof-classicalfpp-compactlevioppositevolume
    locator: ClassicalFPP.ProperThetaStableParabolic.compactLeviOppositeContraction_coefficient
  - artifact: proof-classicalfpp-compactrelativehomologyduality
    locator: ClassicalFPP.LieCochain.compactRelativeHomologyIsoCohomology_apply_cycle
  - artifact: proof-classicalfpp-pairhermitianhomologyevaluation
    locator: ClassicalFPP.PairHecke.bernsteinDerivedHermitianDualIsoCohomology_evaluation
  - artifact: proof-classicalfpp-derivedhermitianevaluation
    locator: ClassicalFPP.PairHecke.derivedHermitianComparison_compactGenerator_eventually
  - artifact: proof-classicalfpp-externalbottomlayeridentity
    locator: ClassicalFPP.fullParabolicBottomLayerStatement
  - artifact: proof-classicalfpp-derivedhermitianformevaluation
    locator: ClassicalFPP.PairHecke.exists_bernsteinDerivedFormMap_compactGenerator_evaluation
  - artifact: proof-classicalfpp-compactfinitetypecuts
    locator: ClassicalFPP.CompactHecke.inverseCut_eventually_id_on_finiteType
  - artifact: proof-classicalfpp-derivedhermitiancompacttypeevaluation
    locator: ClassicalFPP.PairHecke.exists_bernsteinDerivedFormMap_compactType_eventually
  - artifact: proof-classicalfpp-homologycomparisoncycles
    locator: ClassicalFPP.homologyComparisonIso_cycles
  - artifact: proof-classicalfpp-relativepaircoinvariantcycles
    locator: ClassicalFPP.LieCochain.relativePairCoinvariantHomologyIso_apply_cycle
  - artifact: proof-classicalfpp-bernsteincompactcyclerepresentatives
    locator: ClassicalFPP.PairHecke.exists_bernsteinCompactHomIsoRelativeHomology_cycle
  - artifact: proof-classicalfpp-relativepairtensorevaluation
    locator: ClassicalFPP.LieCochain.relativePairTensorCochainIso_inv_duality_projection
  - artifact: proof-classicalfpp-relativepaircoinvariantcycles
    locator: ClassicalFPP.LieCochain.relativePairCoinvariantHomologyIso_hom_eq_of_lift
  - artifact: proof-classicalfpp-relativepaircoinvariantchainiso
    locator: ClassicalFPP.LieCochain.relativePairTensorCoinvariantChainIso_inv_tmul
  - artifact: proof-classicalfpp-relativepairarbitrarytensorcoherence
    locator: ClassicalFPP.LieCochain.relativePairCoinvariantHomologyIso_tensor_assoc
  - artifact: proof-classicalfpp-zuckermanrelativecocycleevaluation
    locator: ClassicalFPP.LieCochain.exists_zuckermanCompactHomIsoRelativeCohomology_cocycles
  - artifact: proof-classicalfpp-complementarycycles
    locator: ClassicalFPP.complementaryCyclesMap_homologyπ
  - artifact: proof-classicalfpp-compactrelativedualitycycles
    locator: ClassicalFPP.LieCochain.compactRelativeDualityCyclesMap_homologyπ
  - artifact: proof-classicalfpp-compactleviuntwistedcycles
    locator: ClassicalFPP.ProperThetaStableParabolic.compactLeviUntwistedDualityCyclesMap_homologyπ
  - artifact: proof-classicalfpp-bernsteinzuckermanmiddlecocycles
    locator: ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_counit_ext
  - artifact: proof-classicalfpp-hermitiantransposecochains
    locator: ClassicalFPP.PairModule.hermitianTransposeCochainIso_naturality
  - artifact: proof-classicalfpp-hermitianexttranspose
    locator: ClassicalFPP.PairModule.hermitianExtTransposeEquiv_mk₀
  - artifact: proof-classicalfpp-hermitianextnaturality
    locator: ClassicalFPP.PairModule.hermitianExtTransposeEquiv_naturality_left
  - artifact: proof-classicalfpp-hermitianextresolutionindependence
    locator: ClassicalFPP.PairModule.hermitianExtTransposeEquiv_resolution
  - artifact: proof-classicalfpp-hermitianextcomplexcocycles
    locator: ClassicalFPP.PairModule.exists_hermitianExtTranspose_complex_cocycle
  - artifact: proof-classicalfpp-bernsteinzuckermanhermitiancocycles
    locator: ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_hermitian_cocycles
  - artifact: proof-classicalfpp-derivedhermitiantransposeevaluation
    locator: ClassicalFPP.PairHecke.exists_bernsteinDerivedFormMap_compactType_transpose
  - artifact: proof-classicalfpp-hermitianextscalars
    locator: ClassicalFPP.PairModule.hermitianExtTransposeEquiv_smul
  - artifact: proof-classicalfpp-derivedhermitianextreciprocity
    locator: ClassicalFPP.PairHecke.derivedHermitianExtEvaluation_formMap
  - artifact: proof-classicalfpp-bernsteinzuckermanhermitiancocycles
    locator: ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_determinant_ext_pairing
  - artifact: proof-classicalfpp-pairhermitiantensortranspose
    locator: ClassicalFPP.PairModule.tensorHermitianTranspose_evaluation
  - artifact: proof-classicalfpp-pairhermitiantensorequiv
    locator: ClassicalFPP.PairModule.tensorHermitianTransposeAddEquiv
  - artifact: proof-classicalfpp-hermitiantensorcochains
    locator: ClassicalFPP.PairModule.tensorHermitianCochainIso_evaluation
  - artifact: proof-classicalfpp-conjugateexteriornaturality
    locator: ClassicalFPP.conjugateExteriorMap_involutive
  - artifact: proof-classicalfpp-relativepairconjugation
    locator: ClassicalFPP.LieCochain.relativeExteriorConjugation_atPoint
  - artifact: proof-classicalfpp-relativeinducedconjugation
    locator: ClassicalFPP.LieCochain.relativeInducedConjugationIso
  - artifact: proof-classicalfpp-liecochainconjugation
    locator: ClassicalFPP.LieCochain.differential_conjugate_natural_on
  - artifact: proof-classicalfpp-relativecomplexconjugation
    locator: ClassicalFPP.LieCochain.relativePairConjugationChainIso
  - artifact: proof-classicalfpp-relativehermitiantensorcochains
    locator: ClassicalFPP.LieCochain.relativeTensorHermitianCochainIso_evaluation
  - artifact: proof-classicalfpp-relativeaugmentationevaluation
    locator: ClassicalFPP.LieCochain.relativePairProjectiveResolutionArbitrary_π_generator_zero
  - artifact: proof-classicalfpp-relativehermitianextzero
    locator: ClassicalFPP.LieCochain.hermitianExtTransposeEquiv_relative_zero
  - artifact: proof-classicalfpp-hermitiantensorcoefficientnaturality
    locator: ClassicalFPP.PairModule.tensorHermitianTranspose_precompose_factor
  - artifact: proof-classicalfpp-relativehermitiancoefficientnaturality
    locator: ClassicalFPP.LieCochain.relativeTensorHermitianCochainIso_naturality_right
  - artifact: proof-classicalfpp-projectivehomcochainexact
    locator: ClassicalFPP.projectiveHomCochainFunctor_map_shortExact
  - artifact: proof-classicalfpp-resolutioncochainsigns
    locator: ClassicalFPP.mappingCone_liftCocycle_comp_negative_fst
  - artifact: proof-classicalfpp-extconerepresentative
    locator: ClassicalFPP.extClass_cone_representative
  - artifact: proof-classicalfpp-relativehermitianconnecting
    locator: ClassicalFPP.LieCochain.relativeHermitianConnecting_naturality
  - artifact: proof-classicalfpp-homcocyclecomposition
    locator: ClassicalFPP.equivHomShift_comp_cochain
  - artifact: proof-classicalfpp-projectiveextconelift
    locator: ClassicalFPP.projectiveResolutionConeCocycle
  - artifact: proof-classicalfpp-conecocycleconnecting
    locator: ClassicalFPP.mappingCone_liftCocycle_postcomp_desc
  - artifact: proof-classicalfpp-projectiveextconnecting
    locator: ClassicalFPP.projectiveExt_comp_extClass_of_cone
  - artifact: proof-classicalfpp-projectiveextconnectingformula
    locator: ClassicalFPP.projectiveExt_comp_extClass
  - artifact: proof-classicalfpp-projectiveextzero
    locator: ClassicalFPP.projectiveHomologyIsoExt_apply_cycle
  - artifact: proof-classicalfpp-projectivehomologyconnecting
    locator: ClassicalFPP.projectiveHomologyIsoExt_connecting
  - artifact: proof-classicalfpp-hermitiannativeextconnecting
    locator: ClassicalFPP.PairModule.hermitianProjectiveHomologyIsoExt_connecting
  - artifact: proof-classicalfpp-homcocyclecomposition
    locator: ClassicalFPP.equivHomShift_mk₀
  - artifact: proof-classicalfpp-linearyonedahomology
    locator: ClassicalFPP.injectiveLinearYoneda_preservesHomology
  - artifact: proof-classicalfpp-cocycleboundarycomparison
    locator: ClassicalFPP.shiftedHom_map_eq_of_boundary
  - artifact: proof-classicalfpp-conecocycleboundary
    locator: ClassicalFPP.mappingCone_desc_boundary
  - artifact: proof-classicalfpp-injectiveextconnecting
    locator: ClassicalFPP.injectiveExt_extClass_comp_of_cone
  - artifact: proof-classicalfpp-injectiveextconnectingformula
    locator: ClassicalFPP.injectiveExt_extClass_comp
  - artifact: proof-classicalfpp-injectiveextzero
    locator: ClassicalFPP.injectiveHomologyIsoExt_apply_cycle
  - artifact: proof-classicalfpp-injectivehomcochainexact
    locator: ClassicalFPP.injectiveHomCochainFunctor_map_shortExact
  - artifact: proof-classicalfpp-injectivehomologyconnecting
    locator: ClassicalFPP.injectiveHomologyIsoExt_connecting
  - artifact: proof-classicalfpp-hermitiannativeextconnecting
    locator: ClassicalFPP.PairModule.hermitianInjectiveHomologyIsoExt_connecting
  - artifact: proof-classicalfpp-hermitiancochaincoefficientnaturality
    locator: ClassicalFPP.PairModule.hermitianExtTransposeEquiv_resolution_apply
  - artifact: proof-classicalfpp-hermitiancochainconnecting
    locator: ClassicalFPP.PairModule.hermitianTransposeConnecting_naturality
  - artifact: proof-classicalfpp-hermitianextconnecting
    locator: ClassicalFPP.PairModule.hermitianExtTransposeEquiv_extClass_comp
  - artifact: proof-classicalfpp-pairtensorcoefficientfunctor
    locator: ClassicalFPP.PairModule.tensorCoefficientComplexFunctor_map_shortExact
  - artifact: proof-classicalfpp-relativepairresolutionexact
    locator: ClassicalFPP.LieCochain.relativePairArbitraryResolutionShortComplex_shortExact
  - artifact: proof-classicalfpp-extendshortexact
    locator: ClassicalFPP.extendFunctor_map_shortExact
  - artifact: proof-classicalfpp-resolutionshortexacttriangle
    locator: ClassicalFPP.projectiveResolution_triangleOfSESδ_naturality
  - artifact: proof-classicalfpp-conederivedconnecting
    locator: ClassicalFPP.mappingCone_desc_derived_connecting
  - artifact: proof-classicalfpp-projectivesequenceextconnecting
    locator: ClassicalFPP.projectiveSequence_extClass_comp_of_cochains
  - artifact: proof-classicalfpp-projectivesequenceextformula
    locator: ClassicalFPP.projectiveSequence_extClass_comp
  - artifact: proof-classicalfpp-projectivesequencehomologyconnecting
    locator: ClassicalFPP.projectiveSequenceHomologyIsoExt_connecting
  - artifact: proof-classicalfpp-relativehermitiannativeconnecting
    locator: ClassicalFPP.LieCochain.relativeHermitianTargetHomologyIsoExt_connecting
  - artifact: proof-classicalfpp-relativehermitianinvolution
    locator: ClassicalFPP.LieCochain.relativeTensorHermitianCochainIso_homology_swap
  - artifact: proof-classicalfpp-hermitianconnectingsurjective
    locator: ClassicalFPP.PairModule.hermitianProjectiveConnecting_surjective
  - artifact: proof-classicalfpp-hermitiancohomologysign
    locator: ClassicalFPP.hermitianCohomologySign_succ_mul
  - artifact: proof-classicalfpp-relativehermitianextcomparison
    locator: ClassicalFPP.LieCochain.hermitianExtTransposeEquiv_relative
  - artifact: proof-classicalfpp-relativehermitiannativetranspose
    locator: ClassicalFPP.LieCochain.hermitianExtTransposeEquiv_relative_extMk
  - artifact: proof-classicalfpp-projectiveextzero
    locator: ClassicalFPP.projectiveHomologyIsoExt_apply_cycle_linear
  - artifact: proof-classicalfpp-relativepairresolutioncoherence
    locator: ClassicalFPP.LieCochain.relativePairProjectiveResolutionTensor_eq_arbitrary
  - artifact: proof-classicalfpp-relativehermitiandeterminantevaluation
    locator: ClassicalFPP.LieCochain.relativeHermitianTranspose_duality_projection_eval
  - artifact: proof-classicalfpp-relativehermitiancomplexcycles
    locator: ClassicalFPP.LieCochain.exists_hermitianExtTranspose_relative_complex_cocycle
  - artifact: proof-classicalfpp-bernsteinzuckermanhermitiancocycles
    locator: ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_relative_ext_pairing
  - artifact: proof-classicalfpp-zuckermaninversecocycles
    locator: ClassicalFPP.PairModule.exists_zuckermanDerivedHomIso_inverse_cocycle
  - artifact: proof-classicalfpp-hermitianextinversecocycles
    locator: ClassicalFPP.PairModule.exists_hermitianExtTranspose_inverse_complex_cocycle
  - artifact: proof-classicalfpp-derivedhermitianextcycleevaluation
    locator: ClassicalFPP.PairHecke.derivedHermitianExtEvaluation_extMk_eventually
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactQuotientLeviExistence
  - ClassicalFPP.LeviCompactTypeExistence
  - ClassicalFPP.CompactQuotientLeviType
  - ClassicalFPP.CompactHighestGrading
  - ClassicalFPP.CompactParabolicDominance
  - ClassicalFPP.LeviHighestWeightComparison
  - ClassicalFPP.LeviCartanTriangular
  - ClassicalFPP.RationalConnectedIntertwiners
  - ClassicalFPP.OriginalCompactQuotientHighestWeight
  - ClassicalFPP.OriginalCompactTypeCoinvariants
  - ClassicalFPP.OriginalCompactHighestGrading
  - ClassicalFPP.CompactTypeGradingSimplicity
  - ClassicalFPP.RationalCompactPairModule
  - ClassicalFPP.MatrixHighestGrading
  - ClassicalFPP.CompactTypeHighestCoinvariants
  - ClassicalFPP.HighestGradingCoinvariants
  - ClassicalFPP.NoncompactDeterminantHighestWeight
  - ClassicalFPP.SectionFourPositiveCharacters
  - ClassicalFPP.DeterminantIsotypicUntwist
  - ClassicalFPP.IsotypicFormPositivity
  - ClassicalFPP.ConnectedLieSubspaces
  - ClassicalFPP.HopfCotangentInjection
  - ClassicalFPP.FiniteCoefficientHopf
  - ClassicalFPP.ConnectedHopfDomain
  - ClassicalFPP.AugmentationIdealPowers
  - ClassicalFPP.AugmentationCotangent
  - ClassicalFPP.InvariantCoefficientDifferentials
  - ClassicalFPP.CompactTypeCoinvariants
  - ClassicalFPP.CompactGradingSpectrum
  - ClassicalFPP.CompactGrading
  - ClassicalFPP.ExtremalCoinvariants
  - ClassicalFPP.CompactBottomLayerMultiplicityAdjoint
  - ClassicalFPP.SimpleRationalTrace
  - ClassicalFPP.CompactBottomLayerMultiplicityForm
  - ClassicalFPP.FiniteHermitianAdjoint
  - ClassicalFPP.HermitianMultiplicityTrace
  - ClassicalFPP.CompactBottomLayerQuotientInvariant
  - ClassicalFPP.RationalHermitianQuotient
  - ClassicalFPP.CompactBottomLayerQuotientPairing
  - ClassicalFPP.HermitianQuotient
  - ClassicalFPP.CompactBottomLayerLeviPairing
  - ClassicalFPP.CompactBottomLayerLeviCorrespondence
  - ClassicalFPP.CompactBottomLayerTopCoefficient
  - ClassicalFPP.CompactOppositeTopCycles
  - ClassicalFPP.CompactTopHomologyCycles
  - ClassicalFPP.CompactBottomLayerNilradicalFactor
  - ClassicalFPP.CompactTypeQuotientDual
  - ClassicalFPP.CompactBottomLayerMultiplicityPairing
  - ClassicalFPP.RationalMultiplicityPrecomp
  - ClassicalFPP.CompactBottomLayerAdjointTrace
  - ClassicalFPP.CompactBottomLayerIncomingAdjoint
  - ClassicalFPP.RationalMultiplicityTrace
  - ClassicalFPP.HermitianCompactRestriction
  - ClassicalFPP.RationalHermitianAdjoint
  - ClassicalFPP.CompactBottomLayerIncomingLinear
  - ClassicalFPP.CompactBottomLayerLeviAdjoint
  - ClassicalFPP.CompactBottomLayerTracePairing
  - ClassicalFPP.CompactBottomLayerCoefficientHom
  - ClassicalFPP.FiniteHermitianAverage
  - ClassicalFPP.FiniteHermitianDualIso
  - ClassicalFPP.CompactBottomLayerExteriorEvaluation
  - ClassicalFPP.FiniteCompactAverage
  - ClassicalFPP.CompactBottomLayerIncomingPairing
  - ClassicalFPP.CompactTraceAveraging
  - ClassicalFPP.DerivedHermitianExtFiniteEvaluation
  - ClassicalFPP.BernsteinFiniteHermitianEvaluation
  - ClassicalFPP.BernsteinCompactCounitEvaluation
  - ClassicalFPP.CompactBottomLayerStandardCycles
  - ClassicalFPP.BernsteinCompactIncomingEvaluation
  - ClassicalFPP.BernsteinCompactStandardCycles
  - ClassicalFPP.CompactBottomLayerExtPairing
  - ClassicalFPP.CompactBottomLayerCocyclePairing
  - ClassicalFPP.CompactBottomLayerCoefficientPairing
  - ClassicalFPP.CompactBottomLayerAveraging
  - ClassicalFPP.CompactLeviUntwistedContraction
  - ClassicalFPP.CompactLeviConjugateQuotient
  - ClassicalFPP.CompactOppositeShapiroTensor
  - ClassicalFPP.RelativeDerivedCoinvariants
  - ClassicalFPP.CompactOppositeShapiroChains
  - ClassicalFPP.LieInductionStandardComparison
  - ClassicalFPP.RelativePairLieMap
  - ClassicalFPP.LieInductionResolutionMap
  - ClassicalFPP.AdjunctionChainMap
  - ClassicalFPP.RelativeEnvelopingLieMap
  - ClassicalFPP.LieInductionShapiroCycles
  - ClassicalFPP.CompactRelativeChainMap
  - ClassicalFPP.BernsteinZuckermanPrescribedPairing
  - ClassicalFPP.BernsteinCompactShapiro
  - ClassicalFPP.CompactBottomLayerShapiro
  - ClassicalFPP.CompactBottomLayerHomology
  - ClassicalFPP.CompactOppositeLeviQuotient
  - ClassicalFPP.CompactOppositeNilradicalCoaction
  - ClassicalFPP.CompactAbsoluteChainComplex
  - ClassicalFPP.CompactOppositeNilradicalChains
  - ClassicalFPP.CompactOppositeNilradicalHomology
  - ClassicalFPP.LieTraceDerivation
  - ClassicalFPP.TopLieChainCycles
  - ClassicalFPP.RationalTopLieCycles
  - ClassicalFPP.CompactCoinvariantKernel
  - ClassicalFPP.CompactTopLieHomology
  - ClassicalFPP.CompactOppositeTopHomology
  - ClassicalFPP.TensorActionInvariants
  - ClassicalFPP.ActionCoinvariantDual
  - ClassicalFPP.PairFiniteDualCoinvariants
  - ClassicalFPP.RationalCoinvariantEquiv
  - ClassicalFPP.RationalActionCoinvariants
  - ClassicalFPP.RationalFiniteDualMap
  - ClassicalFPP.RationalActionCoinvariantDual
  - ClassicalFPP.RationalActionInvariantEquiv
  - ClassicalFPP.RationalCoinvariantTensorHom
  - ClassicalFPP.CompactOppositeCoinvariantDual
  - ClassicalFPP.CompactBottomLayerLeviMultiplicity
  - ClassicalFPP.CartanNoncompactCoaction
  - ClassicalFPP.CompactRadicalKillingDuality
  - ClassicalFPP.NoncompactRadicalCoaction
  - ClassicalFPP.RationalDeterminantTensor
  - ClassicalFPP.ParabolicDeterminantCancellation
  - ClassicalFPP.CompactBottomLayerDeterminantCancellation
  - ClassicalFPP.CompactLeviDeterminant
  - ClassicalFPP.CartanCompactKillingForm
  - ClassicalFPP.ParabolicCompactDegree
  - ClassicalFPP.ParabolicCompactHermitian
  - ClassicalFPP.RationalLineTwistTensor
  - ClassicalFPP.ComplexifiedHermitianForm
  - ClassicalFPP.CartanHermitianForm
  - ClassicalFPP.HermitianLineTensor
  - ClassicalFPP.HermitianDeterminant
  - ClassicalFPP.CompactOppositeDeterminantHermitian
  - ClassicalFPP.CompactBottomLayerHermitianCoefficient
  - ClassicalFPP.ConjugateExteriorPower
  - ClassicalFPP.ComplementaryPairQuotient
  - ClassicalFPP.CompactLeviQuotientSplit
  - ClassicalFPP.ExteriorDirectSumDeterminant
  - ClassicalFPP.ConjugateDeterminantVolume
  - ClassicalFPP.CompactLeviVolumeNormalization
  - ClassicalFPP.CompactLeviNormalizedContraction
  - ClassicalFPP.CompactRelativeDualityTerm
  - ClassicalFPP.ExteriorProductSign
  - ClassicalFPP.CompactLeviOppositeVolume
  - ClassicalFPP.ComplementaryHomology
  - ClassicalFPP.CompactRelativeHomologyDuality
  - ClassicalFPP.HomologyExactComparison
  - ClassicalFPP.PairHermitianFunctorEvaluation
  - ClassicalFPP.PairHermitianHomologyEvaluation
  - ClassicalFPP.DerivedHermitianEvaluation
  - ClassicalFPP.ExternalBottomLayerIdentity
  - ClassicalFPP.DerivedHermitianFormEvaluation
  - ClassicalFPP.CompactFiniteTypeCuts
  - ClassicalFPP.DerivedHermitianCompactTypeEvaluation
  - ClassicalFPP.HomologyComparisonCycles
  - ClassicalFPP.RelativePairCoinvariantCycles
  - ClassicalFPP.BernsteinCompactCycleRepresentatives
  - ClassicalFPP.RelativePairTensorEvaluation
  - ClassicalFPP.RelativePairCoinvariantChainIso
  - ClassicalFPP.RelativePairArbitraryTensorCoherence
  - ClassicalFPP.ZuckermanRelativeCocycleEvaluation
  - ClassicalFPP.ComplementaryCycles
  - ClassicalFPP.CompactRelativeDualityCycles
  - ClassicalFPP.CompactLeviUntwistedCycles
  - ClassicalFPP.BernsteinZuckermanMiddleCocycles
  - ClassicalFPP.HermitianTransposeCochains
  - ClassicalFPP.HermitianExtTranspose
  - ClassicalFPP.HermitianExtNaturality
  - ClassicalFPP.HermitianExtResolutionIndependence
  - ClassicalFPP.HermitianExtComplexCocycles
  - ClassicalFPP.BernsteinZuckermanHermitianCocycles
  - ClassicalFPP.DerivedHermitianTransposeEvaluation
  - ClassicalFPP.HermitianExtScalars
  - ClassicalFPP.DerivedHermitianExtReciprocity
  - ClassicalFPP.PairHermitianTensorTranspose
  - ClassicalFPP.PairHermitianTensorEquiv
  - ClassicalFPP.HermitianTensorCochains
  - ClassicalFPP.ConjugateExteriorNaturality
  - ClassicalFPP.RelativePairConjugation
  - ClassicalFPP.RelativeInducedConjugation
  - ClassicalFPP.LieCochainConjugation
  - ClassicalFPP.RelativeComplexConjugation
  - ClassicalFPP.RelativeHermitianTensorCochains
  - ClassicalFPP.RelativeAugmentationEvaluation
  - ClassicalFPP.RelativeHermitianExtZero
  - ClassicalFPP.HermitianTensorCoefficientNaturality
  - ClassicalFPP.RelativeHermitianCoefficientNaturality
  - ClassicalFPP.ProjectiveHomCochainExact
  - ClassicalFPP.ResolutionCochainSigns
  - ClassicalFPP.ExtConeRepresentative
  - ClassicalFPP.RelativeHermitianConnecting
  - ClassicalFPP.HomCocycleComposition
  - ClassicalFPP.ProjectiveExtConeLift
  - ClassicalFPP.ConeCocycleConnecting
  - ClassicalFPP.ProjectiveExtConnecting
  - ClassicalFPP.ProjectiveExtConnectingFormula
  - ClassicalFPP.ProjectiveExtZero
  - ClassicalFPP.ProjectiveHomologyConnecting
  - ClassicalFPP.HermitianNativeExtConnecting
  - ClassicalFPP.LinearYonedaHomology
  - ClassicalFPP.CocycleBoundaryComparison
  - ClassicalFPP.ConeCocycleBoundary
  - ClassicalFPP.InjectiveExtConnecting
  - ClassicalFPP.InjectiveExtConnectingFormula
  - ClassicalFPP.InjectiveExtZero
  - ClassicalFPP.InjectiveHomCochainExact
  - ClassicalFPP.InjectiveHomologyConnecting
  - ClassicalFPP.HermitianCochainCoefficientNaturality
  - ClassicalFPP.HermitianCochainConnecting
  - ClassicalFPP.HermitianExtConnecting
  - ClassicalFPP.PairTensorCoefficientFunctor
  - ClassicalFPP.RelativePairResolutionExact
  - ClassicalFPP.ExtendShortExact
  - ClassicalFPP.ResolutionShortExactTriangle
  - ClassicalFPP.ConeDerivedConnecting
  - ClassicalFPP.ProjectiveSequenceExtConnecting
  - ClassicalFPP.ProjectiveSequenceExtFormula
  - ClassicalFPP.ProjectiveSequenceHomologyConnecting
  - ClassicalFPP.RelativeHermitianNativeConnecting
  - ClassicalFPP.RelativeHermitianInvolution
  - ClassicalFPP.HermitianConnectingSurjective
  - ClassicalFPP.HermitianCohomologySign
  - ClassicalFPP.RelativeHermitianExtComparison
  - ClassicalFPP.RelativeHermitianNativeTranspose
  - ClassicalFPP.RelativePairResolutionCoherence
  - ClassicalFPP.RelativeHermitianDeterminantEvaluation
  - ClassicalFPP.RelativeHermitianComplexCycles
  - ClassicalFPP.ZuckermanInverseCocycles
  - ClassicalFPP.HermitianExtInverseCocycles
  - ClassicalFPP.DerivedHermitianExtCycleEvaluation
  declarations:
  - ClassicalFPP.BottomLayerCartan.compactPair_exists_determinantUntwistedLeviType
  - ClassicalFPP.BottomLayerCartan.exists_leviCompactType_of_simple_highest
  - ClassicalFPP.exists_leviCompactType_equiv_of_simple
  - ClassicalFPP.BottomLayerCartan.compactType_nilradical_equiv_determinantTwist
  - ClassicalFPP.BottomLayerCartan.compactPair_nilradical_equiv_determinantTwist
  - ClassicalFPP.BottomLayerCartan.compactType_grading_of_highestWeight
  - ClassicalFPP.BottomLayerCartan.compactRoot_grading_nonpositive
  - ClassicalFPP.BottomLayerCartan.compactRoot_grading_nonnegative
  - ClassicalFPP.BottomLayerCartan.compactPositive_le_nonnegativeGrading
  - ClassicalFPP.BottomLayerCartan.fullPositive_le_nonnegativeGrading
  - ClassicalFPP.cartan_positive_eigenspace_le
  - ClassicalFPP.cartan_ad_eigenspace_eq_rootSum
  - ClassicalFPP.BottomLayerCartan.exists_rationalEquiv_of_same_leviHighestWeight
  - ClassicalFPP.BottomLayerCartan.compactRootSpace_lie_eq_smul
  - ClassicalFPP.BottomLayerCartan.compactCartan_ad_isSemisimple
  - ClassicalFPP.negativeRoot_comap_le_eigenspaces
  - ClassicalFPP.rootTriangular_comap_sup_eq_top
  - ClassicalFPP.RationalComodule.exists_rationalEquiv_of_same_highestWeight
  - ClassicalFPP.RationalComodule.lieIrreducible_of_simple_of_connected
  - ClassicalFPP.RationalComodule.colinear_of_lieIntertwining_of_connected
  - ClassicalFPP.SectionFour.originalCompactType_nilradical_highest_of_parameter
  - ClassicalFPP.SectionFour.originalNativeCompactWeight_parameter
  - ClassicalFPP.ProperThetaStableParabolic.compactType_nilradical_highest_of_grading
  - ClassicalFPP.ProperThetaStableParabolic.compactType_nilradicalProjection_ne_zero_of_maximal
  - ClassicalFPP.SectionFour.originalContentCompactType_nilradical_simple
  - ClassicalFPP.SectionFour.originalCompactType_nilradical_simple_of_parameter
  - ClassicalFPP.SectionFour.originalContentCompactType_grading
  - ClassicalFPP.SectionFour.originalCompactType_diagonalGrading
  - ClassicalFPP.SectionFour.originalCompactType_matrixLieIrreducible_algebraic
  - ClassicalFPP.SectionFour.originalCompactType_pairAction_matrix
  - ClassicalFPP.ProperThetaStableParabolic.compactType_nilradicalCoinvariants_simple_of_grading
  - ClassicalFPP.CartanPair.compactRationalModule
  - ClassicalFPP.CartanPair.compactTypePairModule_highest_iff
  - ClassicalFPP.CartanPair.compactTypePairModule_irreducible
  - ClassicalFPP.CartanPair.compactTangentEquiv_atPoint
  - ClassicalFPP.CartanPair.pairInclusion_compactTangentEquiv
  - ClassicalFPP.CartanPair.compactTangentEquiv_pairInclusion
  - ClassicalFPP.CartanPair.compactTangentEquiv_inclusion
  - ClassicalFPP.RationalComodule.lieAction_conjugate_atPoint
  - ClassicalFPP.SectionFour.matrixHighest_diagonalGrading
  - ClassicalFPP.ProperThetaStableParabolic.compactType_nilradicalProjection_highest
  - ClassicalFPP.ProperThetaStableParabolic.compactType_nilradicalProjection_highest_ne_zero
  - ClassicalFPP.ProperThetaStableParabolic.compactType_nilradicalProjection_differential
  - ClassicalFPP.highestEigenline_quotient_ne_zero
  - ClassicalFPP.actionCoinvariants_irreducible_of_highestEigenline
  - ClassicalFPP.maximalEigenspace_of_nonnegative_lowering_weights
  - ClassicalFPP.eigenspaces_eq_top_of_complementary_eigenvector
  - ClassicalFPP.ProperThetaStableParabolic.noncompactDeterminantTwist_highestWeight_iff
  - ClassicalFPP.ProperThetaStableParabolic.noncompactDeterminantCharacter_positive_eq_zero
  - ClassicalFPP.SectionFour.lieCharacter_positiveIntersection_eq_zero
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerInducingIsotypicEquiv_form
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerInducingIsotypicEquiv_untwist
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerCoefficientUntwist_form
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerCoefficientUntwist_isotypic
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerCoefficientUntwist_colinear
  - ClassicalFPP.ProperThetaStableParabolic.noncompactDeterminantTwist_cartanWeight
  - ClassicalFPP.ProperThetaStableParabolic.noncompactDeterminantCharacter_shift
  - ClassicalFPP.ProperThetaStableParabolic.noncompactDeterminantCharacter_tangent
  - ClassicalFPP.ProperThetaStableParabolic.noncompactDeterminantCharacter_atPoint
  - ClassicalFPP.RationalComodule.linearEquiv_map_leviIsotypic
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerLeviIsotypic_positive_iff
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerLeviIsotypic_pairing
  - ClassicalFPP.positive_on_tensorEvaluation_range_iff
  - ClassicalFPP.positive_on_tensorEvaluation_range
  - ClassicalFPP.tensorEvaluation_diagonal_sum
  - ClassicalFPP.ProperThetaStableParabolic.compactType_nilradicalCoinvariants_simple_of_connected
  - ClassicalFPP.CartanPair.compactType_lieIrreducible_of_connected
  - ClassicalFPP.RationalComodule.lieStableSubcomoduleOfConnected_toSubmodule
  - ClassicalFPP.RationalComodule.lieStableSubcomoduleOfConnected
  - ClassicalFPP.RationalComodule.lieStable_matrixCoefficient_eq_zero_of_connected
  - ClassicalFPP.RationalComodule.invariantDerivationStableIdeal_eq_bot_of_connected
  - ClassicalFPP.RationalComodule.coefficientHopfTangentRestriction_surjective
  - ClassicalFPP.RationalComodule.hopfTangentRestriction_surjective
  - ClassicalFPP.RationalComodule.hopfTangentRestriction_derivation
  - ClassicalFPP.RationalComodule.hopfTangentRestriction_apply
  - ClassicalFPP.RationalComodule.hopfAugmentationCotangentMap_injective
  - ClassicalFPP.RationalComodule.formallySmooth_field_of_faithful
  - ClassicalFPP.RationalComodule.kaehler_mapBaseChange_injective_of_formallySmooth
  - ClassicalFPP.RationalComodule.formallySmooth_charZero_field
  - ClassicalFPP.RationalComodule.isDomain_of_connected_algebraicPointsSeparate
  - ClassicalFPP.RationalComodule.isReduced_of_algebraicPointsSeparate
  - ClassicalFPP.RationalComodule.isDomain_of_connected_reduced_hopf
  - ClassicalFPP.RationalComodule.coefficientHopfAlgebra_augmentation_separated
  - ClassicalFPP.RationalComodule.coefficientHopfAlgebra_isDomain
  - ClassicalFPP.RationalComodule.coefficientHopfAlgebra_connected
  - ClassicalFPP.RationalComodule.matrixCoefficient_mem_range_coefficientHopfInclusion
  - ClassicalFPP.RationalComodule.coefficientHopfInclusion_injective
  - ClassicalFPP.RationalComodule.coefficientHopfInclusion_quotient
  - ClassicalFPP.augmentation_iInf_pow_eq_bot_of_connected_reduced_finiteType
  - ClassicalFPP.isDomain_of_connected_reduced_finiteType_hopf
  - ClassicalFPP.irreducibleSpace_of_connected_groupScheme
  - ClassicalFPP.CartanPair.compactType_lieStable_coefficientIdeal_le_powers
  - ClassicalFPP.invariantDerivationStableIdeal_eq_bot_of_noetherian_domain
  - ClassicalFPP.invariantDerivationStableIdeal_le_powers
  - ClassicalFPP.exists_augmentationEuler
  - ClassicalFPP.CartanPair.finiteDimensional_compactAugmentationCotangent
  - ClassicalFPP.finiteDimensional_augmentationCotangent
  - ClassicalFPP.mem_augmentation_sq_iff
  - ClassicalFPP.tangentCotangentEquiv_augmentationClass
  - ClassicalFPP.tangentCotangentEquiv
  - ClassicalFPP.hopfAugmentationClass_of_mem
  - ClassicalFPP.CartanPair.compactType_lieStable_coefficient_differential_counit_eq_zero
  - ClassicalFPP.RationalComodule.subspaceCoefficientIdeal_derivation_mem
  - ClassicalFPP.RationalComodule.subspaceCoefficientIdeal_le_augmentation
  - ClassicalFPP.RationalComodule.subspaceCoefficientIdeal
  - ClassicalFPP.RationalComodule.lieStable_coefficient_differential_counit_eq_zero
  - ClassicalFPP.RationalComodule.matrixCoefficient_invariantDifferential
  - ClassicalFPP.RationalComodule.matrixCoefficientHom
  - ClassicalFPP.RationalComodule.invariantDifferentialAction_ι
  - ClassicalFPP.RationalComodule.invariantDifferentialAction
  - ClassicalFPP.ProperThetaStableParabolic.compactType_nilradicalCoinvariants_simple_of_lieIrreducible
  - ClassicalFPP.ProperThetaStableParabolic.compactType_nilradicalRelations_eq
  - ClassicalFPP.ProperThetaStableParabolic.compactType_grading_maximalEigenspace
  - ClassicalFPP.ProperThetaStableParabolic.compactType_grading_eigenspaces_eq_top
  - ClassicalFPP.ProperThetaStableParabolic.compactType_grading_selfadjoint
  - ClassicalFPP.ProperThetaStableParabolic.compactGrading_conjugation
  - ClassicalFPP.exists_maximal_real_eigenspace
  - ClassicalFPP.hermitian_eigenspaces_eq_top
  - ClassicalFPP.ProperThetaStableParabolic.compactParabolic_le_levi_sup_positiveGrading
  - ClassicalFPP.ProperThetaStableParabolic.compactParabolic_sup_opposite_eq_top
  - ClassicalFPP.ProperThetaStableParabolic.compactLevi_grading_lie_eq_zero
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviSubspace_eq_gradingPart
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeRadicalSubspace_eq_gradingPart
  - ClassicalFPP.ProperThetaStableParabolic.compactRadicalSubspace_eq_gradingPart
  - ClassicalFPP.ProperThetaStableParabolic.compactGradingPart_eq_comap
  - ClassicalFPP.ProperThetaStableParabolic.compactGradingEigenspace_eq_comap
  - ClassicalFPP.ProperThetaStableParabolic.compactGradingAction
  - ClassicalFPP.ProperThetaStableParabolic.compactGradingElement
  - ClassicalFPP.ProperThetaStableParabolic.exists_compactGradingRetraction
  - ClassicalFPP.actionCoinvariants_irreducible_of_maximalEigenspace
  - ClassicalFPP.isCompl_maximalEigenspace_actionCoinvariantRelations
  - ClassicalFPP.negative_actionCoinvariantRelations_le_lower
  - ClassicalFPP.lieSpan_le_sup_actionCoinvariantRelations
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerLeviMultiplicityForm_positive
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerLeviMultiplicityForm_pairing
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerLeviMultiplicityAdjointHom_evaluation
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerLeviMultiplicityAdjointHom
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerLeviMultiplicityAdjoint_colinear
  - ClassicalFPP.RationalComodule.simple_multiplicity_pairing_eq_trace
  - ClassicalFPP.RationalComodule.simple_endomorphism_eq_trace_smul
  - ClassicalFPP.ProperThetaStableParabolic.exists_normalizedBottomLayerLeviMultiplicityForm
  - ClassicalFPP.ProperThetaStableParabolic.normalizedBottomLayerQuotientPairing_multiplicityForm
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerLeviMultiplicityForm_eq_trace
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerLeviMultiplicityForm_symm
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerLeviMultiplicityForm
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerLeviMultiplicityAdjoint_exists
  - ClassicalFPP.exists_finiteHermitianAdjoint
  - ClassicalFPP.hermitianMultiplicityTraceForm_symm
  - ClassicalFPP.hermitianMultiplicityTraceForm_eq_trace
  - ClassicalFPP.hermitianMultiplicityTraceForm_apply
  - ClassicalFPP.hermitianMultiplicityTraceForm
  - ClassicalFPP.hermitianMultiplicityAdjoint_spec
  - ClassicalFPP.hermitianMultiplicityAdjoint
  - ClassicalFPP.hermitianMultiplicityAdjoint_unique
  - ClassicalFPP.nondegenerate_of_diagonal_positive
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerQuotientReferenceForm_compactInvariant
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerQuotientSection_colinear
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerQuotientSection_atPoint
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerQuotientSection
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalCoinvariant_atPoint_mkQ
  - ClassicalFPP.RationalComodule.hermitianQuotientForm_invariant
  - ClassicalFPP.RationalComodule.hermitianQuotientSection_colinear
  - ClassicalFPP.RationalComodule.hermitianQuotientSection_atPoint
  - ClassicalFPP.ProperThetaStableParabolic.exists_normalizedBottomLayerQuotientLeviPairing
  - ClassicalFPP.ProperThetaStableParabolic.normalizedBottomLayerLeviPairing_quotient
  - ClassicalFPP.ProperThetaStableParabolic.HasQuotientLeviBottomLayerPairing
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerQuotientReferenceForm_positive
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerQuotientReferenceForm_symm
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerQuotientReferenceForm
  - ClassicalFPP.trace_comp_actualQuotient
  - ClassicalFPP.hermitianQuotient_adjoint
  - ClassicalFPP.hermitianQuotientForm_positive
  - ClassicalFPP.hermitianQuotientForm_symm
  - ClassicalFPP.hermitianQuotientForm_apply
  - ClassicalFPP.hermitianQuotientForm
  - ClassicalFPP.hermitianQuotientSection_mem
  - ClassicalFPP.hermitianQuotientSection_mkQ
  - ClassicalFPP.hermitianQuotientSection
  - ClassicalFPP.isCompl_hermitianOrthogonal_of_positive
  - ClassicalFPP.hermitianRealPart_orthogonal
  - ClassicalFPP.ProperThetaStableParabolic.exists_normalizedBottomLayerLeviPairing
  - ClassicalFPP.ProperThetaStableParabolic.normalizedBottomLayerIncomingPairing_levi
  - ClassicalFPP.ProperThetaStableParabolic.HasLeviBottomLayerPairing
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayer_compactHomIsoLeviHom_coefficient
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTopTypeDual_projection
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTopInvariantInclusion
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTopHomologyIso_inv_cycle
  - ClassicalFPP.LieCochain.compactTopHomologyIso_inv_cycle
  - ClassicalFPP.LieCochain.compactTopHomologyIso_cycle
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerAveragedCoefficientHom_nilradicalQuotient
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTypeCoinvariantDualEquiv_evaluation
  - ClassicalFPP.ProperThetaStableParabolic.normalizedBottomLayerIncomingPairing_trace
  - ClassicalFPP.RationalComodule.rightDualCoinvariantHomEquiv_precomp_mkQ
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerIncomingAdjoint_trace_sum
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerIncomingAdjoint_trace
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerIncomingAdjointHom
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerIncomingAdjoint_colinear
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerIncomingAdjoint_evaluation
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerIncomingAdjoint_tmul
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerIncomingAdjoint
  - ClassicalFPP.RationalComodule.trace_comp_rightDualCoinvariantHomEquiv_mkQ
  - ClassicalFPP.PairModule.InvariantHermitianForm.compactInvariant_restrictCompact
  - ClassicalFPP.RationalComodule.hermitianAdjoint_colinear
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerIncomingLinearCoefficient_tmul
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerIncomingLinearCoefficient
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerIncomingCoefficient_leviAdjoint
  - ClassicalFPP.ProperThetaStableParabolic.normalizedBottomLayerIncomingPairing_contraction
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerAveragedCoefficientHom_evaluation
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerAveragedCoefficientHom
  - ClassicalFPP.PairModule.compactHermitianAverage_evaluation
  - ClassicalFPP.PairModule.finiteInvariantHermitianDualIso_inv_evaluation
  - ClassicalFPP.PairModule.finiteInvariantHermitianDualIso
  - ClassicalFPP.PairModule.restrictedHermitianDual_finrank
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerExtCocycle_exterior_evaluation
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerIncomingCoefficient_ιMulti
  - ClassicalFPP.PairModule.compactCoinvariantHomEquiv_self_mkQ
  - ClassicalFPP.PairModule.finite_endomorphism_scalar
  - ClassicalFPP.ProperThetaStableParabolic.exists_normalizedBottomLayerIncomingPairing
  - ClassicalFPP.ProperThetaStableParabolic.normalizedBottomLayerIncomingPairing
  - ClassicalFPP.ProperThetaStableParabolic.HasNormalizedBottomLayerIncomingPairing
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerIncomingCoefficient
  - ClassicalFPP.RationalComodule.trace_dualTensorHom_averageAtTrivial
  - ClassicalFPP.RationalComodule.contractRight_averageAtTrivial
  - ClassicalFPP.RationalComodule.finiteTensorContractionHom
  - ClassicalFPP.PairHecke.derivedHermitianExtEvaluation_incoming_sum
  - ClassicalFPP.PairHecke.derivedHermitianExtEvaluation_inverse_cocycle
  - ClassicalFPP.PairHecke.inverseHermitianExtCocycleCoefficient_evaluation
  - ClassicalFPP.PairHecke.inverseHermitianExtCocycleCoefficient
  - ClassicalFPP.PairHecke.inverseHermitianExtCocycleTest
  - ClassicalFPP.PairHecke.bernsteinFiniteHomEquiv_hermitianMate_evaluation
  - ClassicalFPP.PairHecke.bernsteinFiniteHomEquiv_hermitianTranspose_evaluation
  - ClassicalFPP.PairModule.restrictedHermitianDual_finiteDimensional
  - ClassicalFPP.PairHecke.bernsteinCompactIncoming_postcomp_finite_average
  - ClassicalFPP.PairHecke.bernsteinCompactIncoming_postcomp_finite_mkQ
  - ClassicalFPP.PairHecke.bernsteinCompactIncoming_finiteCounit_mkQ
  - ClassicalFPP.PairHecke.bernsteinTensorCoinvariantIso_finiteCounit_mkQ
  - ClassicalFPP.PairHecke.bernsteinTensorCoinvariantIso_finiteCounit
  - ClassicalFPP.PairModule.tensorCoinvariantAdjunction_restrict_mkQ
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerStandardCycleLift_sum
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerStandardCycleLift_lifts
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerStandardCycleLift_i
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerStandardCycleLift
  - ClassicalFPP.PairHecke.bernsteinCompactIncoming_postcomp_finite
  - ClassicalFPP.PairHecke.bernsteinCompactStandardChainIso_inv_projection
  - ClassicalFPP.PairHecke.bernsteinCompactStandardCycleLift_lifts
  - ClassicalFPP.PairHecke.bernsteinCompactStandardCycleLift_homology
  - ClassicalFPP.PairHecke.bernsteinCompactStandardCycleLift_i
  - ClassicalFPP.PairHecke.bernsteinCompactStandardCycleLift
  - ClassicalFPP.PairHecke.bernsteinCompactStandardChainIso_homology
  - ClassicalFPP.PairHecke.bernsteinCompactStandardChainIso
  - ClassicalFPP.ProperThetaStableParabolic.normalizedBottomLayerExtPairing_standard_sum
  - ClassicalFPP.ProperThetaStableParabolic.exists_normalizedBottomLayerExtPairing
  - ClassicalFPP.ProperThetaStableParabolic.hasNormalizedBottomLayerExtPairing_of_cocycle
  - ClassicalFPP.ProperThetaStableParabolic.HasNormalizedBottomLayerExtPairing
  - ClassicalFPP.ProperThetaStableParabolic.exists_normalizedBottomLayerCocyclePairing
  - ClassicalFPP.ProperThetaStableParabolic.hasNormalizedBottomLayerCocyclePairing_of_averagedCoefficient
  - ClassicalFPP.ProperThetaStableParabolic.HasNormalizedBottomLayerCocyclePairing
  - ClassicalFPP.ProperThetaStableParabolic.exists_normalizedAveragedBottomLayerCoefficientPairing
  - ClassicalFPP.ProperThetaStableParabolic.hasNormalizedAveragedCoefficientPairing_of_generator
  - ClassicalFPP.ProperThetaStableParabolic.HasNormalizedAveragedCoefficientPairing
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerCoefficientContraction_eq
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerContractionEvaluation
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerHermitianTensorEvaluation_tmul
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerHermitianTensorEvaluation
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerCoefficientEvaluation_tmul
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerCoefficientEvaluation
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerAbsoluteDualityHom_average_sum
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerAbsoluteDualityHom_average
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerAbsoluteDualityHom_tmul
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerAbsoluteDualityHom
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerGeneratorComoduleHom_apply
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerGeneratorComoduleHom
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalQuotientHom_toLinearMap
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalQuotientHom
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerCoefficientDualityCyclesMap_sum
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerCoefficientNilradicalChainMap_tmul
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviUntwistedDualityCyclesMap_nilradical_sum
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviOppositeContraction_relative_coefficient
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviOppositeContraction_relative_apply
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviUntwistedDualityCyclesMap_projection
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviUntwistedDualityTerm_nilradical
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviUntwistedDualityTerm_projection
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviDeterminantUntwist_inv_apply
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradical_quotient_chain
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradical_quotient_exterior
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradical_quotient_inclusion
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradical_quotient_pairConjugation_args
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradical_quotient_conjugation
  - ClassicalFPP.ProperThetaStableParabolic.compactPositiveNilradical_quotient_inclusion
  - ClassicalFPP.ProperThetaStableParabolic.exists_compactBottomLayerGeneratorHermitianForm
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerNilradicalChainMap_apply_cycle
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerNilradicalChainMap_homology
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerOppositeIso_generator
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerNilradicalChainMap_tmul
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerNilradicalChainMap
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeInduced_compactHomIso_tensorShapiro
  - ClassicalFPP.ProperThetaStableParabolic.compactBernsteinHomIsoRelativeHomology_factor
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalTensorShapiroMap_tmul
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalTensorShapiroMap
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeMultiplicityTensorIso_generator
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeMultiplicityTensorIso
  - ClassicalFPP.LieCochain.relativePairDerivedCoinvariantIso_naturality
  - ClassicalFPP.LieCochain.relativePairCoinvariantHomologyIso_factor
  - ClassicalFPP.LieCochain.relativePairDerivedCoinvariantIso
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayer_compactHomIsoNilradicalHomology_shapiro
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayer_compactHomIsoNilradicalHomology_eq_standard
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalShapiroChainMap_apply_cycle
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalShapiroChainMap_homology
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalDerivedIso
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalShapiroChainMap_tmul
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalShapiroChainMap
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalChainIso_projection
  - ClassicalFPP.RationalInduction.lieInductionStandardRelativeMap_generator
  - ClassicalFPP.RationalInduction.lieInductionStandardRelativeMap_apply_cycle
  - ClassicalFPP.RationalInduction.lieInductionStandardRelativeMap_homology
  - ClassicalFPP.RationalInduction.lieInductionStandardRelativeMap
  - ClassicalFPP.RationalInduction.lieInductionStandardComparison_generator
  - ClassicalFPP.RationalInduction.lieInductionStandardComparison_augmentation
  - ClassicalFPP.RationalInduction.lieInductionStandardComparison
  - ClassicalFPP.LieCochain.relativePairLieCoefficientComplexMap_augmentation
  - ClassicalFPP.LieCochain.relativePairLieCoefficientComplexMap_tmul
  - ClassicalFPP.LieCochain.relativePairLieCoefficientComplexMap
  - ClassicalFPP.LieCochain.relativePairLieMap_augmentation
  - ClassicalFPP.LieCochain.relativePairLieMap_generator
  - ClassicalFPP.LieCochain.relativePairLieComplexMap
  - ClassicalFPP.LieCochain.relativePairLieMap
  - ClassicalFPP.LieCochain.relativeInducedLieMap_colinear
  - ClassicalFPP.RationalInduction.lieInductionResolutionMap_augmentation
  - ClassicalFPP.RationalInduction.lieInductionResolutionMap_generator
  - ClassicalFPP.RationalInduction.lieInductionResolutionMap
  - ClassicalFPP.adjointChainMap_augmentation
  - ClassicalFPP.adjointChainMap
  - ClassicalFPP.LieCochain.rationalRelativeChainHom
  - ClassicalFPP.LieCochain.relativeInducedLieMap_augmentation
  - ClassicalFPP.LieCochain.envelopingAugmentation_lieMap
  - ClassicalFPP.LieCochain.relativeInducedLieMap_smul
  - ClassicalFPP.LieCochain.relativeInducedLieMap_boundary
  - ClassicalFPP.LieCochain.relativeInducedLieMap_projection
  - ClassicalFPP.LieCochain.relativeInducedLieMap
  - ClassicalFPP.LieCochain.relativeEnvelopingLieMap_projection
  - ClassicalFPP.LieCochain.relativeEnvelopingLieMap
  - ClassicalFPP.RationalInduction.lieInductionDerivedRelativeHomologyIso_apply_cycle
  - ClassicalFPP.RationalInduction.lieInductionDerivedRelativeHomologyIso_homology_of_lift
  - ClassicalFPP.RationalInduction.lieInductionDerivedRelativeHomologyIso
  - ClassicalFPP.RationalInduction.lieInductionDerivedCoinvariantIso_homology_of_lift
  - ClassicalFPP.RationalInduction.lieInductionDerivedCoinvariantIso_homology
  - ClassicalFPP.RationalInduction.lieInductionCoinvariantComplexIso_generator
  - ClassicalFPP.RationalInduction.lieInductionCoinvariantComplexIso_hom_f
  - ClassicalFPP.RationalInduction.lieInductionCoinvariantComplexIso
  - ClassicalFPP.LieCochain.compactRelativeChainMap
  - ClassicalFPP.LieCochain.compactRelativeMap_projection
  - ClassicalFPP.LieCochain.compactRelativeMap
  - ClassicalFPP.LieCochain.exteriorChainComoduleHom
  - ClassicalFPP.ProperThetaStableParabolic.bernsteinZuckermanMiddle_relative_ext_pairing_of_coefficient_cycle
  - ClassicalFPP.ProperThetaStableParabolic.bernsteinZuckermanMiddle_induced_pairing_of_coefficient_cycle
  - ClassicalFPP.ProperThetaStableParabolic.bernsteinZuckermanMiddle_induced_pairing_of_relative_cycle
  - ClassicalFPP.ProperThetaStableParabolic.bernsteinZuckermanMiddle_standard_sum_pairing
  - ClassicalFPP.ProperThetaStableParabolic.existsUnique_bernsteinZuckermanMiddle_compactCoefficientNatIso
  - ClassicalFPP.ProperThetaStableParabolic.bernsteinZuckermanMiddle_compactCoefficientNatIso_ext
  - ClassicalFPP.ProperThetaStableParabolic.IsMiddleCompactComparison
  - ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_standard_sum_pairing
  - ClassicalFPP.PairHecke.exists_derivedHermitianExtEvaluation_cycle_expansion
  - ClassicalFPP.PairHecke.derivedHermitianExtEvaluation_sum_compact_generators
  - ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_standard_scalar_pairing
  - ClassicalFPP.PairHecke.derivedHermitianExtEvaluation_extMk_eventually
  - ClassicalFPP.PairHecke.derivedHermitianExtEvaluation_projective_cycle_eventually
  - ClassicalFPP.PairHecke.derivedHermitianExtEvaluation_zsmul_unit
  - ClassicalFPP.PairHecke.exists_derivedHermitianExtHomEquiv_inverse_cocycle
  - ClassicalFPP.PairModule.exists_hermitianExtTranspose_inverse_complex_cocycle
  - ClassicalFPP.PairModule.exists_zuckermanDerivedHomIso_inverse_cocycle
  - ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_relative_ext_pairing
  - ClassicalFPP.LieCochain.exists_hermitianExtTranspose_relative_complex_cocycle
  - ClassicalFPP.LieCochain.hermitianExtTransposeEquiv_relative_complex_cycle
  - ClassicalFPP.LieCochain.relativeHermitianTranspose_duality_projection_eval
  - ClassicalFPP.LieCochain.relativeHermitianTranspose_tensor_inv_eval
  - ClassicalFPP.LieCochain.relativePairProjectiveResolutionTensor_eq_arbitrary
  - ClassicalFPP.projectiveHomologyIsoExt_apply_cycle_linear
  - ClassicalFPP.LieCochain.hermitianExtTransposeEquiv_relative_extMk
  - ClassicalFPP.LieCochain.relativeTensorHermitianCochainIso_closed
  - ClassicalFPP.LieCochain.hermitianExtTransposeEquiv_relative
  - ClassicalFPP.LieCochain.hermitianExtTransposeEquiv_relative_inverse
  - ClassicalFPP.LieCochain.hermitianExtTransposeEquiv_relative_connecting_step
  - ClassicalFPP.hermitianCohomologySign_succ_mul
  - ClassicalFPP.hermitianCohomologySign
  - ClassicalFPP.PairModule.hermitianProjectiveConnecting_surjective
  - ClassicalFPP.LieCochain.relativeTensorHermitianCochainIso_homology_swap
  - ClassicalFPP.LieCochain.relativeTensorHermitianCochainIso_swap
  - ClassicalFPP.LieCochain.relativeTensorHermitianCochainIso_swap_apply
  - ClassicalFPP.LieCochain.relativeHermitianTargetHomologyIsoExt_connecting
  - ClassicalFPP.projectiveSequenceHomologyIsoExt_connecting
  - ClassicalFPP.chainHomShortComplex
  - ClassicalFPP.projectiveSequence_extClass_comp
  - ClassicalFPP.projectiveResolutionExtCochain_precomp
  - ClassicalFPP.projectiveSequence_extClass_comp_of_cochains
  - ClassicalFPP.mappingCone_desc_derived_connecting
  - ClassicalFPP.projectiveResolution_triangleOfSESδ_naturality
  - ClassicalFPP.extClass_hom_eq_triangleOfSESδ
  - ClassicalFPP.extendFunctor_map_shortExact
  - ClassicalFPP.LieCochain.relativePairArbitraryResolutionShortComplex_shortExact
  - ClassicalFPP.LieCochain.relativePairArbitraryResolutionShortComplex
  - ClassicalFPP.PairModule.tensorCoefficientComplexFunctor_map_shortExact
  - ClassicalFPP.PairModule.tensorCoefficientComplexFunctor_additive
  - ClassicalFPP.PairModule.tensorCoefficientComplexFunctor
  - ClassicalFPP.PairModule.tensorLeft_preservesHomology
  - ClassicalFPP.PairModule.tensorLeftRightIso
  - ClassicalFPP.PairModule.tensorLeft_additive
  - ClassicalFPP.PairModule.tensorLeft
  - ClassicalFPP.PairModule.hermitianExtTransposeEquiv_extClass_comp
  - ClassicalFPP.PairModule.hermitianTransposeConnecting_naturality
  - ClassicalFPP.PairModule.hermitianTransposeCoefficientSequenceIso
  - ClassicalFPP.PairModule.hermitianExtTransposeEquiv_resolution_apply
  - ClassicalFPP.PairModule.hermitianResolutionTransposeCochainIso_naturality
  - ClassicalFPP.PairModule.hermitianResolutionTransposeCochainIso
  - ClassicalFPP.PairModule.hermitianInjectiveHomologyIsoExt_connecting
  - ClassicalFPP.injectiveHomologyIsoExt_connecting
  - ClassicalFPP.injectiveHomCochainFunctor_map_shortExact
  - ClassicalFPP.injectiveHomCochainFunctor_additive
  - ClassicalFPP.injectiveHomCochainFunctor
  - ClassicalFPP.injectiveHomologyIsoExt_apply_cycle
  - ClassicalFPP.injectiveExtMk_zero_coaugmented
  - ClassicalFPP.injectiveExt_extClass_comp
  - ClassicalFPP.injectiveResolutionExtCochain_precomp
  - ClassicalFPP.injectiveExt_extClass_comp_of_cone
  - ClassicalFPP.mappingCone_desc_boundary
  - ClassicalFPP.shiftedHom_map_eq_of_boundary
  - ClassicalFPP.cohomologyClass_eq_of_boundary
  - ClassicalFPP.injectiveLinearYoneda_preservesHomology
  - ClassicalFPP.equivHomShift_mk₀
  - ClassicalFPP.PairModule.hermitianProjectiveHomologyIsoExt_connecting
  - ClassicalFPP.PairModule.restrictedHermitianDual_shortExact
  - ClassicalFPP.projectiveHomologyIsoExt_connecting
  - ClassicalFPP.projectiveHomologyIsoExt_apply_cycle
  - ClassicalFPP.projectiveExtMk_zero_augmented
  - ClassicalFPP.projectiveExt_comp_extClass
  - ClassicalFPP.projectiveExt_comp_extClass_of_cone
  - ClassicalFPP.mappingCone_liftCocycle_postcomp_desc
  - ClassicalFPP.mappingCone_liftCocycle_comp_triangle
  - ClassicalFPP.projectiveResolutionConeCocycle
  - ClassicalFPP.projectiveResolution_cone_relation
  - ClassicalFPP.projectiveResolutionExtCochain_postcomp
  - ClassicalFPP.equivHomShift_comp_cochain
  - ClassicalFPP.LieCochain.relativeHermitianConnecting_naturality
  - ClassicalFPP.LieCochain.relativeHermitianTargetSequence_shortExact
  - ClassicalFPP.LieCochain.relativeHermitianSequenceIso
  - ClassicalFPP.LieCochain.relativeHermitianTargetSequence
  - ClassicalFPP.LieCochain.relativeHermitianSourceSequence_shortExact
  - ClassicalFPP.LieCochain.relativeHermitianSourceSequence
  - ClassicalFPP.extClass_cone_representative
  - ClassicalFPP.mappingCone_liftCocycle_comp_negative_fst
  - ClassicalFPP.injectiveResolutionExtCocycle_coe
  - ClassicalFPP.injectiveResolutionExtCochain_δ
  - ClassicalFPP.injectiveResolutionExtCochain
  - ClassicalFPP.projectiveResolutionExtCocycle_coe
  - ClassicalFPP.projectiveResolutionExtCochain_δ
  - ClassicalFPP.projectiveResolutionExtCochain
  - ClassicalFPP.projectiveHomCochainFunctor_map_shortExact
  - ClassicalFPP.projectiveLinearCoyoneda_preservesHomology
  - ClassicalFPP.homCochainFunctor_additive
  - ClassicalFPP.homCochainFunctor
  - ClassicalFPP.LieCochain.relativeTensorHermitianCochainIso_naturality_right
  - ClassicalFPP.LieCochain.relativeTensorHermitianCochainIso_naturality_left
  - ClassicalFPP.LieCochain.relativeTensorHermitianCochainIso_hom_apply
  - ClassicalFPP.PairModule.tensorHermitianTranspose_precompose_factor
  - ClassicalFPP.PairModule.tensorHermitianTranspose_postcompose
  - ClassicalFPP.LieCochain.hermitianExtTransposeEquiv_relative_zero
  - ClassicalFPP.LieCochain.relativeTensorHermitianCochainIso_augmentation
  - ClassicalFPP.LieCochain.relativePairProjectiveResolutionArbitrary_π_generator_zero
  - ClassicalFPP.LieCochain.relativePairProjectiveResolutionArbitrary_π_tmul
  - ClassicalFPP.LieCochain.relativePairAugmentation_generator_zero
  - ClassicalFPP.LieCochain.relativePairTensor_hom_ext
  - ClassicalFPP.LieCochain.relativeTensorHermitianCochainIso_evaluation
  - ClassicalFPP.LieCochain.relativeTensorHermitianCochainIso
  - ClassicalFPP.LieCochain.relativePairConjugationChainIso
  - ClassicalFPP.LieCochain.relativeInducedConjugationMap_boundary
  - ClassicalFPP.LieCochain.differential_conjugate_natural_on
  - ClassicalFPP.LieCochain.relativeInducedConjugationIso
  - ClassicalFPP.LieCochain.relativeInducedConjugationMap_twice
  - ClassicalFPP.LieCochain.relativeInducedConjugationMap_generator
  - ClassicalFPP.LieCochain.relativeInducedConjugationMap
  - ClassicalFPP.LieCochain.relativeExteriorConjugation_atPoint
  - ClassicalFPP.LieCochain.relativeExteriorConjugation_involutive
  - ClassicalFPP.LieCochain.relativeExteriorConjugation_ιMulti
  - ClassicalFPP.LieCochain.relativeExteriorConjugation
  - ClassicalFPP.LieCochain.relativeQuotientConjugation_atPoint
  - ClassicalFPP.LieCochain.relativeQuotientConjugation_involutive
  - ClassicalFPP.LieCochain.relativeQuotientConjugation_mkQ
  - ClassicalFPP.LieCochain.relativeQuotientConjugation
  - ClassicalFPP.LieCochain.fullSubpair_conjugation_mem
  - ClassicalFPP.conjugateExteriorMap_involutive
  - ClassicalFPP.conjugateExteriorMap_natural
  - ClassicalFPP.PairModule.tensorHermitianCochainIso_evaluation
  - ClassicalFPP.PairModule.tensorHermitianCochainIso
  - ClassicalFPP.PairModule.tensorHermitianTransposeAddEquiv
  - ClassicalFPP.PairModule.tensorHermitianTranspose_precompose
  - ClassicalFPP.PairModule.tensorHermitianTranspose_smul
  - ClassicalFPP.PairModule.tensorHermitianTranspose_add
  - ClassicalFPP.PairModule.conjugatePairDoubleIso_hom_apply
  - ClassicalFPP.PairModule.conjugatePairDoubleIso
  - ClassicalFPP.PairModule.conjugateFunctor_additive
  - ClassicalFPP.PairModule.tensorHermitianTranspose_evaluation
  - ClassicalFPP.PairModule.tensorHermitianTranspose
  - ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_determinant_ext_pairing
  - ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_induced_pairing
  - ClassicalFPP.PairHecke.derivedHermitianExtEvaluation_formMap
  - ClassicalFPP.PairHecke.derivedHermitianExtHomEquiv_formMap
  - ClassicalFPP.PairHecke.derivedHermitianExtEvaluation
  - ClassicalFPP.PairHecke.derivedHermitianExtHomEquiv_apply
  - ClassicalFPP.PairHecke.derivedHermitianExtHomEquiv
  - ClassicalFPP.PairModule.hermitianExtTransposeEquiv_smul
  - ClassicalFPP.PairHecke.exists_bernsteinDerivedFormMap_compactType_transpose
  - ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_hermitian_cocycles
  - ClassicalFPP.PairModule.exists_hermitianExtTranspose_complex_cocycle
  - ClassicalFPP.PairModule.hermitianExtTransposeEquiv_resolution
  - ClassicalFPP.PairModule.hermitianExtTransposeEquiv_naturality_left
  - ClassicalFPP.PairModule.restrictedHermitianDual_resolutionHom
  - ClassicalFPP.PairModule.hermitianExtTransposeEquiv_mk₀
  - ClassicalFPP.PairModule.hermitianExtTransposeEquiv_extMk_succ
  - ClassicalFPP.PairModule.hermitianTranspose_injective_closed
  - ClassicalFPP.PairModule.exists_hermitianExtTranspose_cocycle
  - ClassicalFPP.PairModule.hermitianExtTransposeEquiv_apply
  - ClassicalFPP.PairModule.hermitianExtTransposeEquiv
  - ClassicalFPP.PairModule.hermitianTransposeCochainIso_naturality
  - ClassicalFPP.PairModule.hermitianTransposeCochainIso_evaluation
  - ClassicalFPP.PairModule.hermitianTransposeCochainIso
  - ClassicalFPP.PairModule.restrictedHermitianTranspose_postcompose
  - ClassicalFPP.PairModule.restrictedHermitianTransposeAddEquiv
  - ClassicalFPP.PairModule.restrictedHermitianTranspose_smul
  - ClassicalFPP.PairModule.restrictedHermitianTranspose_add
  - ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_counit_ext
  - ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_projective_cycle
  - ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_projective_cycle_of_relative_cycle
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviUntwistedDualityCyclesMap_homologyπ
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviUntwistedDualityCyclesMap_i
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviUntwistedDualityCyclesMap
  - ClassicalFPP.LieCochain.compactRelativeDualityCyclesMap_homologyπ
  - ClassicalFPP.LieCochain.compactRelativeDualityCyclesMap_i
  - ClassicalFPP.LieCochain.compactRelativeDualityCyclesMap
  - ClassicalFPP.complementaryCyclesMap_homologyπ
  - ClassicalFPP.complementaryCyclesMap_i
  - ClassicalFPP.complementaryCyclesMap
  - ClassicalFPP.LieCochain.exists_zuckermanCompactHomIsoRelativeCohomology_cocycles
  - ClassicalFPP.LieCochain.relativePairCoinvariantHomologyIso_tensor_assoc
  - ClassicalFPP.LieCochain.relativePairTensorCoinvariantAssocComparison_tmul
  - ClassicalFPP.LieCochain.relativePairTensorCoinvariantAssocComparison
  - ClassicalFPP.LieCochain.relativePairArbitraryTensorResolutionAssocHom
  - ClassicalFPP.LieCochain.relativePairArbitraryTensorResolutionAssocIso_augmentation
  - ClassicalFPP.LieCochain.relativePairArbitraryTensorResolutionAssocIso
  - ClassicalFPP.LieCochain.relativePairTensorCoinvariantChainIso_inv_tmul
  - ClassicalFPP.LieCochain.relativePairTensorCoinvariantChainIso_projection
  - ClassicalFPP.LieCochain.relativePairCoinvariantHomologyIso_hom_eq_of_lift
  - ClassicalFPP.LieCochain.relativePairTensorCochainIso_inv_duality_projection
  - ClassicalFPP.LieCochain.relativePairTensorCochainIso_inv_eval
  - ClassicalFPP.LieCochain.relativePairTensorCochainIso_hom_eval
  - ClassicalFPP.PairHecke.exists_bernsteinCompactHomIsoRelativeHomology_cycle
  - ClassicalFPP.PairHecke.exists_bernsteinCompactHomIsoDerivedCoinvariant_cycle
  - ClassicalFPP.PairHecke.exists_bernsteinCompactHomIsoCoinvariantHomology_cycle
  - ClassicalFPP.LieCochain.relativePairCoinvariantHomologyIso_apply_cycle
  - ClassicalFPP.LieCochain.relativePairCoinvariantHomologyIso_hom_eq
  - ClassicalFPP.LieCochain.relativePairCoinvariantResolutionComparison
  - ClassicalFPP.homologyComparisonIso_cycles
  - ClassicalFPP.HomologyComparison.map_homology_cycles_inv
  - ClassicalFPP.HomologyComparison.map_homology_cycles
  - ClassicalFPP.PairHecke.exists_bernsteinDerivedFormMap_compactType_eventually
  - ClassicalFPP.PairHecke.exists_bernsteinDerivedFormMap_compactHom_evaluation
  - ClassicalFPP.CompactHecke.inverseCut_eventually_id_on_finiteType
  - ClassicalFPP.PairHecke.exists_bernsteinDerivedFormMap_compactGenerator_evaluation
  - ClassicalFPP.PairHecke.exists_bernsteinDerivedFormMap_cocycle
  - ClassicalFPP.fullParabolicBottomLayerStatement
  - ClassicalFPP.PairHecke.derivedHermitianComparison_compactGenerator_eventually
  - ClassicalFPP.PairHecke.derivedHermitianComparison_compactGenerator_evaluation
  - ClassicalFPP.PairHecke.derivedHermitianComparisonNatIso_evaluation
  - ClassicalFPP.PairHecke.bernsteinDerivedHermitianDualIsoCohomology_evaluation
  - ClassicalFPP.PairModule.restrictedHermitianDual_homologyIso_evaluation
  - ClassicalFPP.PairModule.restrictedHermitianDual_homologyIso_inv_evaluation
  - ClassicalFPP.PairModule.restrictedHermitianFunctorEvaluation_naturality
  - ClassicalFPP.PairModule.restrictedHermitianFunctorEvaluation
  - ClassicalFPP.HomologyComparison.dual_homology_cycles
  - ClassicalFPP.LieCochain.compactRelativeHomologyIsoCohomology_apply_cycle
  - ClassicalFPP.complementaryHomologyIso_apply_cycle
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviOppositeContraction_coefficient
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviOppositeContraction_apply
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviOppositeDualDeterminant_positive
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviOppositeDualDeterminant_pair
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviOppositeDualDeterminant
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviOppositeVolumeCoordinate_pair
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviOppositeVolumeCoordinate
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviOppositeTopExterior_swap
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviOppositeTopExterior
  - ClassicalFPP.wedgeProduct_sameDegree_swap
  - ClassicalFPP.LieCochain.compactRelativeDualityTerm_projection
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviNormalizedContraction_coefficient
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviNormalizedContraction_apply
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviNormalizedDualDeterminant_coefficient
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviNormalizedDualDeterminant_positive
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviNormalizedDualDeterminant_pair
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviNormalizedVolumeCoordinate_pair
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviNormalizedDualDeterminant
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviNormalizedVolumeCoordinate
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviPairedTopExterior
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviDeterminantDegreeEquiv
  - ClassicalFPP.ProperThetaStableParabolic.finrank_compactLeviQuotient_sum
  - ClassicalFPP.pairedDeterminantCoordinate_pair
  - ClassicalFPP.pairedDeterminantCoordinate
  - ClassicalFPP.dualLineCoordinate_symm_one
  - ClassicalFPP.dualLineCoordinate_apply
  - ClassicalFPP.dualLineCoordinate
  - ClassicalFPP.conjugateLineCoordinate_apply
  - ClassicalFPP.conjugateLineCoordinate
  - ClassicalFPP.exteriorSumEquivOfBases_apply
  - ClassicalFPP.exteriorSumEquivOfBases
  - ClassicalFPP.exteriorSumMap_ιMulti
  - ClassicalFPP.exteriorSumMap_tmul
  - ClassicalFPP.exteriorSumMap
  - ClassicalFPP.wedgeProduct_ιMulti
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeToPositiveConjugation_apply
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeToPositiveConjugation
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviQuotientSplit_apply
  - ClassicalFPP.ProperThetaStableParabolic.compactLeviQuotientSplit
  - ClassicalFPP.complementaryPairQuotientEquiv_apply
  - ClassicalFPP.complementaryPairQuotientEquiv
  - ClassicalFPP.conjugateExteriorEquiv_ιMulti
  - ClassicalFPP.conjugateExteriorEquiv
  - ClassicalFPP.conjugateExteriorMap_comp
  - ClassicalFPP.conjugateExteriorMap_ιMulti
  - ClassicalFPP.conjugateExteriorMap
  - ClassicalFPP.ProperThetaStableParabolic.ambient_atPoint_restriction
  - ClassicalFPP.CartanPair.complexificationTheta_neg
  - ClassicalFPP.CartanPair.complexificationTheta_fixed
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerCoefficientTargetForm_atPoint
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerCoefficientSourceForm_atPoint
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerCoefficientTargetForm_positive_iff
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerCoefficientSourceForm_positive_iff
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerNormalizedCoefficient_isometry
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerCoefficientTargetForm_symm
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerCoefficientSourceForm_symm
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerCoefficientTargetForm
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerCoefficientSourceForm
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeDeterminantScalarEquiv_nonempty
  - ClassicalFPP.ProperThetaStableParabolic.compactOpposite_det_conjugate_mul
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeCartanHermitianForm_atPoint
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeCartanHermitianForm_separating
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeCartanHermitianForm_positive
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeCartanHermitianForm_symm
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeCartanHermitianForm
  - ClassicalFPP.RationalComodule.det_atPoint_conjugate_mul
  - ClassicalFPP.conj_det_mul_det_eq_one_of_pairing
  - ClassicalFPP.hermitianForm_atPoint_of_isometryEquiv
  - ClassicalFPP.lineTensorHermitianForm_atPoint
  - ClassicalFPP.lineTensorHermitianForm_cancel
  - ClassicalFPP.lineTensorHermitianForm_positive_iff
  - ClassicalFPP.lineTensorHermitianForm_symm
  - ClassicalFPP.lineTensorHermitianForm_tmul
  - ClassicalFPP.lineTensorHermitianForm
  - ClassicalFPP.lineTensorTrivialization_tmul
  - ClassicalFPP.lineTensorTrivialization
  - ClassicalFPP.separatingLeft_of_positive_re
  - ClassicalFPP.CartanPair.cartanHermitianForm_atPoint
  - ClassicalFPP.CartanPair.complexificationTheta_atPoint
  - ClassicalFPP.CartanPair.cartanHermitianForm_noncompact
  - ClassicalFPP.CartanPair.cartanHermitianForm_compact
  - ClassicalFPP.CartanPair.cartanHermitianForm_eq
  - ClassicalFPP.CartanPair.cartanHermitianForm_separating
  - ClassicalFPP.CartanPair.cartanHermitianForm_positive
  - ClassicalFPP.CartanPair.cartanHermitianForm_symm
  - ClassicalFPP.CartanPair.cartanHermitianForm
  - ClassicalFPP.complexifiedHermitianForm_separating
  - ClassicalFPP.complexifiedHermitianForm_positive
  - ClassicalFPP.complexifiedHermitianForm_re_parts
  - ClassicalFPP.complexifiedHermitianForm_symm
  - ClassicalFPP.complexifiedHermitianForm_tmul
  - ClassicalFPP.complexifiedHermitianForm
  - ClassicalFPP.RationalComodule.lineTwistTensorEquiv_colinear
  - ClassicalFPP.RationalComodule.tensorCoactionWith
  - ClassicalFPP.ProperThetaStableParabolic.normalizedLevi_atPoint_action
  - ClassicalFPP.ProperThetaStableParabolic.radicalCartanEquiv_apply
  - ClassicalFPP.ProperThetaStableParabolic.radicalCartanEquiv
  - ClassicalFPP.ProperThetaStableParabolic.isCompl_radical_compact_noncompact
  - ClassicalFPP.ProperThetaStableParabolic.radicalCompactProjection_remainder_mem
  - ClassicalFPP.ProperThetaStableParabolic.radicalCompactProjection_left
  - ClassicalFPP.ProperThetaStableParabolic.radicalCompactProjection
  - ClassicalFPP.ProperThetaStableParabolic.noncompactRadicalSubspace
  - ClassicalFPP.CartanPair.mem_noncompact_iff_killingForm_compact_zero
  - ClassicalFPP.CartanPair.compact_noncompact_killingForm
  - ClassicalFPP.ProperThetaStableParabolic.compactLevi_atPoint_mem_gradingPart
  - ClassicalFPP.ProperThetaStableParabolic.compactRadicalKillingEquiv_apply
  - ClassicalFPP.ProperThetaStableParabolic.compactRadicalKillingEquiv
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerNormalizedCoefficientEquiv_colinear
  - ClassicalFPP.ProperThetaStableParabolic.noncompactDeterminantCoefficientCoaction
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerNormalizedCoefficientEquiv
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerDeterminantLineEquiv
  - ClassicalFPP.ProperThetaStableParabolic.radicalDeterminantCancellationEquiv_colinear
  - ClassicalFPP.ProperThetaStableParabolic.radicalDeterminantCancellationEquiv
  - ClassicalFPP.RationalComodule.topExterior_atPoint_of_finrank_eq
  - ClassicalFPP.RationalComodule.determinantTensorLinearEquiv_colinear
  - ClassicalFPP.RationalComodule.determinantTensorCoaction
  - ClassicalFPP.RationalComodule.determinantLine_atPoint
  - ClassicalFPP.RationalComodule.determinantLineCoaction
  - ClassicalFPP.RationalComodule.determinantTensorLinearEquiv
  - ClassicalFPP.RationalComodule.determinantLine_finrank
  - ClassicalFPP.RationalComodule.DeterminantLine
  - ClassicalFPP.ProperThetaStableParabolic.radical_det_mul_compactOpposite_det
  - ClassicalFPP.ProperThetaStableParabolic.radical_det_eq_compact_mul_noncompact
  - ClassicalFPP.ProperThetaStableParabolic.radicalCartanEquiv_atPoint
  - ClassicalFPP.ProperThetaStableParabolic.compactRadicalComodule_radical_inclusion
  - ClassicalFPP.ProperThetaStableParabolic.noncompactRadicalCoaction_inclusion
  - ClassicalFPP.ProperThetaStableParabolic.noncompactRadicalCoaction
  - ClassicalFPP.ProperThetaStableParabolic.noncompactRadicalSubcomodule
  - ClassicalFPP.ProperThetaStableParabolic.compactRadical_det_mul_opposite_det_atPoint
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalKillingEquiv_colinear
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalKilling_atPoint_pair
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalKillingEquiv_apply
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalKillingEquiv
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalSpaceEquiv
  - ClassicalFPP.ProperThetaStableParabolic.compactPositiveRadicalSpaceEquiv
  - ClassicalFPP.ProperThetaStableParabolic.compactRadicalKillingHom
  - ClassicalFPP.ProperThetaStableParabolic.compactRadicalKillingEquiv_colinear
  - ClassicalFPP.ProperThetaStableParabolic.compactRadicalKillingEquiv_atPoint_pair
  - ClassicalFPP.ProperThetaStableParabolic.compactNegativeRadicalCoaction_inclusion
  - ClassicalFPP.ProperThetaStableParabolic.compactPositiveRadicalCoaction_inclusion
  - ClassicalFPP.ProperThetaStableParabolic.compactNegativeRadicalCoaction
  - ClassicalFPP.ProperThetaStableParabolic.compactNegativeRadicalSubcomodule
  - ClassicalFPP.ProperThetaStableParabolic.compactPositiveRadicalCoaction
  - ClassicalFPP.CartanPair.noncompactAdjointComodule_inclusion
  - ClassicalFPP.CartanPair.noncompactAdjointComodule
  - ClassicalFPP.CartanPair.noncompactAdjointSubcomodule
  - ClassicalFPP.CartanPair.noncompact_atPoint_mem
  - ClassicalFPP.CompactHecke.coinvariantEquivOfHomEquiv_mkQ
  - ClassicalFPP.CompactHecke.coinvariantEquivOfHomEquiv
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayer_compactHomIsoLeviHom
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTopDualHomEquiv
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTopTypeDualEquiv
  - ClassicalFPP.ProperThetaStableParabolic.CompactOppositeTopDualCoinvariants
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeLeviCoinvariantDualCoaction
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeDeterminantLeviCoaction
  - ClassicalFPP.ProperThetaStableParabolic.CompactOppositeDeterminantLeviSpace
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTypeCoinvariantDualHom_toLinearMap
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTypeCoinvariantDualHom
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTypeCoinvariantDualEquiv
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTypeDualIso
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTypeDualCoefficient
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTypeCoefficient
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalInvariantsIsoHom_toLinearMap
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalInvariantsIsoHom
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalInvariantsIsoEquiv
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeFiniteDualInvariantsHom_toLinearMap
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeFiniteDualInvariantsHom
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeFiniteDualInvariantsEquiv
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalCoinvariantCoaction
  - ClassicalFPP.ProperThetaStableParabolic.CompactOppositeNilradicalCoinvariants
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalIncl_colinear
  - ClassicalFPP.PairModule.finiteDualSubalgebraInvariantsHom_toLinearMap
  - ClassicalFPP.PairModule.finiteDualSubalgebraInvariantsHom
  - ClassicalFPP.PairModule.finiteDualSubalgebraInvariantComodule
  - ClassicalFPP.PairModule.subalgebraCoinvariantComodule
  - ClassicalFPP.RationalComodule.rightDualCoinvariantHomEquiv_mkQ
  - ClassicalFPP.RationalComodule.rightDualCoinvariantHomEquiv
  - ClassicalFPP.LieCochain.actionInvariantEquivHom_toLinearMap
  - ClassicalFPP.LieCochain.actionInvariantEquivHom
  - ClassicalFPP.LieCochain.actionInvariantEquiv_coe
  - ClassicalFPP.LieCochain.actionInvariantEquiv
  - ClassicalFPP.LieCochain.rationalDualActionCoinvariantsHom_apply
  - ClassicalFPP.LieCochain.rationalDualActionCoinvariantsHom_toLinearMap
  - ClassicalFPP.LieCochain.rationalDualActionCoinvariantsHom
  - ClassicalFPP.LieCochain.contragredientInvariantComodule
  - ClassicalFPP.LieCochain.contragredientAction_atPoint
  - ClassicalFPP.RationalComodule.finiteDualHom_toLinearMap
  - ClassicalFPP.RationalComodule.finiteDualHom
  - ClassicalFPP.LieCochain.actionCoinvariant_atPoint_mkQ
  - ClassicalFPP.LieCochain.actionCoinvariantProjection_toLinearMap
  - ClassicalFPP.LieCochain.actionCoinvariantProjection
  - ClassicalFPP.LieCochain.actionCoinvariantComodule
  - ClassicalFPP.LieCochain.rationalActionCoinvariantSubcomodule
  - ClassicalFPP.LieCochain.actionCoinvariantRelations_atPoint_mem
  - ClassicalFPP.PairModule.finiteDualSubalgebraInvariantsEquiv
  - ClassicalFPP.LieCochain.dualActionCoinvariantsEquiv_apply
  - ClassicalFPP.LieCochain.dualActionCoinvariantsEquiv
  - ClassicalFPP.LieCochain.dualActionInvariant_eq_annihilator
  - ClassicalFPP.LieCochain.ActionCoinvariants
  - ClassicalFPP.LieCochain.actionCoinvariantRelations
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayer_compactHomIsoFactoredInvariants
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTopInvariantTensorEquiv
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeFactoredTopInvariantCoinvariants
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTensorNilradicalInvariantsHom
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTensorInvariantCoaction
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTensorNilradicalInvariantsEquiv
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalInvariants_colinear
  - ClassicalFPP.LieCochain.tensorActionInvariantsEquiv_tmul
  - ClassicalFPP.LieCochain.tensorActionInvariantsEquiv_coe
  - ClassicalFPP.LieCochain.tensorActionInvariantsEquiv
  - ClassicalFPP.LieCochain.tensorActionInvariant_eq_range
  - ClassicalFPP.LieCochain.tensorRightAction
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayer_compactHomIsoTopInvariants
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTopHomologyIso
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeTopInvariantCoinvariants
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalInvariantCoaction
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalInvariants
  - ClassicalFPP.LieCochain.compactTopHomologyIso
  - ClassicalFPP.LieCochain.compactAbsoluteChain_isZero_above_dim
  - ClassicalFPP.CompactHecke.coinvariantKernelEquiv_coe
  - ClassicalFPP.CompactHecke.coinvariantKernelEquiv
  - ClassicalFPP.CompactHecke.rationalKernelInclusion
  - ClassicalFPP.CompactHecke.coinvariantMap_injective
  - ClassicalFPP.LieCochain.compactTopDegreeCyclesEquiv
  - ClassicalFPP.LieCochain.topDegreeCyclesHom
  - ClassicalFPP.LieCochain.topCycleComodule
  - ClassicalFPP.LieCochain.rationalTopCycleSubcomodule
  - ClassicalFPP.LieCochain.topDegreeBoundary_colinear
  - ClassicalFPP.LieCochain.actionInvariantSubmodule_colinear
  - ClassicalFPP.LieCochain.actionInvariantComodule
  - ClassicalFPP.LieCochain.rationalActionInvariantSubcomodule
  - ClassicalFPP.LieCochain.actionInvariantSubmodule_atPoint_mem
  - ClassicalFPP.LieCochain.topDegreeCyclesEquiv_coe
  - ClassicalFPP.LieCochain.topDegreeCyclesEquiv
  - ClassicalFPP.LieCochain.topDegreeBoundary_ker_eq_range
  - ClassicalFPP.LieCochain.topDegreeBoundary
  - ClassicalFPP.LieCochain.topCyclesEquiv
  - ClassicalFPP.LieCochain.boundary_top_ker_eq_range
  - ClassicalFPP.LieCochain.invariantChainInclusion_injective
  - ClassicalFPP.LieCochain.boundary_top_eq_zero_iff
  - ClassicalFPP.LieCochain.volumeChainMap_top_apply
  - ClassicalFPP.LieCochain.differential_zero_eq_zero_iff
  - ClassicalFPP.LieCochain.invariantChainInclusion
  - ClassicalFPP.LieCochain.mem_actionInvariantSubmodule
  - ClassicalFPP.LieCochain.actionInvariantSubmodule
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeLeviCoefficient_action_nilradical
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeLeviCoefficient_tensor_action_nilradical
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradical_trace_ad_eq_zero
  - ClassicalFPP.ProperThetaStableParabolic.finrank_compactOppositeNilradical
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalHomology_isZero_above_degree
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayer_compactHomIsoNilradicalHomology
  - ClassicalFPP.LieCochain.CompactAbsoluteChains
  - ClassicalFPP.LieCochain.compactAbsoluteChainProjection
  - ClassicalFPP.LieCochain.compactAbsoluteBoundary
  - ClassicalFPP.LieCochain.compactAbsoluteBoundary_projection
  - ClassicalFPP.LieCochain.compactAbsoluteChainComplex
  - ClassicalFPP.trace_ad_eq_zero_of_surjective_derivation
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradical
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalChainComplex
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeNilradicalChainIso
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeRadicalSubcomodule
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeRadicalCoaction
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeLeviQuotientRadicalEquiv
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeLeviQuotientRadicalEquiv_symm_atPoint
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeLeviQuotientRadicalEquiv_colinear
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeLeviTangent_toSubmodule
  - ClassicalFPP.ProperThetaStableParabolic.isCompl_compactOppositeLevi_radical
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeRadicalIntersectionEquiv
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeLeviQuotientEquiv
  - ClassicalFPP.ProperThetaStableParabolic.finrank_compactOppositeLeviQuotient
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeRelativeHomology_isZero_above_degree
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeLeviTangent
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeLeviTangentPair
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeLeviTangentPair_full
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeLeviTangentPair_inclusion
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeLeviTangentPair_adjoint
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeParabolicPair_adjoint_differential
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayer_compactHomIsoRelativeHomology
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeParabolicPair_preservesBracket
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeLeviCoefficient
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeMultiplicityCoefficient
  - ClassicalFPP.ProperThetaStableParabolic.compactOppositeInduced_compactHomIsoDerivedCoinvariant
  - ClassicalFPP.ProperThetaStableParabolic.compactBottomLayer_compactHomIsoDerivedCoinvariant
  - ClassicalFPP.PairHecke.bernsteinCompactHomIsoDerivedCoinvariant
  - ClassicalFPP.PairHecke.bernsteinCompactHomIsoInducedDerivedCoinvariant
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact multiplicities over the inducing Lie algebra

**Theorem.** Let $(\mathfrak k,K)$, $(\mathfrak k,M)$ and $(\mathfrak h,M)$ be compatible algebraic pairs, where $\mathfrak h\subseteq\mathfrak k$. Assume that the tangent map of $K$ surjects onto $\mathfrak k$, that algebraic points separate both compact coordinate Hopf algebras, and that both Hopf algebras are direct sums of finite-dimensional subcoalgebras, with $\mathbb C1$ a summand for $K$. Assume that the categories of algebraic $(\mathfrak k,M)$-modules and $(\mathfrak h,M)$-modules have enough projective objects. Let $\Pi$ denote Bernstein induction from $(\mathfrak k,M)$ to $(\mathfrak k,K)$. For $\mathfrak a=\mathfrak h,\mathfrak k$, let $C_{\mathfrak a}$ denote simultaneous Lie algebra and rational $M$-coinvariants, namely the largest quotient with trivial Lie action and trivial $M$-coaction.

For every finite-dimensional $(\mathfrak k,K)$-module $T$, every algebraic $(\mathfrak k,M)$-module $V$, and every $n\in\mathbb N$, there is a linear isomorphism
$$
\operatorname{Hom}_{(\mathfrak k,K)}(T,L_n\Pi(V))
\simeq (L_nC_{\mathfrak k})(V\otimes T_M^\vee),
$$
where $T_M^\vee$ is the ordinary contragredient after restricting the compact group to $M$. For every algebraic $(\mathfrak h,M)$-module $Z$, put $I(Z)=U(\mathfrak k)\otimes_{U(\mathfrak h)}Z$. There is also a linear isomorphism
$$
\operatorname{Hom}_{(\mathfrak k,K)}(T,L_n\Pi(I(Z)))
\simeq (L_nC_{\mathfrak h})
  \bigl(Z\otimes\operatorname{Res}_{\mathfrak h}(T_M^\vee)\bigr).
$$

**Proof.** The compact multiplicity comparison and the tensor–coinvariant comparison identify the first space with the homology of simultaneous coinvariants of a projective resolution of $V$, tensored with $T_M^\vee$. Tensoring with this finite-dimensional module is exact and preserves projective objects. The resulting complex therefore computes the asserted left derived coinvariants. For the second isomorphism, the enveloping tensor identity gives
$$
I\bigl(Z\otimes\operatorname{Res}_{\mathfrak h}(T_M^\vee)\bigr)
\simeq I(Z)\otimes T_M^\vee.
$$
Apply $L_nC_{\mathfrak k}$ to this isomorphism, and then apply the verified Shapiro comparison. $\square$

**Proposition.** Let $\mathfrak q=\mathfrak l+\mathfrak u$ be the prescribed theta-stable parabolic, let $Z$ be an algebraic Levi module, and let $U_Z$ be the compactly generated submodule of normalized opposite induction defining the bottom-layer map. Put $\overline{\mathfrak q}_c=\overline{\mathfrak q}\cap\mathfrak k$, and let $V_Z$ be the normalized Levi coefficient restricted to $(\overline{\mathfrak q}_c,M)$. For every finite-dimensional $(\mathfrak k,K)$-module $T$ and every $n\in\mathbb N$,
$$
\operatorname{Hom}_{(\mathfrak k,K)}(T,L_n\Pi(U_Z))
\simeq (L_nC_{\overline{\mathfrak q}_c})
\bigl(V_Z\otimes\operatorname{Res}_{\overline{\mathfrak q}_c}(T_M^\vee)\bigr).
$$

**Proof.** The actual compact opposite-parabolic adjoint action preserves brackets by injectivity of its inclusion into $\mathfrak k$. The existing construction of projective objects therefore applies to both pair categories. Apply the preceding theorem to compact opposite induction, and transport the result along its verified isomorphism with $U_Z$. $\square$

**Proposition.** With the preceding notation, assume that the compact coordinate algebra of $M$ has a normalized algebraic integral. Write $\mathfrak m$ for the image of its differentiated inclusion in $\overline{\mathfrak q}_c$. For an algebraic coefficient $Y$, let $H_n(\overline{\mathfrak q}_c,M;Y)$ denote the homology of the relative Chevalley--Eilenberg chain complex, whose terms are rational $M$-coinvariants of $\bigwedge^n(\overline{\mathfrak q}_c/\mathfrak m)\otimes Y$. For every $T,Z,n$ as above,
$$
\operatorname{Hom}_{(\mathfrak k,K)}(T,L_n\Pi(U_Z))
\simeq H_n\bigl(\overline{\mathfrak q}_c,M;
V_Z\otimes\operatorname{Res}_{\overline{\mathfrak q}_c}(T_M^\vee)\bigr).
$$

**Proof.** The image of the differentiated compact Levi is stable under every algebraic compact point. Restrict the adjoint coaction to this image. Its tangent inclusion is surjective by construction, and its adjoint coaction and differential agree with those of the compact opposite parabolic. Apply the existing relative projective-resolution computation to the simultaneous coinvariants in the preceding proposition. $\square$

**Proposition.** Put $\overline{\mathfrak n}_c=\overline{\mathfrak u}\cap\mathfrak k$ and $S=\dim(\mathfrak u\cap\mathfrak k)$. There is a complex linear isomorphism
$$
\overline{\mathfrak q}_c/\mathfrak m\simeq\overline{\mathfrak n}_c,
\qquad \dim_{\mathbb C}(\overline{\mathfrak q}_c/\mathfrak m)=S.
$$
For every algebraic $(\overline{\mathfrak q}_c,M)$-module $Y$ and every $n>S$,
$$
H_n(\overline{\mathfrak q}_c,M;Y)=0.
$$

**Proof.** The compact Levi tangent algebra equals the intersection of the Levi algebra with $\mathfrak k$. The opposite Levi retraction preserves $\mathfrak k$, so the Levi and nilradical decomposition of the opposite parabolic restricts to a direct sum decomposition of its compact intersection. Taking the quotient gives the asserted linear isomorphism. Conjugation identifies the real dimensions of the compact positive and negative nilradicals, hence their complex dimensions agree. Every relative chain term above degree $S$ vanishes because its exterior power does, and therefore its homology vanishes. $\square$

**Proposition.** Equip the compact opposite nilradical, regarded as a subspace of $\overline{\mathfrak q}_c$, with the restricted rational adjoint $M$-coaction. Equip $\overline{\mathfrak q}_c/\mathfrak m$ with the quotient adjoint coaction. The canonical linear identification $e$ of this quotient with the compact opposite nilradical intertwines these coactions:
$$
(e\otimes\operatorname{id})\circ\delta_{\mathrm{quot}}
=\delta_{\mathrm{nil}}\circ e.
$$
Here $\delta_{\mathrm{quot}}$ and $\delta_{\mathrm{nil}}$ denote the two stated rational coactions.

**Proof.** The compact opposite nilradical is the intersection of the compact Lie algebra with the negative grading subspace. The negative grading subspace is a rational compact Levi subcomodule, so its compact intersection is stable under every algebraic compact point. Separation by algebraic points gives the restricted rational coaction. The inverse of $e$ sends a nilradical vector to its quotient class. The inclusion and quotient projection commute with the compact point actions, so the inverse of $e$ does as well. Invertibility gives the point identity for $e$, and separation by algebraic points gives the displayed coaction identity. $\square$

**Proposition.** For a rational $M$-module $V$, let $V_M$ denote its largest rational quotient with trivial coaction. Let $Y$ be an algebraic $(\overline{\mathfrak q}_c,M)$-module. Put
$$
C_j(\overline{\mathfrak n}_c;Y)=\bigwedge^j\overline{\mathfrak n}_c\otimes Y,
$$
with the ordinary Lie algebra boundary and the diagonal rational compact Levi coaction. Let $C_\bullet(\overline{\mathfrak q}_c,M;Y)$ be the compact relative chain complex defined above. Nilradical inclusion induces an isomorphism of complexes
$$
C_\bullet(\overline{\mathfrak n}_c;Y)_M
\simeq C_\bullet(\overline{\mathfrak q}_c,M;Y).
$$

**Proof.** The nilradical bracket and the restricted coefficient action commute with the rational compact Levi action, so the ordinary boundary descends to compact coinvariants. The equivariant quotient identification from the preceding proposition induces equivalences on exterior chains and then on their compact coinvariants. The existing compact exterior comparison identifies these terms with the actual relative terms. On every exterior representative, the resulting inverse sends a nilradical chain to its relative class. Naturality of the ordinary Lie algebra boundary under nilradical inclusion and compatibility of relative projection with the boundary prove that the termwise equivalences commute with the differentials. $\square$

**Proposition.** For every $x\in\overline{\mathfrak n}_c$,
$$
\operatorname{tr}_{\mathbb C}(\operatorname{ad}_{\overline{\mathfrak n}_c}x)=0.
$$
Moreover, $\dim\overline{\mathfrak n}_c=S$, and for every coefficient $Y$ and every $n>S$,
$$
H_n\bigl(C_\bullet(\overline{\mathfrak n}_c;Y)_M\bigr)=0.
$$

**Proof.** The differentiated compact Levi action supplies the grading derivation $D$ on the actual compact opposite nilradical. Its kernel is contained in the intersection of the Levi algebra and the opposite nilradical, which is zero. Finite dimensionality makes $D$ surjective. For every $x=Dy$, the derivation identity gives $\operatorname{ad}(x)=[D,\operatorname{ad}(y)]$, whose trace vanishes. The dimension equality is the preceding quotient dimension calculation, and homology vanishing follows from the verified chain isomorphism and relative vanishing. $\square$

**Proposition.** With the normalized restricted Levi coefficient $V_Z$, the compact bottom-layer coefficient $U_Z$, and the compact type $T$ defined above, for every $n\in\mathbb N$ there is an isomorphism
$$
\operatorname{Hom}_{(\mathfrak k,K)}(T,L_n\Pi(U_Z))
\simeq H_n\Bigl(C_\bullet\bigl(\overline{\mathfrak n}_c;
V_Z\otimes\operatorname{Res}_{\overline{\mathfrak q}_c}(T_M^\vee)\bigr)_M\Bigr).
$$

**Proof.** Compose the verified actual compact multiplicity comparison with the homology isomorphism induced by the inverse of the preceding chain isomorphism. The coefficient retains its normalized rational compact action throughout. $\square$

**Proposition.** The compact opposite nilradical acts trivially on the normalized restricted Levi coefficient $V_Z$. For every algebraic $(\overline{\mathfrak q}_c,M)$-module $W$, every $x\in\overline{\mathfrak n}_c$, every $v\in V_Z$, and every $w\in W$,
$$
x\cdot(v\otimes w)=v\otimes(x\cdot w).
$$

**Proof.** The opposite Levi projection vanishes on the opposite nilradical. Since the normalized Levi coefficient is inflated along this projection, its nilradical action is zero. The tensor action is the sum of the actions on the two factors, so only the second summand remains. $\square$

**Proposition.** Let $Y$ be an algebraic $(\overline{\mathfrak q}_c,M)$-module. Define its nilradical-invariant subspace by
$$
Y^{\overline{\mathfrak n}_c}=\{y\in Y:x\cdot y=0\text{ for every }x\in\overline{\mathfrak n}_c\}.
$$
This subspace has the restricted rational compact Levi coaction. Let $\det\overline{\mathfrak n}_c=\bigwedge^S\overline{\mathfrak n}_c$, with its exterior rational coaction. There is a canonical complex linear isomorphism
$$
H_S\bigl(C_\bullet(\overline{\mathfrak n}_c;Y)_M\bigr)
\simeq\bigl(\det\overline{\mathfrak n}_c\otimes Y^{\overline{\mathfrak n}_c}\bigr)_M.
$$
This includes $S=0$.

**Proof.** The nilradical has trace-free adjoint operators. The canonical tensor inclusion from the determinant line tensored with invariant coefficients therefore identifies its image with the top cycles. To prove bijectivity one may choose a nonzero volume form; the resulting identity for the top boundary proves the assertion for the canonical inclusion itself. This inclusion respects the rational compact coactions. Normalized compact averaging makes rational compact coinvariants preserve kernels. There are no incoming boundaries, because the exterior chains above dimension $S$ vanish. When $S=0$, the nilradical is zero, every coefficient is invariant, and both the outgoing and incoming differentials vanish. These observations give the asserted isomorphism in every dimension. $\square$

**Corollary.** For every finite-dimensional compact type $T$ and every Levi module $Z$ as above,
$$
\operatorname{Hom}_{(\mathfrak k,K)}(T,L_S\Pi(U_Z))
\simeq\Bigl(\det\overline{\mathfrak n}_c\otimes
\bigl(V_Z\otimes\operatorname{Res}_{\overline{\mathfrak q}_c}(T_M^\vee)\bigr)^{\overline{\mathfrak n}_c}\Bigr)_M.
$$

**Proof.** Apply the preceding proposition to the normalized tensor coefficient in the verified compact multiplicity comparison. $\square$

**Proposition.** Let $W$ be any algebraic $(\overline{\mathfrak q}_c,M)$-module. The canonical tensor inclusion induces an isomorphism of rational $M$-modules
$$
V_Z\otimes W^{\overline{\mathfrak n}_c}
\simeq (V_Z\otimes W)^{\overline{\mathfrak n}_c}.
$$
No finite-dimensionality assumption on $V_Z$ is required. Consequently
$$
\operatorname{Hom}_{(\mathfrak k,K)}(T,L_S\Pi(U_Z))
\simeq\Bigl(\det\overline{\mathfrak n}_c\otimes
\bigl(V_Z\otimes (\operatorname{Res}_{\overline{\mathfrak q}_c}(T_M^\vee))^{\overline{\mathfrak n}_c}\bigr)\Bigr)_M.
$$

**Proof.** The nilradical acts trivially on $V_Z$. Tensoring with a trivial complex module commutes with taking invariant vectors: contractions by linear functionals on the first factor reduce the assertion to the defining invariant equations, and right exactness of tensor products identifies the required range. The resulting canonical inclusion is rationally equivariant, since both the invariant subspace inclusion and tensoring preserve the compact coaction. Apply its exterior coefficient map and pass to rational compact coinvariants. Composing with the preceding corollary gives the displayed multiplicity formula. $\square$

**Proposition.** Let $E$ be an algebraic $(\mathfrak a,M)$-module and $\mathfrak n\subseteq\mathfrak a$ a Lie subalgebra. Define $E_{\mathfrak n}=E/(\mathfrak n E)$, where $\mathfrak n E$ is the linear span of all $x\cdot e$ with $x\in\mathfrak n$ and $e\in E$. For the ordinary contragredient $E^\vee$,
$$
(E_{\mathfrak n})^\vee\simeq(E^\vee)^{\mathfrak n}.
$$
The isomorphism sends a functional on the quotient to its composition with the quotient map. This linear assertion does not require finite dimensionality. For finite-dimensional algebraic pair modules it is verified for the actual ordinary contragredient action.

**Proof.** A functional is annihilated by the contragredient action precisely when it vanishes on every $x\cdot e$. Such functionals form the annihilator of $\mathfrak n E$. Apply the existing canonical equivalence between the dual of a quotient and the annihilator of the subspace. The actual finite-dimensional contragredient satisfies $(x\cdot\varphi)(e)=-\varphi(x\cdot e)$, so it is a special case. $\square$

**Proposition.** Let $T_{\overline{\mathfrak n}_c}=T/(\overline{\mathfrak n}_cT)$, with its descended rational $M$-coaction. The ordinary dual of this quotient identifies rationally with the nilradical invariants of the prescribed restricted compact contragredient. With the actual normalized Levi coefficient $V_Z$ and $S=\dim\overline{\mathfrak n}_c$, there is a complex linear isomorphism
$$
\operatorname{Hom}_{(\mathfrak k,K)}(T,L_S\Pi(U_Z))
\simeq\operatorname{Hom}_M\bigl(T_{\overline{\mathfrak n}_c},\det\overline{\mathfrak n}_c\otimes V_Z\bigr).
$$
This includes $S=0$ and arbitrary algebraic inducing modules $Z$.

**Proof.** The span of nilradical action images is stable under every compact algebraic point. It therefore has the restricted rational coaction, and the quotient has the descended coaction. The transpose of the quotient projection is colinear for the ordinary contragredient coactions. Its image is the annihilator of the action-image subspace, which is precisely the contragredient invariant subspace. Restriction commutes with the finite contragredient by the existing isomorphism of algebraic pair modules; restricting that isomorphism to nilradical invariants gives the identification for the actual prescribed restricted contragredient. Extend this comparison through the normalized Levi coefficient and the actual determinant line in the preceding multiplicity formula. Reassociation, normalized compact averaging and the existing finite tensor--Hom equivalence identify the resulting compact coinvariants with the displayed rational intertwiner space. $\square$

**Proposition.** Put $N=\overline{\mathfrak u}\cap\mathfrak k$ and $V=\mathfrak u\cap\mathfrak p$, and write $\det E=\bigwedge^{\dim E}E$ for a finite-dimensional complex vector space $E$. The actual rational compact Levi representations satisfy
$$
\det\mathfrak u\otimes\det N\simeq\det V.
$$
For the actual normalized restricted inducing coefficient $V_Z$, the bottom-layer coefficient satisfies
$$
\det N\otimes V_Z\simeq\det V\otimes Z
$$
as a rational compact Levi representation. These assertions include induction degree zero. A scalar normalization of the isomorphisms is chosen; compatibility with the inducing Hermitian form is not asserted here.

**Proof.** The Killing form pairs $N$ perfectly with $\mathfrak u\cap\mathfrak k$. The pairings are invariant under the actual rational compact Levi actions, so their determinants are reciprocal. The compact and noncompact Cartan projections preserve the radical and identify it with $(\mathfrak u\cap\mathfrak k)\oplus V$. The noncompact summand is stable because it is the Killing-orthogonal complement of $\mathfrak k$ in $\mathfrak g$. Thus the determinant of the radical is the product of the two summand determinants. Cancelling the compact factors gives the first identity. Top exterior powers are one-dimensional, including the zeroth exterior power of the zero space. Any chosen linear identification of the two sides therefore intertwines their point actions. Separation by algebraic points proves equality of the rational coactions. The normalized inducing action is the original action multiplied by the radical determinant. Applying the same cancellation to its tensor product with $\det N$ gives the second isomorphism for the actual coefficient in the preceding compact multiplicity formula. $\square$

**Proposition.** Let $b$ be an invariant Hermitian form on the inducing module $Z$, and put $N=\overline{\mathfrak u}\cap\mathfrak k$ and $V=\mathfrak u\cap\mathfrak p$. Choose a scalar identification $\varphi:\det N\xrightarrow{\sim}\mathbb C$. Let $e:\det N\xrightarrow{\sim}\det V$ be the underlying line identification used in the verified normalized coefficient comparison, and put $\psi=\varphi\circ e^{-1}$. The actual normalized coefficient $\det N\otimes V_Z$ and the coefficient $\det V\otimes Z$ have invariant Hermitian forms defined on pure tensors by
$$
B_N(\xi\otimes z,\eta\otimes w)=\overline{\varphi(\xi)}\varphi(\eta)b(z,w),\qquad
B_V(a\otimes z,c\otimes w)=\overline{\psi(a)}\psi(c)b(z,w).
$$
The actual rational coefficient comparison $E=e\otimes 1$ satisfies $B_V(Ex,Ey)=B_N(x,y)$ for all $x,y$. Each coefficient form is positive definite if and only if $b$ is positive definite. These statements include induction degree zero and allow indefinite inducing forms.

**Proof.** The positive real Cartan form extends algebraically to the positive Hermitian form $-\kappa(\overline{x},\theta y)$ on the complexified Lie algebra, where $\kappa$ is the complex Killing form. Algebraic compact point actions commute with $\theta$. The Cartan form is therefore invariant at every pair of conjugate compact algebraic points. Restriction gives a positive separating invariant form on the actual compact opposite nilradical $N$. Applying the determinant identity for a perfect sesquilinear pairing proves that the determinant character of $N$ is unitary for the algebraic compact Levi real form. The normalized Levi form equals the original inducing form and remains invariant by the previously verified determinant-twist comparison. Consequently $B_N$ is invariant. The equality $\psi\circ e=\varphi$ proves the full displayed isometry, independently of the signature of $b$. Rational equivariance of $E$ then proves invariance of $B_V$. The scalar identifications trivialize the tensor lines by linear isomorphisms, so positivity of either tensor form is equivalent to positivity of $b$. $\square$

This identifies compatible invariant forms on the actual coefficients. Identification with the Hermitian form produced by compact derived induction remains a separate assertion.

**Proposition.** Put $S=\dim_{\mathbb C}N$, $N=\overline{\mathfrak u}\cap\mathfrak k$, $C=\mathfrak u\cap\mathfrak k$, and $W=\mathfrak k/\mathfrak m$, where $\mathfrak m$ is the actual compact Levi tangent algebra. Addition modulo $\mathfrak m$ identifies $C\oplus N$ with $W$. Real conjugation induces a conjugate-linear isomorphism $c:N\to C$. Write $j_C:C\to W$ and $j_N:N\to W$ for the resulting inclusions. Fix $\varphi:\bigwedge^S N\xrightarrow{\sim}\mathbb C$. There is a scalar coordinate $\Omega:\bigwedge^{2S}W\xrightarrow{\sim}\mathbb C$ satisfying
$$
\Omega\left((\bigwedge^S j_C)(\bigwedge^S c)(x)\wedge(\bigwedge^S j_N)(y)\right)
=\overline{\varphi(x)}\varphi(y)
\qquad\left(x,y\in\bigwedge^S N\right).
$$
The scalar identification $\varepsilon:(\bigwedge^{\dim W}W)^*\xrightarrow{\sim}\mathbb C$ defined by the dual coordinate satisfies $\varepsilon^{-1}(1)=\Omega$, with the actual degree identification $\dim W=2S$ understood. In particular the displayed expression is positive on every nonzero diagonal vector.

Let $U$ be any complex vector space, let $u\in U$, and let $v:\{1,\ldots,S\}\to N$. Contraction of the conjugate nilradical exterior vector, with coefficient $\varepsilon^{-1}(1)\otimes u$, evaluated on $j_N\circ v$, equals
$$
\overline{\varphi(x)}\varphi\left(\bigwedge_i v_i\right)u.
$$
For $u=b(z,w)\in\mathbb C$, this is precisely the previously verified coefficient pairing on $x\otimes z$ and $(\bigwedge_i v_i)\otimes w$. No positivity assumption on the inducing Hermitian form $b$ is required. These statements include $S=0$.

**Proof.** The existing complementary-subspace quotient equivalence identifies $C\oplus N$ with the actual quotient $W$. The real conjugation on the complexified Lie algebra exchanges $N$ and $C$. The exterior universal property gives its conjugate-linear exterior isomorphism. Exterior multiplication identifies $\bigwedge^S C\otimes\bigwedge^S N$ with $\bigwedge^{2S}W$. Compose the inverse of this last equivalence with the coordinates $\overline{\varphi\circ(\bigwedge^S c)^{-1}}$ and $\varphi$, followed by scalar multiplication. This gives the displayed formula for $\Omega$. Evaluation on $\Omega^{-1}(1)$ defines the dual coordinate and gives $\varepsilon^{-1}(1)=\Omega$. The diagonal scalar is $|\varphi(x)|^2$. Finally the existing determinant-chain contraction formula evaluates the volume on the exterior product; substitution gives the asserted cochain and coefficient formulas. $\square$

The order of the exterior factors in this assertion is explicit: the conjugate positive factor precedes the opposite factor. Compatibility with the actual Shapiro and derived Hermitian comparisons, including their signs and averaging, remains to be proved. The proposition does not identify the entire derived form or establish survival in the selected irreducible module.

**Proposition.** Let $(\mathfrak a,M)$ be an algebraic pair over $\mathbb C$, with $\mathfrak a$ finite dimensional. Let $\mathfrak h\subseteq\mathfrak a$ be the rationally stable image of $\operatorname{Lie}M$, equipped with its induced algebraic pair structure, and suppose that differentiation of the adjoint coaction is the Lie bracket. Suppose that the trace of the $\mathfrak h$-action on $W=\mathfrak a/\mathfrak h$ vanishes. Fix an algebraic coefficient $Y$, put $m=\dim W$ and $D=(\bigwedge^mW)^*$, and give $D\otimes Y$ the determinant-twisted coefficient structure. Assume that algebraic points separate the coordinate Hopf algebra of $M$, and choose a direct-sum decomposition into subcoalgebras containing the one-dimensional trivial subcoalgebra. Denote by $A$ the resulting normalized rational averaging projection.

Let $q:\mathfrak a\to W$ be the quotient map, and let $q_*$ be its exterior extension on chains, acting identically on coefficients. For $j+k=m$, let $\mathscr D_{j,k}$ be the compact relative duality map defined by the exterior quotient comparison, complementary determinant contraction on rational coinvariants, and pullback of equivariant cochains along $q$. For every absolute chain $z\in\bigwedge^j\mathfrak a\otimes(D\otimes Y)$ and every $v:\{1,\ldots,k\}\to\mathfrak a$,
$$
\mathscr D_{j,k}([z])(v)=\operatorname{contr}_{m,j,k}\bigl(A(q_*z)\bigr)(q\circ v).
$$
Here $[z]$ is the image in compact relative chains, and contraction is defined on elementary tensors by
$$
\operatorname{contr}_{m,j,k}\bigl(\xi\otimes(\omega\otimes y)\bigr)(w)
=\omega\left(\xi\wedge\bigwedge_i w_i\right)y.
$$

**Proof.** The verified exterior comparison takes $[z]$ to the rational coinvariant class of $q_*z$. The verified determinant comparison takes this class to contraction of its averaged representative. Pullback of the resulting equivariant cochain along $q$ evaluates it on $q\circ v$. Composing these three identities gives the displayed equality. $\square$

This evaluates the actual relative duality term. Its compatibility with the Shapiro maps and the morphisms defining the derived Hermitian pairing remains a separate assertion.

**Proposition.** Retain the actual compact parabolic notation $N,C,W,c,j_N,j_C$ and determinant coordinate $\varphi$ of the preceding determinant proposition, and put $S=\dim N$ and $a=(-1)^{S^2}$. Write $J_N=\bigwedge^S j_N$, $J_C=\bigwedge^S j_C$ and $c_S=\bigwedge^S c$. If $\Omega$ is the preceding conjugate-first volume coordinate, define the opposite-first volume coordinate by $\Omega_{\mathrm{op}}=a\Omega$. Then
$$
J_Nx\wedge J_Cc_Sy=a\bigl(J_Cc_Sy\wedge J_Nx\bigr),\qquad
\Omega_{\mathrm{op}}(J_Nx\wedge J_Cc_Sy)=\overline{\varphi(y)}\varphi(x)
\quad(x,y\in\bigwedge^S N).
$$
The dual coordinate $\varepsilon_{\mathrm{op}}$ associated with $\Omega_{\mathrm{op}}$ gives the same displayed pairing by contraction with $\varepsilon_{\mathrm{op}}^{-1}(1)$. Its value on every nonzero diagonal vector is positive.

More generally, if $U$ is a complex vector space, $u\in U$, and $v:\{1,\ldots,S\}\to N$, contraction of the opposite nilradical exterior chain $J_Nx$, with coefficient $\varepsilon_{\mathrm{op}}^{-1}(1)\otimes u$, against the conjugate positive arguments $j_C\circ c\circ v$ equals
$$
\overline{\varphi(\bigwedge_i v_i)}\varphi(x)u.
$$
For $u=b(z,w)$ this is the coefficient Hermitian pairing of $(\bigwedge_i v_i)\otimes z$ with $x\otimes w$. The assertion holds for indefinite inducing forms and for $S=0$.

**Proof.** Graded commutation in the Clifford algebra of the zero quadratic form gives the exterior sign $(-1)^{S^2}$. The previously verified conjugate-first volume formula and $a^2=1$ give the opposite-first formula. The inverse image of one under a dual line coordinate is its original volume functional. The diagonal value is $|\varphi(x)|^2$, which is positive when $x\ne0$. The determinant-chain contraction formula now gives the final identities with the stated argument order. $\square$

**Proposition.** Let $K$ be a chain complex and $L$ a cochain complex of complex vector spaces, both concentrated in degrees $0,\ldots,m$. Suppose that for every $j+k=m$ there is a linear isomorphism $e_{j,k}:K_j\to L^k$, and that these isomorphisms satisfy
$$
e_{j,k+1}d_K=(-1)^{j+1}d_Le_{j+1,k}\qquad(j+1+k=m).
$$
Let $F_{j,k}:H_j(K)\to H^k(L)$ be the complementary homology isomorphism constructed from these term maps. If $x$ and $y$ are cycle representatives with $e_{j,k}(x)=y$, then $F_{j,k}[x]=[y]$. In particular this holds for the actual compact relative homology--cohomology comparison and its determinant contraction term. No additional scalar occurs on the middle cycle representative.

**Proof.** The inverse complementary comparison satisfies the verified identity on cycles and opcycles induced by $e_{j,k}^{-1}$. Apply that identity to $y$. The hypothesis $e_{j,k}(x)=y$ and the injectivity of homology into opcycles give $F_{j,k}^{-1}[y]=[x]$. Applying $F_{j,k}$ proves the assertion. The actual compact relative comparison is precisely this complementary construction for the verified relative contraction terms. $\square$

The exterior-order correction and the passage through complementary homology are thus established. Compatibility of the actual Shapiro multiplicity maps with the morphisms defining the derived Hermitian pairing remains to be proved.

**Proposition.** Let $(\mathfrak g,K)$ be an algebraic pair over $\mathbb C$, equipped with compatible conjugations of its Lie and coordinate algebras. Assume that algebraic points separate the coordinate Hopf algebra and fix a normalized algebraic left integral. Write $V^h$ for the rational Hermitian dual, namely the restricted dual of the conjugate module, and $\operatorname{ev}_V$ for its evaluation pairing. If $C_\bullet$ is any chain complex of algebraic pair modules, let
$$
U_n:H_n(C_\bullet)^h\xrightarrow{\sim}H^n(C_\bullet^h)
$$
be the canonical dual-homology isomorphism. For every functional $f\in H_n(C_\bullet)^h$, every dual cocycle $\alpha$ with $[\alpha]=U_nf$, and every cycle $z\in C_n$,
$$
\operatorname{ev}_{C_n}(\alpha,z)=\operatorname{ev}_{H_n(C_\bullet)}(f,[z]).
$$
The assertion also holds in inverse form for every dual cocycle, with $f=U_n^{-1}[\alpha]$.

Now let $\mathcal B$ and $\Gamma$ be the algebraic Bernstein and Zuckerman functors for a compact restriction of algebraic pairs, with the finite-dimensional subcoalgebra decompositions and normalized algebraic integrals used in their constructions. Assume compatible conjugations and enough projectives in the inducing category. Fix a natural isomorphism $\eta:(\mathcal B(-))^h\xrightarrow{\sim}\Gamma((-)^h)$, and let
$$
\delta_n:(L_n\mathcal B(X))^h\xrightarrow{\sim}R^n\Gamma(X^h)
$$
be its canonical derived comparison. Choose any projective resolution $R_\bullet\to X$, put $J_\bullet=\mathcal B(R_\bullet)$ and $I^\bullet=R_\bullet^h$, and denote the canonical resolution isomorphisms by
$$
A_n:L_n\mathcal B(X)\xrightarrow{\sim}H_n(J_\bullet),\qquad
B_n:R^n\Gamma(X^h)\xrightarrow{\sim}H^n(\Gamma(I^\bullet)).
$$
The complex $I^\bullet$ is the previously verified injective dual resolution. If $\beta$ is a cocycle of $\Gamma(I^\bullet)$ with $[\beta]=B_n\delta_nf$ and $z$ is a cycle of $J_\bullet$, then
$$
\operatorname{ev}_{J_n}\bigl((\eta_{R_\bullet}^{-1}\beta)_n,z\bigr)
=\operatorname{ev}_{L_n\mathcal B(X)}\bigl(f,A_n^{-1}[z]\bigr).
$$
Thus the evaluation of the actual derived comparison is computed on cocycle representatives on every projective resolution.

For the actual adjunction-defined Hermitian comparison, suppose further that $z=k_s\otimes x$ is a compact inducing generator in degree $n$, and that the compact inverse cut indexed by $s$ fixes the conjugate of $\xi=(\eta_{R_\bullet}^{-1}\beta)_n$. Let $\epsilon:\operatorname{Res}\Gamma\to\operatorname{Id}$ be the Zuckerman adjunction counit. Then
$$
\operatorname{ev}_{L_n\mathcal B(X)}\bigl(f,A_n^{-1}[z]\bigr)
=\operatorname{ev}_{R_n}(\epsilon(\beta_n),x).
$$
Here $k_s$ is the compact local-unit generator specified by the chosen finite subcoalgebra set $s$. The inverse-cut condition is the same condition as in the verified degree-zero compact evaluation theorem.

For every $f$ and $\beta$ as above, there exists a finite set $s_0$ such that this last equality holds for every $s\supseteq s_0$ and every cycle representative of the indicated compact generator. Thus fixedness is not a separate assumption in this eventual form of the statement.

**Proof.** Canonical opposite homology and exact-functor comparisons give a commutative square between the dual cycle-class map and restriction to ordinary cycles. To verify the square, use the mapped opposite right homology data: the canonical homology and cycle isomorphisms identify its two sides with the dual of the usual cycle--homology--opcycle identity. Applying the natural evaluation pairing to this square gives the first equality. Composition with the projective-resolution isomorphism gives the analogous evaluation identity for derived Bernstein induction. The definition of $\delta_n$ is the composite of this dual-homology comparison, the cohomology map of $\eta_{R_\bullet}$, and the inverse injective-resolution isomorphism. Naturality of cycle classes therefore gives the displayed evaluation formula for $\delta_n$. The existing degree-zero compact adjunction evaluation theorem applies to $\xi$ and $k_s\otimes x$. Since $\eta\xi=\beta_n$, its adjunction mate evaluates as $\epsilon(\beta_n)$. Finally the existing rational inverse-cut theorem fixes the conjugate of $\xi$ for every sufficiently large finite cut, giving the eventual statement. $\square$

The evaluation identities concern the actual canonical comparisons. Equality with the coefficient Hermitian pairing under the actual Shapiro and top-nilradical multiplicity maps remains to be proved.

**Proposition.** The full-parabolic identity clause of the exact proposition `Theorem23Statement P` holds. Explicitly, for an algebraic Harish--Chandra module $X$ with a prescribed lowest compact type one may choose $Z=X$. Hermiticity is then equivalent, the lowest type is the prescribed type, every compact isotypic subspace is unchanged, and each invariant Hermitian form on $X$ is also the corresponding form on $Z$.

**Proof.** Choose $Z=X$ and choose the same invariant Hermitian form. Every asserted equality is an identity. $\square$

This proves the full-parabolic identity clause as it is defined in the exact target. The proper-parabolic clause, including uniqueness of the selected Levi module and simultaneous signatures with one common nonzero real scale for all shifts, remains unproved.

**Proposition.** Retain the algebraic Bernstein and Zuckerman functors $\mathcal B$ and $\Gamma$, their compatible conjugations, normalized algebraic integrals and the projective and injective resolution isomorphisms $A_n$ and $B_n$ of the preceding proposition. Fix natural isomorphisms
$$
e_n:L_n\mathcal B\xrightarrow{\sim}R^n\Gamma,\qquad
\delta_n:(L_n\mathcal B(-))^h\xrightarrow{\sim}R^n\Gamma((-)^h).
$$
For any morphism $b:X\to X^h$, let
$$
F_b=\delta_{n,X}^{-1}\circ R^n\Gamma(b)\circ e_{n,X}:
L_n\mathcal B(X)\longrightarrow (L_n\mathcal B(X))^h.
$$
This is the existing derived form morphism. For every $x\in L_n\mathcal B(X)$ there exists a cocycle $\beta$ of $\Gamma(I^\bullet)$ such that
$$
[\beta]=B_n\bigl(R^n\Gamma(b)(e_{n,X}x)\bigr).
$$
For every cycle $z\in J_n$,
$$
\operatorname{ev}_{L_n\mathcal B(X)}(F_bx,A_n^{-1}[z])
=\operatorname{ev}_{J_n}((\eta_{R_\bullet}^{-1}\beta)_n,z).
$$
For the actual adjunction-defined comparison $\eta$, the right side is also computed by the Zuckerman counit on every sufficiently large compact generator, as in the preceding proposition. Thus the cocycle class is prescribed by the derived inducing-form morphism; compatibility with an unspecified pairing is not an assumption.

Assume that the differentiated compact Lie algebra is the entire Lie algebra of the ambient compact pair. Let $U,V$ be any modules for this compact pair, and let
$$
f:U\to L_n\mathcal B(X),\qquad g:V\to L_n\mathcal B(X)
$$
be equivariant morphisms. There exist equivariant morphisms
$$
\beta:U\to Z^n(\Gamma(I^\bullet)),\qquad
\zeta:V\to Z_n(J_\bullet)
$$
such that, for all $u\in U$ and $v\in V$,
$$
[\beta(u)]=B_n\bigl(R^n\Gamma(b)(e_{n,X}f(u))\bigr),\qquad
[\zeta(v)]=A_n g(v),
$$
and
$$
\operatorname{ev}_{L_n\mathcal B(X)}(F_bf(u),g(v))
=\operatorname{ev}_{J_n}\bigl((\eta_{R_\bullet}^{-1}\beta(u))_n,\zeta(v)\bigr).
$$
The tested vector $g(v)$ is the first Hermitian argument. No positivity or nondegeneracy of $b$ is assumed.

If $U$ is finite dimensional and $\eta$ is the actual adjunction-defined comparison, the same equivariant $\beta$ admits one finite set $s_0$ such that, for every $s\supseteq s_0$, every $u\in U$, and every cycle $z=k_s\otimes w$ in degree $n$,
$$
\operatorname{ev}_{L_n\mathcal B(X)}(F_bf(u),A_n^{-1}[z])
=\operatorname{ev}_{R_n}(\epsilon(\beta(u)_n),w).
$$
The finite set is uniform over the vectors of this finite-dimensional source.

**Proof.** The homology projection is surjective, so the displayed prescribed class admits a cocycle representative. Composing $F_b$ with $\delta_{n,X}$ cancels the inverse comparison and gives $R^n\Gamma(b)e_{n,X}$. The previously proved derived evaluation formula therefore applies. For whole compact modules, normalized algebraic averaging makes every module projective. Apply projectivity to the two cycle-class projections to obtain $\beta$ and $\zeta$ with the specified classes. The same derived evaluation formula gives the matrix-coefficient identity for every pair of source vectors. Finally, every vector in a rational compact module is fixed by every sufficiently large inverse compact projection. For the conjugate-linear image of a finite-dimensional space, choose thresholds on a finite basis and take their union. Linearity gives fixedness on the entire image. Applied to the inverse termwise image of $\beta$, this gives a single threshold for the degree-zero adjunction evaluation formula on the whole finite-dimensional source. $\square$

These results use the actual derived form morphism and actual canonical comparisons. Identification with the inducing coefficient pairing through the actual Shapiro and top-nilradical multiplicity maps remains to be proved. The uniform finite projection is not a proof of the common real normalization required for all shifted compact types in Theorem 2.3.

**Proposition.** Let $F$ be a functor preserving homology between categories with zero morphisms, and let $S$ be a short complex having homology. Denote the canonical comparisons by
$$
c_Z:Z(FS)\xrightarrow{\sim}F(ZS),\qquad
c_H:H(FS)\xrightarrow{\sim}F(HS),
$$
and the cycle-class projections by $\pi_S$ and $\pi_{FS}$. Then
$$
c_H\pi_{FS}=F(\pi_S)c_Z,\qquad
c_H^{-1}F(\pi_S)=\pi_{FS}c_Z^{-1}.
$$
Consequently the existing comparison of functors on homology is computed on cycle classes by the canonical cycle comparison followed by the given termwise natural isomorphism.

Let $(\mathfrak g,M)$ be an algebraic pair, let $\mathfrak m\subseteq\mathfrak g$ be a compact Lie subalgebra for which the differentiated compact inclusion is surjective, and assume the compatibility, finite-dimensionality and normalized algebraic integral hypotheses of the previously constructed relative standard resolution. For a coefficient module $Y$, any projective resolution $J_\bullet\to Y$ and the relative standard resolution $J^0_\bullet\to Y$, let $\varphi:J_\bullet\to J^0_\bullet$ be the chosen lift of the identity. Write $\mathcal C$ for simultaneous Lie and compact coinvariants and
$$
E:C_\bullet(\mathfrak g,\mathfrak m;Y)\xrightarrow{\sim}\mathcal C(J^0_\bullet)
$$
for the existing relative chain isomorphism. The comparison
$$
A_J=E^{-1}\mathcal C(\varphi)
$$
induces exactly the existing isomorphism from the homology of $\mathcal C(J_\bullet)$ to compact relative Lie algebra homology. In particular, it sends $[z]$ to $[A_Jz]$ for every cycle $z$, without an additional scalar.

Retain the hypotheses and notation of the preceding Bernstein compact multiplicity comparison, with a full compact ambient pair, a finite-dimensional compact module $T$, a coefficient module $X$, and a projective resolution $R_\bullet\to X$. Put $J_\bullet=\mathcal B(R_\bullet)$ and let
$$
a_n:L_n\mathcal B(X)\xrightarrow{\sim}H_n(J_\bullet).
$$
Suppose that $f:T\to L_n\mathcal B(X)$ has an equivariant cycle lift $\zeta:T\to Z_n(J_\bullet)$ satisfying $[\zeta]=a_nf$. The actual compact multiplicity isomorphism is represented by a cycle whose degree-$n$ term is
$$
c_{J_n}^{-1}(\iota_n\zeta).
$$
Here $c_V$ is the existing isomorphism from compact coinvariants of $V\otimes T^\vee$ to $\operatorname{Hom}(T,V)$, and $\iota_n$ is cycle inclusion. Under the actual tensor-coinvariant transfer $\tau$, the representative in the inducing-module coinvariant resolution has term
$$
\tau_{R_n}\bigl(c_{J_n}^{-1}(\iota_n\zeta)\bigr).
$$
Its class is precisely the image of $f$ under the existing derived coinvariant multiplicity isomorphism and its canonical resolution isomorphism. Finally, under the existing compact relative multiplicity isomorphism, the representative has term
$$
(A_{R\otimes T^\vee})_n\,
\tau_{R_n}\bigl(c_{J_n}^{-1}(\iota_n\zeta)\bigr).
$$
The representative's class is the image of $f$ under that actual compact relative multiplicity map.

**Proof.** Map the chosen left homology data of $S$ through $F$. The canonical comparison formulas for its cycle and homology isomorphisms, together with the cycle-class identity for left homology data, give the first square; cancellation of the two isomorphisms gives its inverse form. Composing with the specified resolution and termwise natural isomorphisms gives the general comparison formula on cycles. Naturality of the derived coinvariant resolution isomorphisms applied to the lift of the identity identifies their composite with $H_n(\mathcal C(\varphi))$. Composition with $H_n(E^{-1})$ proves the relative comparison assertion. Apply the general cycle formula to the linear Hom functor and the actual compact tensor--Hom isomorphism. Projectivity of $T$ follows from the existing compact reductivity theorem. The canonical mapped-cycle comparison constructs the first representative and gives its stated term. Apply the cycle maps of $\tau$ and then $A_{R\otimes T^\vee}$. Naturality of cycle classes and cancellation of the derived resolution isomorphisms give the remaining two assertions. $\square$

These are formulas for the actual canonical multiplicity maps. Preservation of the Hermitian pairing through the Shapiro and top-nilradical identifications remains unproved.

**Scope.** These are comparisons for the actual compact bottom-layer coefficient. Its top-degree homology is evaluated and its invariant coefficient is factored with the actual determinant and compact coactions. The rational quotient coaction and the comparison with the prescribed restricted contragredient are verified, and the actual compact multiplicity space is identified with the displayed compact Levi Hom space. Rational determinant cancellation is verified for the actual normalized coefficient. The actual coefficient comparison now preserves compatible invariant Hermitian forms and reflects their positivity. The actual compact relative dual determinant now has a compatible positive normalization, and its contraction on conjugate nilradical chains recovers the full coefficient pairing, including indefinite forms. The actual compact relative duality term is evaluated as determinant contraction after quotient projection and normalized rational averaging. The opposite-first exterior-order sign and the corresponding positive dual-determinant normalization are verified. The actual complementary homology comparison is verified on corresponding cycle classes without an additional scalar. Evaluation of the canonical dual-homology, derived Bernstein and natural derived Hermitian comparisons is verified on cycle and cocycle representatives. On compact generator representatives the value is computed by the Zuckerman counit when the specified inverse cut fixes the conjugate dual vector; the existing rational inverse-cut theorem also gives the formula for every sufficiently large cut without a separate fixedness hypothesis. The full-parabolic identity clause of the exact Theorem23Statement is proved. Cocycle representatives of the actual derived form morphism now have the prescribed derived coefficient-form classes. For full compact pairs these representatives and the ordinary cycle representatives may be chosen equivariantly on entire compact modules; for a finite-dimensional source the compact-generator evaluation has one finite projection threshold valid for all its vectors. The canonical exact-functor and compact multiplicity comparisons are now computed on equivariant cycle lifts. The actual relative homology comparison is induced by the standard comparison of resolutions, and the actual compact relative multiplicity map has the prescribed transferred tensor-Hom cycle representative, without an additional scalar. Identification with the form on actual compact derived homology, lowest-type correspondence, the weight shift, induction in stages, and both signatures in the selected irreducible module remain to be proved.

**Proposition.** Let $(\mathfrak h,H)\subseteq(\mathfrak g,H)$ be compatible algebraic pairs, with finite-dimensional $\mathfrak g$. Assume that the complex points of $H$ separate its coordinate Hopf algebra, that the differentiated inclusion maps onto $\mathfrak h$, and that this Hopf algebra has a normalized left integral. Write $J(X)$ for the standard relative projective resolution of an arbitrary algebraic pair module $X$. For every finite-dimensional pair module $T$, reassociation gives an augmented isomorphism
$$
J(X)\otimes T\longrightarrow J(X\otimes T).
$$
After taking simultaneous Lie algebra and rational compact coinvariants, this isomorphism, followed by the standard relative-chain comparison, induces the existing relative homology isomorphism. No finiteness assumption is imposed on $X$. If $w\in\bigwedge^n\mathfrak g$, $x\in X$, and $t\in T$, this comparison sends the coinvariant class of
$$
(\operatorname{gen}(\overline w)\otimes x)\otimes t
\quad\text{to}\quad [w\otimes(x\otimes t)],
$$
where $\overline w$ is the image in $\bigwedge^n(\mathfrak g/\mathfrak h)$ and $\operatorname{gen}$ denotes the inducing generator $z\mapsto1\otimes z$. More generally, every map from a projective resolution to $J(X)$ that commutes with the augmentations and lifts $1_X$ induces the existing relative homology comparison.

**Proof.** The associativity isomorphism for diagonal algebraic pair actions identifies the complexes. On the augmentation it commutes with scalar multiplication, and hence is augmented. Naturality of the existing projective-resolution identification with the left derived functor of coinvariants shows that every augmented lift of the identity induces that same identification. The standard relative chain isomorphism sends an absolute exterior tensor to the coinvariant class of its inducing generator. Applying its inverse after reassociation gives the displayed formula. $\square$

**Proposition.** Under the same pair hypotheses, let $T$ be finite-dimensional and let $V$ be arbitrary. Let
$$
\kappa:\operatorname{Hom}(J(T),V)\xrightarrow{\sim}
C^\bullet(\mathfrak g,H;V\otimes T^\vee)
$$
be the existing relative tensor--Hom comparison. For every $n\geq0$, every $f:J(T)_n\to V$, every $v_1,\ldots,v_n\in\mathfrak g$, and every $t\in T$,
$$
\operatorname{ev}_t\bigl((\kappa_nf)(v_1,\ldots,v_n)\bigr)
=f\bigl(\operatorname{gen}(\overline v_1\wedge\cdots\wedge\overline v_n)\otimes t\bigr).
$$
Here $\operatorname{ev}_t:V\otimes T^\vee\to V$ is tensor evaluation. The inverse comparison satisfies the inverse of this identity. If $m=\dim(\mathfrak g/\mathfrak h)$, $j+k=m$, and $z$ is an absolute $j$-chain with coefficient $\det(\mathfrak g/\mathfrak h)^\vee\otimes V\otimes T^\vee$, the inverse comparison applied to its actual complementary duality cochain evaluates on a standard degree-$k$ generator as
$$
\operatorname{ev}_t\!\left(
\operatorname{contr}\bigl(\operatorname{Av}(\overline z),
\overline v_1\wedge\cdots\wedge\overline v_k\bigr)\right).
$$
The determinant coefficient is assumed to define the relative dual determinant pair module, as ensured by the trace-zero hypothesis for the relative adjoint action. In this formula, $\overline z$ is quotient projection, $\operatorname{Av}$ is normalized rational averaging, and $\operatorname{contr}$ is the existing complementary determinant contraction.

**Proof.** In each degree, $\kappa$ is the existing tensor--Hom adjunction followed by evaluation on relative inducing generators. The tensor--Hom evaluation identity proves the first formula. The inverse identity follows by cancelling $\kappa$. The existing evaluation of the actual complementary duality term as contraction after quotient projection and normalized averaging then gives the last formula. $\square$

**Proposition.** Assume also that $(\mathfrak g,H)\to(\mathfrak g,K)$ is a compact restriction of algebraic pairs, that $K$ is linearly reductive, and that its differentiated inclusion maps onto $\mathfrak g$. Let $T$ be a finite-dimensional $(\mathfrak g,K)$-module, let $V\to I^\bullet$ be an injective resolution, and let $f:T\to R^n\Gamma V$. Fix an equivariant cocycle lift of the actual injective-resolution image of $f$. There exist a counit cocycle $\alpha$, a projective cocycle $\theta$ for $J(\operatorname{Res}T)$, and a relative cocycle $\gamma$ such that: $[\gamma]$ is the image of $f$ under the existing relative multiplicity isomorphism; $\alpha$ is restriction of the prescribed lift followed by the actual adjunction counit; $[\alpha]$ and $[\theta]$ have equal images under the existing Hom--Ext comparisons; and $\gamma=\kappa\theta$ on cocycle terms. The displayed generator evaluation therefore holds for these actual representatives in every degree, including degree zero.

**Proof.** Choose the compatible counit and projective representatives from the proved Hom--Ext comparison. Apply the cycle map of $\kappa$ to the projective representative. Naturality of the cycle-class projection identifies its class with the actual relative multiplicity image, and naturality of cycle inclusion identifies its term with $\kappa\theta$. The preceding proposition computes its evaluation. $\square$

These results identify the actual relative tensor--Hom evaluations and standard comparisons. Equality of the induced Hermitian form with the normalized determinant coefficient form remains unproved. They do not establish the proper-parabolic clause of External Theorem 2.3.

**Proposition.** Let $K_\bullet$ be a chain complex and $L^\bullet$ a cochain complex of complex vector spaces. Suppose that both vanish above degree $m$ and that isomorphisms $e_{j,k}:K_j\to L^k$, for $j+k=m$, satisfy
$$
e_{j,k+1}d_K=(-1)^{j+1}d_Le_{j+1,k}.
$$
Each $e_{j,k}$ restricts to a map $Z_j(K)\to Z^k(L)$. This map induces the existing complementary homology isomorphism, including $j=0$ and $k=0$. Consequently the actual compact relative determinant contraction has a specified map on cycles. The actual untwisted compact Levi comparison in the induction degree $s$ also has such a map. Denote it by $d_\varepsilon$. Its term is complementary contraction after inverse determinant untwisting, using the fixed determinant coordinate $\varepsilon$; its map on classes is precisely the existing untwisted relative homology--cohomology comparison.

**Proof.** For $j>0$, the displayed differential identity sends a chain cycle to a cochain cycle because $(-1)^j\ne0$. For $j=0$, the target outgoing differential is zero by the degree bound. The universal property of cycles therefore defines the map, and the proved evaluation of the existing complementary homology isomorphism identifies its action on classes. Apply this construction to the actual compact relative term isomorphisms. For the untwisted comparison, first apply the cycle map of inverse determinant untwisting. Naturality of cycle inclusion and of the cycle-class projection gives both asserted identities. $\square$

**Proposition.** Fix the algebraic Cartan and parabolic data of the existing middle-degree Bernstein--Zuckerman comparison. Let $s$ be the induction degree, let $T$ be a finite-dimensional compact module, let $V$ be any compact Levi coefficient module, and fix one scalar coordinate $\varepsilon$ of the dual relative determinant line. Write
$$
E_T:\operatorname{Hom}(T,L_s\Pi V)\xrightarrow{\sim}
\operatorname{Hom}(T,R^s\Gamma V)
$$
for the existing middle comparison. Let $B_T$ be the existing identification of the left multiplicity space with relative homology with coefficient $V\otimes(\operatorname{Res}T)^\vee$, let $P_T$ be the existing projective-resolution identification of the right multiplicity space, and let $\kappa$ be the standard relative tensor--Hom isomorphism. For every $f:T\to L_s\Pi V$ and every relative cycle $\xi$ representing $B_T(f)$, there exists a standard projective cocycle $\theta$ such that
$$
[\theta]=P_T(E_T(f)),\qquad
\theta=\kappa^{-1}\bigl(d_\varepsilon\xi\bigr)
$$
on cocycle terms.

Let $V\to I^\bullet$ be any injective resolution. For every prescribed equivariant cocycle lift $\beta$ of $E_T(f)$ in $\Gamma(I^\bullet)$, there exist $\xi,\theta$ as above and a cocycle $\alpha$ satisfying
$$
\alpha_s=\epsilon_{I^s}\circ\operatorname{Res}(\iota_s\beta),\qquad
\operatorname{Ext}_P([\theta])=\operatorname{Ext}_I([\alpha]).
$$
Here $\epsilon$ is the actual adjunction counit, $\iota_s$ is cycle inclusion, and $\operatorname{Ext}_P,\operatorname{Ext}_I$ are the existing projective and injective Hom--Ext identifications. These assertions include $s=0$ and impose no finite-dimensional assumption on $V$.

**Proof.** Let $D_\varepsilon$ denote the map on classes induced by $d_\varepsilon$. By definition,
$$
E_T=C_T^{-1}\circ D_\varepsilon\circ B_T,
\qquad C_T=H^s(\kappa)\circ P_T.
$$
The preceding proposition constructs the cocycle $d_\varepsilon\xi$ representing the required relative cohomology class. Apply the inverse cycle map of $\kappa$. Naturality of the cycle-class projection and cancellation of $H^s(\kappa)$ prove the first assertion. Every left multiplicity class has a relative cycle representative because the cycle-class projection is surjective. The existing adjunction-counit cocycle theorem supplies $\alpha$. The definition of $P_T$ as the derived Hom map followed by the injective Hom--Ext identification and the inverse projective Hom--Ext identification then gives the equality of Ext classes. $\square$

Thus the determinant-contraction cocycle, rather than merely an unspecified representative of the same multiplicity space, represents the actual middle-comparison class and agrees with the prescribed counit cocycle in ordinary Ext. Equality of the actual Hermitian evaluation with the resulting relative pairing remains unproved, as do passage of both signatures to the selected irreducible constituent and the full proper-parabolic Theorem 2.3.

**Proposition.** Let $(\mathfrak g,H)$ be an algebraic pair with conjugation $\gamma$, and let $D$ denote its rational Hermitian dual. Write $\operatorname{ev}_X(\lambda)(x)=\lambda(x)$ for its canonical evaluation. Assume that complex points separate the coordinate Hopf algebra. For all pair modules $X,Y$, Hermitian transposition is an additive equivalence
$$
\operatorname{Hom}(X,DY)\longrightarrow\operatorname{Hom}(Y,DX),\qquad f\longmapsto f^\dagger,
$$
with $(cf)^\dagger=\overline c f^\dagger$ for every $c\in\mathbb C$. For every $x\in X$ and $y\in Y$,
$$
\operatorname{ev}_X(f^\dagger(y))(x)
=\overline{\operatorname{ev}_Y(f(x))(y)}.
$$
For every pair module $Y'$ and every morphism $a:Y'\to Y$,
$$
(D(a)\circ f)^\dagger=f^\dagger\circ a.
$$
Consequently, for every chain complex $K_\bullet$ and every pair module $T$, termwise transposition gives an isomorphism of cochain complexes of abelian groups
$$
\operatorname{Hom}(T,DK_\bullet)\xrightarrow{\sim}
\operatorname{Hom}(K_\bullet,DT).
$$
This isomorphism uses the actual dual differential, has the displayed evaluation on every pair of vectors, and commutes with every chain map in $K_\bullet$.

**Proof.** The existing rational Hermitian transpose is involutive and has the displayed evaluation. Applying that evaluation proves additivity, conjugation of scalars, and the postcomposition identity. The latter identity identifies the differentials in the two Hom complexes and proves naturality. $\square$

**Proposition.** Suppose in addition that the coordinate Hopf algebra has a normalized left integral and that the indicated Ext groups exist. For every $n\geq0$ and all algebraic pair modules $X,T$, there is an additive isomorphism
$$
\mathcal T^n_{X,T}:\operatorname{Ext}^n(T,DX)\xrightarrow{\sim}
\operatorname{Ext}^n(X,DT).
$$
Let $R_\bullet\to X$ be a projective resolution and let $DX\to D(R_\bullet)$ be its actual dual injective resolution. The isomorphism is computed by the existing injective Hom--Ext identification, the preceding cochain transpose, and the existing projective Hom--Ext identification. For every $n\geq0$, $\mathcal T^{n+1}_{X,T}$ sends the native injective Ext class of a closed morphism $f:T\to D(R_{n+1})$ to the native projective Ext class of $f^\dagger:R_{n+1}\to DT$. In degree zero it sends $[f]$ to $[f^\dagger]$ for every $f:T\to DX$.

For every morphism $a:X\to Y$ and every $\xi\in\operatorname{Ext}^n(T,DY)$,
$$
\mathcal T^n_{X,T}\bigl(D(a)_*\xi\bigr)
=a^*\mathcal T^n_{Y,T}(\xi).
$$
In particular, the isomorphism is independent of the chosen projective resolution.

**Proof.** Rational Hermitian duality takes the supplied projective resolution to an injective resolution. The preceding cochain isomorphism therefore gives the additive Ext isomorphism. Its action on native positive-degree classes follows from the existing formulas for the ordinary Hom--Ext identifications on cycles. In degree zero the dual coaugmentation is $D(\pi_0)$, so transposition carries $f$ followed by this coaugmentation to $\pi_0$ followed by $f^\dagger$. The existing degree-zero formulas give the assertion. A map between projective resolutions dualizes to an augmented map between the actual injective resolutions. Naturality of both Hom--Ext identifications and of cochain transposition proves the displayed equality. Apply this equality to an augmented lift of $1_X$ between any two projective resolutions to obtain resolution independence. $\square$

**Proposition.** Retain these assumptions and fix $R_\bullet\to X$. Let $\alpha$ be any degree-$n$ cocycle in the actual complex-valued cochain complex $\operatorname{Hom}_{\mathbb C}(T,D(R_\bullet))$. There exists a cocycle $\theta$ in $\operatorname{Hom}_{\mathbb C}(R_\bullet,DT)$ whose term is $\alpha_n^\dagger$ and whose class under the existing complex projective Hom--Ext identification is
$$
\mathcal T^n_{X,T}\!\left(\operatorname{Ext}_I([\alpha])\right).
$$
For every $x\in R_n$ and $t\in T$,
$$
\operatorname{ev}_T(\theta_n(x))(t)
=\overline{\operatorname{ev}_{R_n}(\alpha_n(t))(x)}.
$$
Here $\operatorname{Ext}_I$ is the existing complex injective Hom--Ext identification. This assertion includes degree zero and requires no finite-dimensional assumption on $X$ or $T$.

**Proof.** The dual differential and the postcomposition identity show that $\alpha_n^\dagger$ is closed. The existing construction of a cycle from a closed element supplies $\theta$. In positive degree, both complex Hom--Ext identifications give the same native Ext constructors as in the preceding proposition, so its native formula proves equality of classes. In degree zero, the kernel property of the coaugmentation factors $\alpha_0$ through one morphism $T\to DX$. Transposition and the dual augmentation identity give the corresponding projective factorization. The degree-zero formula then proves equality. The vector evaluation is ordinary Hermitian transposition. $\square$

These results compare the actual complex Hom--Ext representatives by Hermitian transposition. The complete identification of the induced Hermitian evaluation with relative determinant contraction, and passage of both signatures to the selected irreducible constituent with one common nonzero real normalization, remain unproved. External Theorem 2.3 remains unproved.

**Proposition.** Retain the algebraic data of the middle-degree comparison and its fixed determinant coordinate $\varepsilon$. The three preceding determinant-cocycle assertions hold for every injective resolution $V\to I^\bullet$, with the prescribed lift $\beta$ taken in $\Gamma(I^\bullet)$. In particular, fix a rational conjugation $\gamma$ of the compact Levi pair, let $D_\gamma$ denote its rational Hermitian dual, and let $R_\bullet\to X$ be any projective resolution. Take $V=D_\gamma X$ and $I^\bullet=D_\gamma(R_\bullet)$. For every $f:T\to L_s\Pi(D_\gamma X)$ and every prescribed lift $\beta$ of its actual middle-comparison image, there are determinant and counit cocycles $\theta,\alpha$ as above and a projective cocycle $\psi:R_\bullet\to D_\gamma(\operatorname{Res}T)$ satisfying
$$
\mathcal T^s_{X,\operatorname{Res}T}\bigl(\operatorname{Ext}_P[\theta]\bigr)
=\operatorname{Ext}_R[\psi],\qquad
\psi_s=\alpha_s^\dagger.
$$
For all $x\in R_s$ and $t\in\operatorname{Res}T$,
$$
\operatorname{ev}_{\operatorname{Res}T}(\psi_s(x))(t)
=\overline{\operatorname{ev}_{R_s}(\alpha_s(t))(x)}.
$$
The cocycle $\theta$ retains its specified determinant-contraction term. These assertions include $s=0$.

**Proof.** The existing relative Zuckerman comparison is independent of the injective resolution. Replacing its chosen resolution by $I^\bullet$ therefore leaves the middle-degree determinant class unchanged. The existing counit-cocycle assertion applies to the prescribed $\beta$ and gives $\operatorname{Ext}_P[\theta]=\operatorname{Ext}_I[\alpha]$. Apply the proved Hermitian Ext transpose and its complex-cocycle evaluation to $\alpha$. $\square$

**Proposition.** Let $\operatorname{Res}$ be a compact restriction of algebraic pairs, compatible with rational conjugations. Assume the normalized integrals and projective resolutions required by the existing algebraic derived Hermitian comparison. Write $D$ and $D'$ for Hermitian duality on the source and target pairs, respectively. Let $R_\bullet\to X$ be a projective resolution, let $U$ be a finite-dimensional module for the target compact pair, and assume that its Lie inclusion is surjective. Fix a degree $n\geq0$, a natural comparison $e:L_n\Pi\xrightarrow{\sim}R^n\Gamma$, a morphism $b:X\to DX$, and $f:U\to L_n\Pi X$. Let $\delta:D'L_n\Pi\xrightarrow{\sim}R^n\Gamma D$ be the canonical derived Hermitian comparison, and put
$$
F=\delta_X^{-1}\circ R^n\Gamma(b)\circ e_X,\qquad
w=R^n\Gamma(b)\circ e_X\circ f.
$$
There exist a prescribed equivariant lift $\beta$ of $w$ in $\Gamma(DR_\bullet)$ and a cocycle $\psi:R_\bullet\to D(\operatorname{Res}U)$ such that $\psi_n$ is the Hermitian transpose of the actual counit applied to $\beta_n$. Its projective Ext class is the Hermitian transpose of the injective Ext class of the actual derived multiplicity image of $w$.

Moreover, one finite compact projection threshold suffices for every vector of $U$: whenever $s$ contains that threshold and a cycle $z\in Z_n(\Pi R_\bullet)$ has term $\pi_s(x)$, with $x\in R_n$, one has
$$
\operatorname{ev}_{L_n\Pi X}\bigl(F(f(u))\bigr)
 \bigl(a^{-1}[z]\bigr)
=\overline{\operatorname{ev}_{\operatorname{Res}U}(\psi_n(x))(u)}
\quad(u\in U).
$$
Here $a:L_n\Pi X\to H_n(\Pi R_\bullet)$ is the existing resolution comparison, and $\pi_s(x)$ is the Bernstein generator formed from $x$ and the finite compact local unit indexed by $s$. No positivity hypothesis on $b$ or on $U$ is imposed.

**Proof.** Choose $\beta$ and the common finite threshold by the proved compact-type evaluation of the actual derived form. The actual adjunction-counit cocycle $\alpha$ represents the derived multiplicity image of $w$. Hermitian transposition gives $\psi$ with the stated Ext class and term. The existing induced-form evaluation is $\operatorname{ev}_{R_n}(\alpha_n(u))(x)$. Taking the complex conjugate of the proved transpose evaluation gives precisely the displayed equality. $\square$

The induced pairing and the determinant representative now both have the specified Hermitian-transposed Ext description. The equality with the full relative tensor-coinvariant scalar pairing is still required. The proper-parabolic Theorem 2.3, the selected-constituent signature comparison with one common nonzero real scalar, weakly-good unitarity preservation, and good-range nonunitarity reflection remain unproved.

**Definition and Proposition.** Let $r$ be a compact restriction of algebraic pairs, with rational Hermitian duals $D_P,D_Q$, the normalized integrals used above, and the existing ordinary Hermitian induction comparison. Let $X$ be a source pair module, let $R_\bullet\to X$ be a projective resolution, and let $U$ be a projective target pair module. Fix $n\geq0$. Write $\delta:D_PL_n\Pi\xrightarrow{\sim}R^n\Gamma D_Q$ for the resulting derived Hermitian comparison and put $I^\bullet=D_Q(R_\bullet)$. The existing derived multiplicity map $q_I$, the injective Hom--Ext identification $i_I$, and Hermitian Ext transposition give an additive equivalence
$$
\mathscr R_{U,X}:\operatorname{Hom}_P(U,D_PL_n\Pi X)
 \xrightarrow{\sim}\operatorname{Ext}^n_Q(X,D_Q\operatorname{Res}U),
\qquad
\mathscr R_{U,X}(a)=\mathcal T^n_{X,\operatorname{Res}U}
 \bigl(i_I(q_I(\delta_X\circ a))\bigr).
$$
For $\xi$ in this Ext group, define
$$
\mathscr B_\xi(u,y)
=\operatorname{ev}_{L_n\Pi X}\bigl(\mathscr R_{U,X}^{-1}(\xi)(u)\bigr)(y)
\quad(u\in U,\ y\in L_n\Pi X).
$$
For every derived comparison $e:L_n\Pi\xrightarrow{\sim}R^n\Gamma$, every $b:X\to D_QX$, and every $f:U\to L_n\Pi X$, put $F=\delta_X^{-1}R^n\Gamma(b)e_X$. Then
$$
\mathscr R_{U,X}(F\circ f)
=\mathcal T^n_{X,\operatorname{Res}U}
 \bigl(i_I(q_I(R^n\Gamma(b)\circ e_X\circ f))\bigr).
$$
Consequently $\mathscr B$ evaluated at this precise class equals
$\operatorname{ev}_{L_n\Pi X}(F(f(u)))(y)$ for every $u,y$. This assertion includes $n=0$ and requires neither finite dimension of $X$ nor positivity of any form.

**Proof.** Compose the Hom isomorphism induced by $\delta_X$, the existing derived multiplicity isomorphism, the actual injective Hom--Ext isomorphism, and the proved additive Hermitian Ext equivalence. This gives $\mathscr R_{U,X}$ with the displayed formula. The identity $\delta_XF=R^n\Gamma(b)e_X$ computes the reciprocal class of $Ff$. Applying $\mathscr R_{U,X}^{-1}$ proves the assertion about all evaluations. $\square$

**Proposition.** Retain the actual compact middle-degree Bernstein--Zuckerman comparison in induction degree $s$ and fix its determinant coordinate $\varepsilon$ before choosing the compact type. For every algebraic compact Levi coefficient $X$, every coefficient-form morphism $b:X\to D_QX$, every finite-dimensional compact module $T$, and every $f:T\to L_s\Pi X$, the actual comparison admits a determinant cycle $\xi$ and a standard projective cocycle
$$
\theta=\kappa^{-1}(d_\varepsilon\xi)
$$
with their previously prescribed actual multiplicity classes. The reciprocal Ext class of the induced form is exactly
$$
\mathscr R_{T,X}(F\circ f)
=\mathcal T^s_{X,\operatorname{Res}T}\bigl(\operatorname{Ext}_P[\theta]\bigr).
$$
Thus, for every $t\in T$ and $y\in L_s\Pi X$,
$$
\operatorname{ev}_{L_s\Pi X}(F(f(t)))(y)
=\mathscr B_{\mathcal T^s_{X,\operatorname{Res}T}(\operatorname{Ext}_P[\theta])}(t,y).
$$
The displayed identity for all $t,y$ involves no projection threshold. These assertions include $s=0$ and impose no positivity assumption on $T$ or on $b$.

**Proof.** Choose the already proved actual middle comparison with its finite-dimensional Hom characterization. Naturality in $b$ identifies the middle image of $L_s\Pi(b)f$ with $R^s\Gamma(b)e_Xf$. The determinant-cocycle theorem supplies $\xi,\theta$ with their exact actual multiplicity classes. By definition the projective multiplicity map is $\operatorname{Ext}_P^{-1}i_Iq_I$. Cancelling $\operatorname{Ext}_P$ therefore identifies $\operatorname{Ext}_P[\theta]$ with the actual injective Ext class of $R^s\Gamma(b)e_Xf$. The preceding proposition gives the reciprocal-class identity. Apply inverse reciprocity to obtain equality on all vectors. $\square$

**Proposition.** For every $n\geq0$, every $c\in\mathbb C$, and every $\zeta\in\operatorname{Ext}^n(T,DX)$, Hermitian Ext transposition satisfies
$$
\mathcal T^n_{X,T}(c\zeta)=\overline c\,\mathcal T^n_{X,T}(\zeta).
$$
In particular, real scalar multiplication is preserved.

**Proof.** Represent $\zeta$ by a complex injective cocycle $\alpha$ on the actual dual resolution. Its scalar multiple $c\alpha$ represents $c\zeta$. The proved complex cocycle formula for Hermitian Ext transposition identifies the two projective representatives with the termwise Hermitian transposes of $\alpha$ and $c\alpha$. Ordinary Hermitian transposition sends $c\alpha$ to $\overline c$ times the transpose of $\alpha$. Injectivity of cycle inclusion identifies these projective cocycles. Linearity of the complex projective Hom--Ext identification gives the formula, including degree zero. $\square$

Here $\mathscr B$ is defined through the actual derived Hermitian comparison. These results justify the passage from the determinant Ext class to the actual induced evaluation; they do not yet compute $\mathscr B$ as the explicit relative tensor-coinvariant determinant contraction or as the inducing coefficient form. That calculation, and passage of both signatures to the selected irreducible constituent with one common nonzero real scalar across all shifts, remain unproved. External Theorem 2.3, weakly-good unitarity preservation, and good-range nonunitarity reflection remain unproved.

**Definition and Proposition.** Fix an algebraic pair $P$, an involutive conjugation $\gamma$ of $P$, separation by algebraic points for its coordinate algebra, and the bracket-preservation hypothesis used to define the rational Hermitian dual $D$. For an algebraic pair module $K$, let $\overline K$ denote the conjugate pair module defined by $\gamma$. For arbitrary algebraic pair modules $K,T,X$, there is a conjugate-linear additive bijection
$$
\tau_{K,T,X}:\operatorname{Hom}_P(K\otimes T,DX)
 \longrightarrow\operatorname{Hom}_P(\overline K\otimes X,DT)
$$
characterized, for every $k\in K$, $t\in T$ and $x\in X$, by
$$
\operatorname{ev}_T\bigl(\tau_{K,T,X}(f)(\overline k\otimes x)\bigr)(t)
 =\overline{\operatorname{ev}_X\bigl(f(k\otimes t)\bigr)(x)}.
$$
Here $\operatorname{ev}$ denotes the evaluation of the rational Hermitian dual. No finite-dimensional hypothesis is imposed. For every pair morphism $a:K'\to K$, one has
$$
\tau_{K',T,X}\bigl(f\circ(a\otimes1_T)\bigr)
 =\tau_{K,T,X}(f)\circ(\overline a\otimes1_X).
$$

**Proof.** The displayed evaluation formula defines the full Hermitian transpose. Compatibility with algebraic points places its values in the rational Hermitian dual. The equivariance of $f$ under algebraic points and the Lie algebra proves that the transpose is a pair morphism. Evaluation on pure tensors proves additivity, conjugation of scalar multiplication and the asserted naturality. Applying the transpose twice, and precomposing by the canonical isomorphism $K\to\overline{\overline K}$, gives the inverse, since complex conjugation is involutive. $\square$

**Proposition.** Let $K_\bullet$ be any chain complex of algebraic pair modules. Give the Hom cochain complexes below the differentials obtained by precomposition with the corresponding chain differentials. Then the maps $\tau_{K_n,T,X}$ define an isomorphism of additive cochain complexes
$$
\operatorname{Hom}_P(K_\bullet\otimes T,DX)
 \xrightarrow{\sim}
\operatorname{Hom}_P(\overline{K_\bullet}\otimes X,DT),
$$
with the displayed evaluation formula in every degree, including degree zero.

**Proof.** The preceding naturality identity applied to each differential of $K_\bullet$ proves compatibility with the cochain differentials. The preceding additive bijection in each degree therefore gives the required isomorphism. Its evaluation formula is the preceding formula in that degree. $\square$

These propositions do not yet identify the resulting cohomology comparison with the ordinary Hermitian Ext transpose on the standard relative resolution. The degree normalization, including any sign, must be established in that comparison. The explicit inducing-form comparison, both signatures in the selected irreducible constituent with one common nonzero real scalar for all shifts, and the full proper-parabolic External Theorem 2.3 remain unproved.

**Definition and Proposition.** Retain the algebraic pair $P$, its involutive real conjugation $\gamma$, and a full compact subpair with Lie algebra $\mathfrak h\subseteq\mathfrak g$. Thus the smaller pair inclusion is surjective and its composite with $\mathfrak h\hookrightarrow\mathfrak g$ is the ambient pair inclusion. Then $\gamma(\mathfrak h)=\mathfrak h$. The quotient conjugation and its exterior powers are
$$
c(\overline x)=\overline{\gamma(x)},\qquad
c_n(\overline{x_1}\wedge\cdots\wedge\overline{x_n})
 =\overline{\gamma(x_1)}\wedge\cdots\wedge\overline{\gamma(x_n)}.
$$
Here the bars in these two formulas denote classes modulo $\mathfrak h$. Both conjugations are conjugate-linear and involutive, and they intertwine each algebraic compact point with its conjugate point.

**Proof.** Every $x\in\mathfrak h$ is the smaller pair inclusion of a tangent vector. Compatibility of the pair inclusions and the defining tangent identity for $\gamma$ imply $\gamma(x)\in\mathfrak h$. Involutivity gives equality of the subalgebras and descends to the quotient. The existing exterior-power construction gives $c_n$ and its value on decomposable elements. The point identity descends from the adjoint point identity and passes to exterior powers by naturality. $\square$

**Proposition.** Let $K_\bullet$ be the actual standard relative complex, and let $j_n:\bigwedge^n(\mathfrak g/\mathfrak h)\to K_n$ be its inducing map. Suppose the existing finite-dimensionality and algebraic covariance hypotheses defining this complex hold. Write $\overline{K_n}$ for the conjugate pair module. There are pair-module isomorphisms $J_n:K_n\to\overline{K_n}$ satisfying
$$
J_nj_n(w)=\overline{j_n(c_nw)},\qquad
\overline{J_n}J_n=\operatorname{can}_{K_n},
$$
where $\operatorname{can}_{K_n}:K_n\to\overline{\overline{K_n}}$ is canonical double conjugation. Moreover
$$
\overline{d_n}J_{n+1}=J_nd_n.
$$
Consequently the $J_n$ give an isomorphism from $K_\bullet$ to its conjugate complex.

**Proof.** The displayed formula on inducing vectors defines a rational compact intertwiner by the preceding point identity. The existing algebraic Frobenius reciprocity theorem extends this intertwiner uniquely to $J_n$. Its square is canonical double conjugation on the inducing vectors, hence on the induced module. This also proves that $J_n$ is an isomorphism. For the differential identity, evaluate both morphisms as relative cochains. The Chevalley--Eilenberg differential commutes with simultaneous conjugate-linear changes of the Lie algebra arguments and coefficients: the action terms follow from the coefficient identity and the bracket terms from the bracket identity for $\gamma$. All signs in these sums are integral. This proves the identity in every degree, including zero, on all inducing vectors. Frobenius reciprocity proves equality of the morphisms. $\square$

**Proposition.** Let $T,X$ be arbitrary algebraic pair modules, and let $D$ be the rational Hermitian dual. The preceding $J_n$ and tensor Hermitian transposition give an isomorphism of additive cochain complexes
$$
\operatorname{Hom}_P(K_\bullet\otimes T,DX)
 \xrightarrow{\ \tau^{\mathrm{rel}}\ }
\operatorname{Hom}_P(K_\bullet\otimes X,DT).
$$
For every $n\geq0$, pair morphism $f:K_n\otimes T\to DX$, tuple $v=(v_1,\ldots,v_n)$ in $\mathfrak g$, $x\in X$ and $t\in T$, one has
$$
\operatorname{ev}_T\!\left(
 \tau^{\mathrm{rel}}(f)\bigl(j_n(\overline v_1\wedge\cdots\wedge\overline v_n)\otimes x\bigr)
\right)(t)
=
\overline{\operatorname{ev}_X\!\left(
 f\bigl(j_n(\overline{\gamma(v_1)}\wedge\cdots\wedge\overline{\gamma(v_n)})\otimes t\bigr)
\right)(x)}.
$$
The bars on Lie algebra arguments denote quotient classes. No finite-dimensionality or positivity hypothesis is imposed on $T$ or $X$.

**Proof.** In each degree, apply the previously proved tensor Hermitian transpose and precompose by $J_n\otimes1_X$. This is an additive bijection. Tensor naturality and the preceding differential identity prove compatibility with the Hom cochain differentials. The formula on inducing vectors follows from the formula for $J_n$ and the full tensor Hermitian evaluation. $\square$

Identification of this cohomology comparison with ordinary Hermitian Ext transposition, including the degree normalization, remains unproved. These results do not yet identify the actual induced Hermitian form with the inducing coefficient form. The selected-constituent signature comparison with one common nonzero real scalar, External Theorem 2.3, weakly-good unitarity preservation, and good-range nonunitarity reflection remain unproved.

**Proposition.** Retain the actual standard relative complex $K_\bullet$ of the full compact subpair and its inducing maps $j_n$. For arbitrary algebraic pair modules $X,Y$, two pair morphisms $K_n\otimes X\to Y$ coincide if their values coincide on every vector
$
j_n(\overline v_1\wedge\cdots\wedge\overline v_n)\otimes x
\qquad(v_i\in\mathfrak g,\ x\in X).
$
Here $\overline v_i$ denotes the class modulo the compact Lie subalgebra. If $\varepsilon:K_0\to\mathbf1$ is the actual augmentation, then $\varepsilon j_0(1)=1$. For the actual arbitrary-coefficient projective resolution $R_X=K_\bullet\otimes X$ constructed using the fixed normalized integral,
$
\pi_X(k\otimes x)=\varepsilon(k)x,\qquad \pi_X(j_0(1)\otimes x)=x.
$
The first equality uses the standard identification of the underlying trivial module with the scalars.

**Proof.** Algebraic induction commutes with tensoring by the arbitrary ambient coefficient. Precompose the two morphisms with this existing isomorphism. Frobenius reciprocity reduces equality to the inducing tensor coefficient. Exterior decomposable vectors span the exterior power, and quotient vectors lift to Lie algebra vectors, proving the asserted determination. The augmentation formula on $j_0(1)$ follows from the actual relative enveloping augmentation and the augmentation of the enveloping unit. The formula for $\pi_X$ is the definition of the actual tensor resolution augmentation. $\square$

**Proposition.** Let $\tau^{\mathrm{rel}}$ be the previously proved relative Hermitian cochain comparison. Let $D$ be the rational Hermitian dual. For every pair morphism $f:T\to DX$ between arbitrary algebraic pair modules, one has
$
\tau^{\mathrm{rel}}_0(f\circ\pi_T)=f^\dagger\circ\pi_X,
$
where $f^\dagger:X\to DT$ is ordinary Hermitian transposition.

Consequently let $p_T^0,p_X^0$ denote the actual projective Hom--Ext identifications for $R_T,R_X$, and let $\mathcal T^0_{X,T}$ be the existing ordinary Hermitian Ext transpose computed with $R_X$. For every degree-zero cohomology class $\eta$,
$
\mathcal T^0_{X,T}\bigl(p_T^0(\eta)\bigr)
 =p_X^0\bigl(H^0(\tau^{\mathrm{rel}})(\eta)\bigr).
$
Thus the ordinary Ext comparison has normalization $1$ in degree zero. No finite-dimensionality or positivity is imposed on $X$ or $T$.

**Proof.** Apply the preceding determination of morphisms to the two augmented maps. Evaluate their values on every empty exterior generator against every $t\in T$. The actual relative Hermitian evaluation formula, the preceding augmentation identities, and ordinary Hermitian transposition give equality. Every closed degree-zero cochain factors through the actual augmentation, since the augmentation is the cokernel of the first differential. The projective Hom--Ext identification sends this factored cochain to $\operatorname{Ext}^0[f]$. The established ordinary Ext transpose sends this class to $\operatorname{Ext}^0[f^\dagger]$. The augmented cochain identity and naturality of the homology projection prove the displayed equality for every class. $\square$

**Proposition.** For arbitrary algebraic pair modules $K,T,X$, tensor Hermitian transposition is natural in both coefficient modules. More precisely, if $a:X'\to X$, $b:T'\to T$ and $f:K\otimes T\to DX$ are pair morphisms, then
$
\tau_{K,T,X'}(D(a)f)=\tau_{K,T,X}(f)(1_{\overline K}\otimes a),\qquad
\tau_{K,T',X}(f(1_K\otimes b))=D(b)\tau_{K,T,X}(f).
$
Composition is written in the usual right-to-left order. These identities induce naturality of the actual standard relative Hermitian cochain comparison in both arbitrary coefficients. The maps on the standard resolutions are the already constructed lifts of the coefficient morphisms.

**Proof.** Evaluate the two identities on pure tensors and against all coefficient vectors. The full tensor Hermitian evaluation and naturality of rational Hermitian dual evaluation prove both formulas. The degree map of the relative comparison is the tensor transpose precomposed with $J_n\otimes1$. Naturality of the tensor-factor transformation commutes the coefficient map past $J_n\otimes1$. This proves the first cochain naturality identity. The second follows from the second displayed tensor identity and associativity of composition. These are identities of the actual cochain maps, in every degree. $\square$

The identification with ordinary Hermitian Ext transposition is now proved in degree zero only. The positive-degree identification, its real degree normalization and the relevant connecting comparisons are proved below. The explicit inducing-form comparison and selected-constituent signature theorem remain unproved. External Theorem 2.3, weakly-good unitarity preservation, and good-range nonunitarity reflection remain unproved.

**Proposition.** Let $\mathcal A$ be an abelian category linear over a ring $R$, and let $K_\bullet$ be a chain complex of projective objects. The assignment
$$
Y\longmapsto \operatorname{Hom}_{\mathcal A}(K_\bullet,Y)
$$
with the cochain differential given by precomposition is an additive functor to cochain complexes of $R$-modules. It sends every short exact sequence of coefficients to a short exact sequence of cochain complexes.

**Proof.** Postcomposition defines the functor and respects addition. The projectivity of each $K_n$ implies that $\operatorname{Hom}_{\mathcal A}(K_n,-)$ preserves epimorphisms. This functor preserves kernels, as follows by applying the forgetful functor to modules and the representable-functor limit theorem. Hence each degree is exact. Degreewise short exactness gives short exactness of the cochain sequence. $\square$

**Proposition.** Let $P_\bullet\to X$ be a projective resolution and $Y\to I^\bullet$ an injective resolution in an abelian category. Use their actual extensions to integer-indexed cochain complexes. For a morphism $f:P_n\to Y$, let $\Phi_n(f)$ be the degree-$n$ Hom cochain with its only possible component given by $f$ in source degree $-n$, using the canonical identification of the extended term with $P_n$. For $g:X\to I^n$, let $\Psi_n(g)$ be the degree-$n$ Hom cochain from the complex concentrated at $X$ in degree zero, using the canonical identification of the extended term with $I^n$. Then
$$
d_{\mathrm{Hom}}\Phi_n(f)=(-1)^{n+1}\Phi_{n+1}(f\circ d_P),
 \qquad
d_{\mathrm{Hom}}\Psi_n(g)=\Psi_{n+1}(d_I\circ g).
$$
When the corresponding closedness condition holds, these are the underlying cochains of the existing native projective and injective Ext cocycles.

**Proof.** Apply the integer Hom differential formulas for maps to and from a complex concentrated in one degree. Substitute the established differential identities of the extended resolutions and cancel the canonical identifications. The assertions for closed cochains follow from the definitions of the existing cocycles. $\square$

**Proposition.** Let $S$ be a short exact sequence
$0\to A\xrightarrow{a}B\to C\to0$
in an abelian category with the derived category and Ext groups under consideration. Write $A[0],B[0],C[0]$ for the complexes concentrated in degree zero, $Q$ for the functor to the derived category, and
$q:\operatorname{Cone}(a[0])\to C[0]$
for the standard quasi-isomorphism. If $e_S:C[0]\to A[0][1]$ is the actual ordinary Ext class of $S$, then
$$
e_S\circ Q(q)=Q(\partial_{\mathrm{cone}}),
$$
where the right side includes the canonical compatibility with shifts and $\partial_{\mathrm{cone}}$ is the last morphism of the standard cone triangle. At the Hom-cochain level this last morphism is the negative first projection: for every actual cone cocycle with components $(\alpha,\beta)$, its composition with this projection is $-\alpha$.

**Proof.** The ordinary Ext class is the connecting morphism of the short exact sequence of complexes concentrated in degree zero. The canonical comparison of that triangle with the standard cone triangle gives the equality after composition with $Q(q)$. The identifications between the single-complex functors and their images under $Q$ are identities by the established comparison theorem. The cone-cocycle formula follows from the first-component formula for the actual cone lift and bilinearity of composition. $\square$

These results concern projective Hom exactness, the integer Hom differential signs, and the ordinary short-exact Ext class. They do not yet identify the relative Hermitian comparison with the ordinary Hermitian Ext transpose in positive degree. In particular, no positive-degree normalization of that transpose has been assumed or proved. The explicit inducing-form comparison, the selected-constituent signature theorem, External Theorem 2.3, weakly-good unitarity preservation, and good-range nonunitarity reflection remain unproved.

**Proposition.** Fix the actual standard relative complex $K_\bullet$ for the full compact subpair, its conjugation, the normalized integral used to construct the arbitrary-coefficient projective resolutions, and an arbitrary algebraic pair module $T$. Write $D$ for the rational Hermitian dual and
$$
\tau_X:\operatorname{Hom}(K_\bullet\otimes T,DX)
 \xrightarrow{\sim}\operatorname{Hom}(K_\bullet\otimes X,DT)
$$
for the established relative Hermitian cochain isomorphism. Let
$0\to X_1\xrightarrow{a}X_2\xrightarrow{b}X_3\to0$
be any short exact sequence of algebraic pair modules. The two sequences
$$
0\to\operatorname{Hom}(K_\bullet\otimes T,DX_3)
 \to\operatorname{Hom}(K_\bullet\otimes T,DX_2)
 \to\operatorname{Hom}(K_\bullet\otimes T,DX_1)\to0
$$
and
$$
0\to\operatorname{Hom}(K_\bullet\otimes X_3,DT)
 \to\operatorname{Hom}(K_\bullet\otimes X_2,DT)
 \to\operatorname{Hom}(K_\bullet\otimes X_1,DT)\to0
$$
are short exact and are isomorphic by the three maps $\tau_{X_i}$. The second sequence uses the actual standard resolution morphisms induced by $a$ and $b$. For every $n\geq0$, let $\delta_A^n$ and $\delta_B^n$ be the connecting morphisms of the first and second cochain sequences. Then
$$
H^{n+1}(\tau_{X_3})\circ\delta_A^n
 =\delta_B^n\circ H^n(\tau_{X_1}).
$$

**Proof.** Rational Hermitian duality is exact by the established normalized-integral theorem. Apply the preceding proposition to the projective terms of the actual resolution of $T$. The previously proved coefficient naturality of $\tau$ identifies the resulting sequence with the second sequence. Short exactness transfers across this isomorphism. Naturality of the cohomology connecting morphism gives the displayed identity. $\square$

These results concern the actual cochain connecting morphisms and the ordinary short-exact Ext class. They do not yet identify the relative Hermitian comparison with the ordinary Hermitian Ext transpose in positive degree. In particular, no positive-degree normalization of that transpose has been assumed or proved. The explicit inducing-form comparison, the selected-constituent signature theorem, External Theorem 2.3, weakly-good unitarity preservation, and good-range nonunitarity reflection remain unproved.

**Proposition.** Let $\mathcal A$ be an abelian category with the ordinary Ext groups and derived category under consideration, and let $P_\bullet\to X$ be a projective resolution. Write
$$
0\longrightarrow A\xrightarrow{a}B\xrightarrow{b}C\longrightarrow0
$$
for a short exact sequence $S$, and let $e_S\in\operatorname{Ext}^1(C,A)$ be its ordinary Ext class, with the standard cone-triangle convention. For every closed morphism $f:P_n\to Y$, denote by $[f]_P\in\operatorname{Ext}^n(X,Y)$ its specified projective-resolution class. The product of two Ext classes below means ordinary Ext composition.

For every integer $n\geq0$, suppose that
$$
z:P_n\to C,\qquad y:P_n\to B,\qquad x:P_{n+1}\to A
$$
satisfy
$$
z\,d_P=0,\qquad by=z,\qquad ax=y\,d_P,\qquad x\,d_P=0,
$$
where composition in these displayed identities is written from right to left. Then
$$
e_S\circ[z]_P=(-1)^{n+1}[x]_P.
$$
The Ext composition first goes from $X$ to $C$, then from $C$ to $A$.

**Proof.** Use the actual extensions of $P_\bullet$ and $A[0],B[0],C[0]$ to integer-indexed cochain complexes. If $\Phi_n$ is the nonclosed projective cochain construction defined previously, put
$$
\alpha=(-1)^n\Phi_{n+1}(x),\qquad\beta=\Phi_n(y).
$$
The previously proved differential formula and coefficient postcomposition identity imply
$$
d_{\mathrm{Hom}}\beta+a[0]\circ\alpha=0.
$$
Thus the actual standard cone lift is a cocycle. Its image under the standard quasi-isomorphism
$\operatorname{Cone}(a[0])\to C[0]$
is the cocycle of $z$. Its composition with the last morphism of the standard cone triangle is $-\alpha$. Composition of integer Hom cocycles agrees with composition of the corresponding shifted morphisms, without an additional sign. The established cone representative of $e_S$ and the projective left representatives therefore show that $e_S\circ[z]_P$ is the class of $-\alpha$. Additivity of the cohomology projection and the projective Ext equivalence identifies this with $(-1)^{n+1}[x]_P$. This argument includes $n=0$. $\square$

**Proposition.** With $P_\bullet\to X$ as above, let
$$
\kappa_{Y,n}:H^n\operatorname{Hom}(P_\bullet,Y)
 \xrightarrow{\sim}\operatorname{Ext}^n(X,Y)
$$
be the previously constructed Hom--Ext isomorphism. It sends the class of every closed morphism $f:P_n\to Y$ to $[f]_P$, including degree zero. More precisely, if $f=u\pi_0$ for a morphism $u:X\to Y$, then $[f]_P=\operatorname{Ext}^0(u)$.

Let $\delta_S^n$ be the actual cohomology connecting morphism of the short exact Hom cochain sequence obtained from $S$. For every $n\geq0$ and every cohomology class $\eta$,
$$
\kappa_{A,n+1}(\delta_S^n\eta)
 =(-1)^{n+1}\bigl(e_S\circ\kappa_{C,n}(\eta)\bigr).
$$

**Proof.** For degree zero, the extended projective cocycle of $u\pi_0$ agrees with the zero-degree cocycle of the augmented complex morphism. Compatibility with shift by zero and the projective left-representative formula identify its Ext class with $\operatorname{Ext}^0(u)$. Every degree-zero cycle factors through $\pi_0$, since this augmentation is the cokernel of the first differential. This gives the asserted Hom--Ext formula in degree zero; the positive-degree formula was already proved.

For the connecting identity, represent $\eta$ by a cycle $z:P_n\to C$. Projectivity of $P_n$ and the epimorphism $b$ give $y$ with $by=z$. Since $z$ is closed, the kernel property of $a$ gives $x:P_{n+1}\to A$ with $ax=yd_P$. The equality $d_P^2=0$ and the monomorphism $a$ show that $x$ is closed. The actual cohomology connecting morphism sends the class of $z$ to the class of $x$, by the established cohomology connecting formula for a short exact sequence of cochain complexes. Apply the preceding proposition and the Hom--Ext identifications. Since $((-1)^{n+1})^2=1$, the displayed identity follows. $\square$

**Proposition.** Let $D$ be the actual rational Hermitian dual on the algebraic pair-module category with the fixed pair conjugation and normalized integral. For every short exact sequence $0\to X_1\to X_2\to X_3\to0$, its actual dual sequence
$$
0\to DX_3\to DX_2\to DX_1\to0
$$
is short exact. Fix any projective resolution $P_\bullet\to T$ in this category. Write $e_D\in\operatorname{Ext}^1(DX_1,DX_3)$ for the ordinary class of this actual dual sequence, and $\delta_D^n$ for its Hom cohomology connecting morphism. Then, for every $n\geq0$ and every $\eta\in H^n\operatorname{Hom}(P_\bullet,DX_1)$,
$$
\kappa_{DX_3,n+1}(\delta_D^n\eta)
 =(-1)^{n+1}\bigl(e_D\circ\kappa_{DX_1,n}(\eta)\bigr).
$$
No additional hypothesis on the size of the derived category is imposed.

**Proof.** The established normalized-integral theorem gives exactness of rational Hermitian duality. Apply the preceding proposition to the dual short exact sequence. $\square$

The ordinary covariant Ext connecting comparison, including its Hermitian source specialization, is now proved on every class in every degree, with its precise sign and the specified ordinary Ext class. The positive-degree identification of the relative Hermitian comparison with ordinary Hermitian Ext transposition is proved below, with its real degree normalization. Consequently no positive-degree normalization for that Hermitian transpose is asserted. The explicit inducing-form comparison, the selected-constituent signature theorem with one common nonzero real scale, External Theorem 2.3, weakly-good unitarity preservation, and good-range nonunitarity reflection remain unproved.

**Proposition.** Let $\mathcal A$ be an abelian category linear over a ring $R$, and let $Y\to I^\bullet$ be an injective resolution. The contravariant additive functor
$$
X\longmapsto\operatorname{Hom}_{\mathcal A}(X,I^\bullet)
$$
sends every short exact coefficient sequence to a short exact sequence of cochain complexes of $R$-modules.

**Proof.** Precomposition defines the additive functor. For every $n$, injectivity of $I^n$ implies exactness of $\operatorname{Hom}_{\mathcal A}(-,I^n)$. Short exactness of the cochain sequence follows degree by degree. The established linear Yoneda exactness theorem supplies this degreewise assertion over the arbitrary scalar ring $R$. $\square$

**Proposition.** Let
$$
0\longrightarrow A\xrightarrow{a}B\xrightarrow{b}C\longrightarrow0
$$
be a short exact sequence $S$, and let $e_S\in\operatorname{Ext}^1(C,A)$ be its ordinary Ext class with the established cone-triangle convention. Fix an injective resolution $Y\to I^\bullet$. For every closed morphism $f:Z\to I^n$, write $[f]_I\in\operatorname{Ext}^n(Z,Y)$ for its specified injective-resolution class. Let $n\geq0$ and suppose that
$$
z:A\to I^n,\qquad y:B\to I^n,\qquad x:C\to I^{n+1}
$$
satisfy
$$
d_Iz=0,\qquad ya=z,\qquad xb=d_Iy,\qquad d_Ix=0.
$$
Composition is written from right to left. Then
$$
[x]_I=(-1)^{n+1}\bigl([z]_I\circ e_S\bigr).
$$

**Proof.** Extend the complexes and resolutions to integer-indexed cochain complexes, as previously defined. Let $q:\operatorname{Cone}(a[0])\to C[0]$ be the standard quasi-isomorphism. Let $\gamma$ be the Hom cochain obtained from the second component $\Psi_n(y)$ and zero first component by the standard cone construction. Here $\Psi_n$ denotes the previously defined nonclosed injective cochain construction.

Let $c$ be the Hom cocycle corresponding to composition of the last cone-triangle morphism with the shifted morphism of $\Psi_n(z)$, using the canonical identification of successive shifts. The established differential formula for the cone construction gives
$$
\Psi_{n+1}(x)\,q
 =d_{\mathrm{Hom}}\gamma+(-1)^{n+1}c.
$$
Thus the quotient cocycle and the indicated signed cone composition differ by the displayed actual coboundary. Equality of the resulting Hom cohomology classes implies equality of their shifted morphisms in the derived category. The existing cone representative of $e_S$ and the injective right-representative formulas identify these morphisms with the two sides of the asserted Ext identity. Cancel the image of the quasi-isomorphism $q$ and the shifted injective coaugmentation. This proves the assertion in every degree, including zero. $\square$

**Proposition.** Write
$$
\iota_0:Y\to I^0,\qquad
\lambda_{X,n}:H^n\operatorname{Hom}(X,I^\bullet)
 \xrightarrow{\sim}\operatorname{Ext}^n(X,Y)
$$
for the actual coaugmentation and the established injective Hom--Ext isomorphism. The class of $\iota_0u$ is $\operatorname{Ext}^0(u)$ for every $u:X\to Y$. More generally, $\lambda_{X,n}$ sends every closed morphism $f:X\to I^n$ to $[f]_I$ for all $n\geq0$.

Let $\delta_S^n$ be the cohomology connecting morphism of
$$
0\to\operatorname{Hom}(C,I^\bullet)
 \to\operatorname{Hom}(B,I^\bullet)
 \to\operatorname{Hom}(A,I^\bullet)\to0.
$$
For every $n\geq0$ and every $\eta\in H^n\operatorname{Hom}(A,I^\bullet)$,
$$
\lambda_{C,n+1}(\delta_S^n\eta)
 =(-1)^{n+1}\bigl(\lambda_{A,n}(\eta)\circ e_S\bigr).
$$

**Proof.** The extended cocycle of $\iota_0u$ is the degree-zero cocycle of the corresponding coaugmented complex morphism. The common degree-zero shifted-morphism identity and the injective right-representative formula identify its ordinary Ext class with $\operatorname{Ext}^0(u)$. Every closed degree-zero morphism factors through $\iota_0$, by the actual kernel property of the coaugmentation. Together with the previous positive-degree formula, this proves the assertion about $\lambda$ in every degree.

Represent $\eta$ by a closed morphism $z:A\to I^n$. Injectivity of $I^n$ gives $y:B\to I^n$ with $ya=z$. Since $z$ is closed, the actual cokernel property of $b$ gives $x:C\to I^{n+1}$ with $xb=d_Iy$. The epimorphism $b$ and $d_I^2=0$ show that $x$ is closed. The cohomology connecting morphism sends the class of $z$ to that of $x$. Apply the preceding Ext composition formula and the actual Hom--Ext identifications. $\square$

These results apply in particular to the actual injective resolution $D(R_\bullet)$ used to define ordinary Hermitian Ext transposition, where $R_\bullet$ is any projective resolution and $D$ is the rational Hermitian dual with its fixed normalized integral. This specialization is proved for arbitrary algebraic pair coefficients, every cohomology class and every degree. No additional derived-category hypothesis or finite-dimensionality assumption is imposed.

Both ordinary Ext connecting comparisons, covariant and contravariant, are now proved with their exact factor $(-1)^{n+1}$. Compatibility of the existing Hermitian Ext transpose with these operations and its identification with the relative Hermitian cochain comparison in every degree are proved below, with the specified real degree normalization. In particular, naturality and agreement in degree zero alone do not supply this missing identification. The inducing-form comparison, the selected-constituent signature comparison with one common nonzero real scale for all shifts, External Theorem 2.3, weakly-good unitarity preservation, and good-range nonunitarity reflection remain unproved.

**Proposition.** Fix an algebraic pair module $X$, a projective resolution $R_\bullet\to X$, and the actual dual injective resolution $D(X)\to I^\bullet=D(R_\bullet)$, where $D$ is the previously defined rational Hermitian dual with its fixed normalized integral. For every algebraic pair module $T$, the established Hermitian transposition gives an isomorphism
$$
\tau_T:\operatorname{Hom}(T,I^\bullet)
 \xrightarrow{\sim}\operatorname{Hom}(R_\bullet,D(T)).
$$
For every morphism $a:T_1\to T_2$, this isomorphism satisfies
$$
\tau_{T_1}\circ a^*
  =D(a)_*\circ\tau_{T_2}.
$$
Let $S$ be a short exact sequence $0\to T_1\to T_2\to T_3\to0$. Write $\delta_I^n$ and $\delta_R^n$ for the connecting morphisms of the two short exact Hom cochain sequences, respectively. For every $n\geq0$,
$$
H^{n+1}(\tau_{T_3})\circ\delta_I^n
  =\delta_R^n\circ H^n(\tau_{T_1}).
$$

**Proof.** The isomorphism $\tau_T$ is the already established cochain transposition expressed using its actual dual injective resolution. In each degree, the existing identity
$$
\operatorname{tr}(a;f)=\operatorname{tr}(f);D(a)
$$
proves the stated coefficient naturality; semicolons denote composition in the order of application. Consequently, the three isomorphisms $\tau_{T_i}$ form an isomorphism of the actual short exact cochain sequences. Naturality of the cohomology connecting morphism gives the asserted equality, including degree zero. $\square$

**Proposition.** Let $\iota_{T,n}$ and $\pi_{D(T),n}$ denote the established injective and projective Hom--Ext isomorphisms. The existing ordinary Hermitian Ext transpose has the exact expression
$$
E_{X,T}^{\,n}
 =\pi_{D(T),n}\circ H^n(\tau_T)\circ\iota_{T,n}^{-1}.
$$

**Proof.** This is the defining expression of the existing Ext transpose, with the same cochain map and the same actual resolutions. $\square$

These propositions impose no finite-dimensionality or positivity assumption. They establish the cochain connecting comparison for one fixed projective resolution and its actual dual injective resolution. The resulting native Ext connecting identity and coefficient tensor exactness argument have now passed their Lean checks, as proved below. Identification with relative Hermitian transposition and its normalization are proved below in every degree. The inducing-form comparison and selected-constituent signature comparison remain outstanding. External Theorem 2.3, weakly-good unitarity preservation and good-range nonunitarity reflection remain unproved.

**Proposition.** Tensoring on the left by any algebraic pair module is exact. For a fixed chain complex $K_\bullet$, the actual coefficient functor $T\mapsto K_\bullet\otimes T$ preserves short exact sequences. Consequently, the prescribed standard relative projective resolutions and their prescribed coefficient morphisms form a short exact sequence for every short exact coefficient sequence. No finite-dimensionality assumption is imposed on the coefficients.

**Proof.** The existing tensor commutativity isomorphism identifies left tensoring with the already proved exact right tensor functor. Exactness of tensor complexes follows degree by degree. The underlying complexes and morphisms of the actual arbitrary-coefficient standard relative resolutions are precisely these tensor complexes and coefficient morphisms. $\square$

**Proposition.** Extension by zero along an embedding of complex shapes preserves short exact sequences. Let $S$ be a short exact sequence
$$
0\longrightarrow A_1\longrightarrow A_2\longrightarrow A_3\longrightarrow0
$$
in an abelian category. Suppose that $R_j\to A_j$ are projective resolutions and their prescribed morphisms form a short exact sequence. Let $\pi_j:R_j^\bullet\to A_j[0]$ be the actual augmentations after extension to integer-indexed cochain complexes. Let $\partial_R$ be the derived connecting morphism of the extended resolution sequence, and let $e_S\in\operatorname{Ext}^1(A_3,A_1)$ be the native Ext class. Then
$$
\pi_1[1]\circ\partial_R=e_S\circ\pi_3.
$$

**Proof.** In every degree in the image of the embedding, the extended sequence is isomorphic to the original degreewise sequence. Outside that image, all three objects are zero. This proves exactness of extension. The actual resolution morphisms commute with their augmentations. Apply the existing naturality theorem for the derived connecting morphism to that augmentation morphism of short exact sequences. The established cone representative identifies the connecting morphism of $S[0]$ with the native class $e_S$. $\square$

**Proposition.** In the preceding situation, fix an object $Y$. Suppose that the contravariant Hom sequence of the three resolution complexes is also short exact. Write
$$
\kappa_{j,n}:H^n\operatorname{Hom}(R_j,Y)
 \xrightarrow{\sim}\operatorname{Ext}^n(A_j,Y)
$$
for the actual Hom--Ext isomorphisms, and write $\delta^n$ for the connecting morphism of that Hom sequence. For every $n\geq0$ and every class $\eta$,
$$
\kappa_{3,n+1}(\delta^n\eta)
 =\kappa_{1,n}(\eta)\circ e_S.
$$
There is no additional degree scalar.

**Proof.** First work with the actual integer Hom cochains. The established cone boundary identity, valid for every target complex, identifies the quotient cocycle with $(-1)^{n+1}$ times composition with the actual derived connecting morphism. The preceding augmentation identity and the actual projective left representatives identify this composition with native Ext composition.

For the original nonnegative Hom complex, the previously established integer differential formula contributes another factor $(-1)^{n+1}$. These two factors cancel. Thus, if $z:R_1^n\to Y$ is closed, $y:R_2^n\to Y$ restricts to $z$, and $x:R_3^{n+1}\to Y$ is closed with restriction $d_{R_2}y$, then
$$
[x]_{R_3}=[z]_{R_1}\circ e_S.
$$
Every cohomology class has a cycle representative. Short exactness of the Hom sequence supplies the lift $y$ and the factor $x$; injectivity of its first degreewise morphism proves that $x$ is closed. The actual cohomology connecting formula sends the class of $z$ to that of $x$. The established Hom--Ext cycle formulas, including degree zero, complete the proof. $\square$

The last proposition applies to the ACTUAL target relative Hermitian cochain sequence, using the prescribed arbitrary-coefficient resolutions and their prescribed morphisms. Its two exactness hypotheses are established for that sequence. Thus its actual connecting morphism agrees with native first-variable Ext composition on every class in every degree.

**Proposition.** Fix $X$ and a projective resolution $R_X$. Let $D$ be the rational Hermitian dual with its fixed normalized integral, and let
$$
E_{X,T}^{\,n}:\operatorname{Ext}^n(T,D(X))
 \xrightarrow{\sim}\operatorname{Ext}^n(X,D(T))
$$
be the existing ordinary Hermitian Ext transpose. For every short exact sequence $S:0\to T_1\to T_2\to T_3\to0$ and every $\xi\in\operatorname{Ext}^n(T_1,D(X))$,
$$
E_{X,T_3}^{\,n+1}(\xi\circ e_S)
 =e_{D(S)}\circ E_{X,T_1}^{\,n}(\xi),
$$
where $D(S)$ denotes the actual reversed dual short exact sequence.

**Proof.** Use one fixed projective resolution $R_X$ and its actual dual injective resolution throughout. The checked cochain transposition commutes with the coefficient connecting morphisms. Under the existing injective and projective Hom--Ext isomorphisms, the two native connecting comparisons both contribute $(-1)^{n+1}$. Additivity of the existing Ext transpose and the square-one identity for this real unit cancel the two factors. $\square$

The two drafts recorded at the preceding save are now checked and included above. The full relative Hermitian comparison is now identified with ordinary Hermitian Ext transposition in every degree, with the real degree normalization proved below. The inducing-form identity, both signatures in the selected constituent with one common nonzero real normalization for all shifts, External Theorem 2.3, weakly-good unitarity preservation and good-range nonunitarity reflection remain unproved.

**Definition.** Define real units $c_n\in\mathbb Z^\times\subset\mathbb R^\times$ by
$$
c_0=1,\qquad c_{n+1}=c_n(-1)^{n+1}\quad(n\geq0).
$$
Then $c_{n+1}(-1)^{n+1}=c_n$.

**Proposition.** Interchanging the coefficient modules makes the actual relative Hermitian cochain isomorphisms inverse:
$$
\tau_{X,T}=\tau_{T,X}^{-1}.
$$
Consequently, their induced maps on cohomology are also inverse in every degree. No finite-dimensionality assumption is imposed on $T$ or $X$.

**Proof.** A morphism out of a standard relative tensor term is determined by evaluation on the exterior inducing generators. On such a generator,
$$
\operatorname{ev}_T\bigl(\tau_{T,X}(f)(v,x),t\bigr)
 =\overline{\operatorname{ev}_X\bigl(f(\gamma(v),t),x\bigr)}.
$$
Here $\gamma(v)$ means applying the previously defined Lie algebra conjugation to each exterior argument. Applying the displayed formula twice, involutivity of $\gamma$ and of complex conjugation recovers the original evaluation. Injectivity of the rational Hermitian evaluation map and the established determination by generators prove equality of the actual morphisms. Equality of cochain isomorphisms and their cohomology maps follows. $\square$

**Theorem.** Fix the algebraic pair, its conjugation, and the normalized integral as in the standard relative constructions. Let $T$ and $X$ be arbitrary algebraic pair modules. Write $R_T$ and $R_X$ for their actual arbitrary-coefficient standard relative projective resolutions, and write
$$
\kappa_{T,n}:H^n\operatorname{Hom}(R_T,D(X))
 \xrightarrow{\sim}\operatorname{Ext}^n(T,D(X)),\qquad
\kappa_{X,n}:H^n\operatorname{Hom}(R_X,D(T))
 \xrightarrow{\sim}\operatorname{Ext}^n(X,D(T))
$$
for the established Hom--Ext isomorphisms. Let $E_{X,T}^{\,n}$ be the EXISTING ordinary Hermitian Ext transpose, defined using any projective resolution of $X$. For every $n\geq0$ and every
$\eta\in H^n\operatorname{Hom}(R_T,D(X))$,
$$
E_{X,T}^{\,n}\bigl(\kappa_{T,n}(\eta)\bigr)
 =c_n\,\kappa_{X,n}\bigl(H^n(\tau_{T,X})(\eta)\bigr).
$$

**Proof.** Fix $X$ and its standard resolution. First prove the equivalent reversed identity
$$
E_{X,T}^{\,n}\bigl(\kappa_{T,n}(H^n(\tau_{X,T})(\eta))\bigr)
 =c_n\,\kappa_{X,n}(\eta)
$$
for every $T$ and every source class $\eta$, by induction on $n$. In degree zero, the established augmentation comparison and the preceding involution give the identity with $c_0=1$.

For the induction step, take the actual syzygy sequence
$$
0\longrightarrow A\longrightarrow R_T^0\longrightarrow T\longrightarrow0.
$$
The middle module is projective, and its actual rational Hermitian dual is injective. The existing native Ext exact sequence and vanishing for an injective coefficient therefore prove surjectivity of the actual dual-coefficient cohomology connecting morphism. In passing through the established projective Hom--Ext isomorphism, its factor is exactly $(-1)^{n+1}$.

Thus every source class in degree $n+1$ is a connecting class. The actual relative cochain transpose commutes with the cohomology connecting morphisms. The already proved comparison for the varying projective resolutions identifies the target connecting morphism with native first-variable Ext composition, without an extra scalar. The existing ordinary Hermitian Ext transpose intertwines this native composition with composition with the actual dual Ext class. Apply the induction hypothesis. The required equality in degree $n+1$ is precisely
$$
c_{n+1}(-1)^{n+1}=c_n.
$$
This completes the induction. Apply the preceding cohomology involution to recover the original orientation. Independence of the existing ordinary Ext transpose from its chosen projective resolution gives the assertion for every such resolution. $\square$

**Corollary.** Every closed standard relative cochain $f:R_T^n\to D(X)$ has closed actual relative transpose $\tau_{T,X}^n(f)$, and
$$
E_{X,T}^{\,n}([f]_{R_T})=c_n[\tau_{T,X}^n(f)]_{R_X}.
$$
This includes degree zero and arbitrary algebraic coefficients.

**Proof.** The actual cochain morphism commutes with the differentials, so transposition preserves closedness. Apply the theorem to the actual cycle class of $f$ and use the established native Hom--Ext cycle formulas in every degree. $\square$

The full positive-degree ordinary/relative comparison and its real degree normalization are now proved; the degree-zero comparison and both connecting comparisons are retained. The unit $c_n$ depends only on the cohomological degree. This does not yet identify inverse-reciprocity Ext evaluation with the explicit determinant contraction or the normalized inducing coefficient form. Nor does it prove existence, uniqueness or signature comparison for the selected irreducible constituent. External Theorem 2.3, weakly-good unitarity preservation and good-range nonunitarity reflection remain unproved.

**Proposition.** Let $\mathcal A$ be an abelian category linear over a ring $R$, and let $P_\bullet\to X$ be a projective resolution. In every degree, including zero, the existing projective Hom--Ext isomorphism over $R$ sends the class of every prescribed closed morphism $f:P_n\to Y$ to its native ordinary Ext class $[f]_P$.

**Proof.** In positive degree, apply the existing cycle formula over the arbitrary scalar ring. In degree zero, closedness factors $f$ through the actual augmentation, by its cokernel property. The existing degree-zero Hom--Ext formula and the established augmented native Ext identity give the assertion. The original integer-coefficient theorem is retained as a specialization of this single proof. $\square$

**Proposition.** For a finite-dimensional algebraic pair module $T$, the existing finite-coefficient and arbitrary-coefficient standard relative projective resolutions agree, including their actual augmentations.

**Proof.** Both resolutions have the same specified tensor complex and augmentation. Their different projectivity and exactness proofs are propositionally irrelevant. The equality is definitional. $\square$

**Proposition.** Fix the standard relative algebraic pair hypotheses, a compatible conjugation $\gamma$, a finite-dimensional pair module $T$, and an arbitrary pair module $X$. Put $V=T^\vee\otimes D(X)$, where $T^\vee$ is the finite algebraic dual and $D$ is the rational Hermitian dual. Let $\kappa$ be the established finite tensor--Hom cochain isomorphism and let $\tau_{T,X}$ be the actual relative Hermitian cochain transpose. For every relative cochain $a$ and every exterior inducing generator,
$$
\operatorname{ev}_T\!\left(
  (\tau_{T,X}\kappa^{-1}a)(v,x),t\right)
 =
 \overline{\operatorname{ev}_X\!\left(
   \operatorname{ev}_{T^\vee}(a(\gamma(v)),t),x\right)}.
$$
Here $v$ is a tuple of Lie algebra arguments, $\gamma(v)$ applies $\gamma$ to each argument, and $\operatorname{ev}_{T^\vee}$ contracts the finite dual tensor factor against $t\in T$.

More precisely, let $m=\dim_{\mathbb C}(\mathfrak g/\mathfrak h)$, let $j+k=m$, and let
$$
z\in C_j\!\left(\mathfrak g,
  \det(\mathfrak g/\mathfrak h)^*\otimes V\right).
$$
Write $q_j$ for the actual exterior quotient chain map and $A$ for normalized rational averaging. Let $a_z$ be the actual complementary-duality cochain of the actual compact relative projection of $z$. Then
$$
\operatorname{ev}_T\!\left(
  (\tau_{T,X}\kappa^{-1}a_z)(v,x),t\right)
 =
 \overline{\operatorname{ev}_X\!\left(
   \operatorname{ev}_{T^\vee}
     \bigl(\operatorname{contr}_{j,k}(Aq_jz)(q\gamma(v)),t\bigr),x\right)}.
$$
The contraction is the previously defined determinant contraction: on an elementary tensor $a\otimes(\omega\otimes u)$, it evaluates to $\omega(a\wedge w_1\wedge\cdots\wedge w_k)u$. The displayed formula uses the actual quotient and averaging maps.

**Proof.** Combine the established full exterior-generator evaluation of the actual Hermitian cochain transpose with the existing inverse finite tensor--Hom evaluation. Apply the established complementary-duality projection formula to obtain the determinant contraction after the actual quotient and normalized averaging. Neither assertion assumes positivity or finite-dimensionality of $X$; the absolute chain $z$ need not be closed. $\square$

**Proposition.** Every complex cycle of the existing finite-coefficient standard resolution has a closed actual standard-relative transposed complex cycle $\psi$. Its existing ordinary Hermitian Ext transpose is
$$
E_{X,T}^{\,n}([f]_{R_T})=c_n[\psi]_{R_X},
\qquad
c_0=1,\quad c_{n+1}=c_n(-1)^{n+1},
$$
and the underlying morphism of $\psi$ is precisely $\tau_{T,X}^{\,n}(f)$. This holds in every degree, including zero, and for any projective resolution used in $E$.

**Proof.** Apply the arbitrary-ring Hom--Ext cycle formula over $\mathbb C$. Use the equality of the two actual standard resolutions and the previously proved native relative transpose formula. Closedness of the prescribed transposed morphism constructs $\psi$ in the actual complex cycles. The same arbitrary-ring formula identifies its native Ext class. $\square$

**Proposition.** In the actual compact middle-degree construction for a proper theta-stable parabolic, fix the determinant coordinate $\varepsilon$. There is a single constructed middle comparison $E$ with the established characterization on every finite compact-type Hom space. For every inducing pair morphism $b:X\to D(X)$ and every compact-type morphism $f:T\to L_s\Pi(X)$, its actual determinant cycles $\xi,\theta$ admit an actual standard-relative transposed complex cycle $\psi$ such that
$$
\operatorname{rec}(f;F_b)=c_s[\psi]_{R_X}.
$$
Here $F_b$ is the actual derived coefficient-form morphism defined using this same $E$, $\operatorname{rec}$ is the existing derived Hermitian Ext reciprocity equivalence, and the determinant representative $\theta$ and its relation to $\xi$ are the prescribed ones in the constructed middle comparison.

Write $a_\xi$ for the actual untwisted duality cochain of $\xi$. For every exterior tuple $v$ and coefficient vectors $x,t$,
$$
\operatorname{ev}_T(\psi(v,x),t)
 =
 \overline{\operatorname{ev}_X\!\left(
   \operatorname{ev}_{T^\vee}(a_\xi(\gamma(v)),t),x\right)}.
$$
Every actual induced pairing value is consequently the existing inverse-reciprocity evaluation of $c_s[\psi]_{R_X}$.

**Proof.** Construct the middle comparison using the existing fixed-determinant-coordinate theorem. Apply the established induced-pairing theorem to obtain the actual cycles $\xi,\theta$, their determinant-cochain identity and their exact reciprocal ordinary Ext class. Apply the preceding complex-cycle transpose result to this same $\theta$, retaining the proved real unit $c_s$. This proves the claimed reciprocal class. Its exterior-generator evaluation follows from the actual termwise transpose and determinant-cochain identity, using the first evaluation proposition above. Applying the inverse of the existing reciprocity equivalence proves the assertion about every actual pairing value. No unrelated isometry or caller-supplied class compatibility is used. $\square$

The normalized ordinary/relative Ext comparison is now applied to the ACTUAL constructed middle pairing and its prescribed determinant cocycles. The cochain evaluation has an independent determinant-contraction formula. The inverse-reciprocity evaluation of these classes still has to be identified with the normalized inducing coefficient form and then restricted to the actual selected irreducible constituent. These results do not yet prove that inducing-form identity, the common-scale selected-constituent signature comparison, External Theorem 2.3, weakly-good unitarity preservation or good-range nonunitarity reflection.


The inverse construction for prescribed cocycles is now proved. For the actual compact restriction--Zuckerman adjunction, every prescribed closed restricted injective cochain has a Zuckerman cocycle representative whose counit equals that cochain exactly. Its cohomology class is the inverse of the established derived Hom comparison. For the actual dual injective resolution, a prescribed projective cocycle has an injective cocycle whose underlying morphism is precisely its ordinary Hermitian transpose and whose Ext transpose is the prescribed projective class. These assertions hold in every degree, including zero.

Combining these constructions, the inverse derived Hermitian reciprocity functional of every prescribed projective cocycle has a representative with exactly the required ordinary-transpose counit. Its existence does not assume the desired form comparison. The existing Ext evaluation is also proved to commute with multiplication by every integer unit. All four new declarations and the five previous reciprocity declarations have been examined after import; their only axioms are propositional extensionality, classical choice and quotient soundness.

The explicit scalar evaluation and its application to the actual middle determinant pairing have subsequently been proved, as detailed below. Identification with the normalized inducing form, the selected-constituent signature comparison with one nonzero real scale, External Theorem 2.3, weakly-good unitarity preservation and good-range nonunitarity reflection remain unproved.


The explicit evaluation of inverse Hermitian Ext reciprocity is now proved in every degree, including zero. For every prescribed closed projective cocycle and every compact-type vector, there is a finite compact projection such that, for every larger projection and every actual Bernstein cycle whose term is the prescribed compact-unit generator, the reciprocal functional equals the conjugate evaluation of the prescribed projective cochain. The same formula is proved for its native Ext class. The proof uses the previously constructed inverse cocycle with its exact ordinary-transpose counit and the established actual derived evaluation. It assumes neither the desired scalar identity nor a form-preserving isomorphism.

Both new declarations have been examined after import with only propositional extensionality, classical choice and quotient soundness. The actual-cycle condition and the finite projection threshold are hypotheses of those compact-unit formulas; the finite-sum result below removes the threshold. The middle-degree compact-unit determinant-contraction application is proved below. The normalized inducing-form identity, the selected-constituent comparison with one common nonzero real scale, External Theorem 2.3, weakly-good unitarity preservation and good-range nonunitarity reflection remain unproved.


The explicit scalar evaluation of inverse Hermitian Ext reciprocity is now proved in every degree, including zero, for every prescribed closed projective cocycle. For every compact-type vector there is a finite compact projection such that, for every larger projection and every actual Bernstein cycle whose term is the prescribed compact-unit generator, the inverse-reciprocity functional evaluates as the conjugate of the prescribed projective-cocycle evaluation. The same assertion is proved for the native Ext class of every closed projective cochain. The argument constructs the inverse cocycle with exactly the ordinary-transpose counit and applies the previously proved actual derived evaluation; it does not assume the desired scalar identity.

This evaluation now applies to the actual constructed middle pairing. The fixed determinant coordinate and the characterization of its single middle comparison on every finite compact-type Hom space are retained. For every coefficient morphism and compact-type morphism there are a prescribed relative determinant cycle and one absolute representative of its inverse determinant untwist. This representative is chosen before the vector and compact projection. The actual induced pairing on every sufficiently large prescribed standard compact-generator cycle is the explicit determinant contraction after the actual relative quotient and normalized rational averaging, multiplied by the already proved real degree unit
$$
c_0=1,\qquad c_{n+1}=c_n(-1)^{n+1}.
$$
The two Hermitian conjugations cancel. No inverse-reciprocity evaluation remains on the right-hand side.

The absolute representative is not assumed closed; only its relative projection is prescribed. The actual-cycle condition and the finite projection threshold remain hypotheses of this scalar formula. Identification of the required nilradical generators and their cycles, the normalized inducing-form identity on the bottom layer, the selected-constituent signature comparison with one common nonzero real scale, proper-parabolic External Theorem 2.3, weakly-good unitarity preservation and good-range nonunitarity reflection remain unproved. Three new declarations and the four earlier middle-pairing declarations have been examined after import, with only propositional extensionality, classical choice and quotient soundness.


**Proposition.** Retain the actual Bernstein induction functor $\Pi$, its derived functor $L_n\Pi$, the rational Hermitian dual $D$, and the derived Hermitian Ext reciprocity already constructed. Let $R_\bullet\to X$ be a projective resolution, let $T$ be a projective compact pair module, and put
$$
J_\bullet=\Pi(R_\bullet),\qquad
M^\bullet=\operatorname{Hom}(R_\bullet,D(\operatorname{Res}T)).
$$
Write $\kappa_R$ for the established projective cohomology--Ext isomorphism and $A_R:L_n\Pi(X)\to H_n(J_\bullet)$ for the actual derived resolution comparison. Let $\operatorname{evExt}$ denote evaluation of the inverse of the actual derived Hermitian Ext reciprocity. Let $I$ be any finite index set. For $i\in I$, choose $a_i$ in the compact Hecke algebra and $x_i\in R_n$. Suppose that $z\in Z_n(J_\bullet)$ satisfies
$$
\iota_n z=\sum_{i\in I}[a_i\otimes x_i].
$$
Here $[a_i\otimes x_i]$ denotes the actual Bernstein balanced-tensor class. If $\theta\in Z^n(M^\bullet)$ and $t\in T$, then
$$
\operatorname{evExt}\bigl(\kappa_R[\theta]\bigr)
       \bigl(t,A_R^{-1}[z]\bigr)
 =
 \sum_{i\in I}
   \overline{\operatorname{ev}_{\operatorname{Res}T}
         \bigl(\theta(x_i),a_i^\dagger t\bigr)}.
$$
The compact adjoint operation is $a^\dagger t=c_T^{-1}((\operatorname{id}\otimes S^\ast a)\delta_{\overline T}(c_Tt))$, as established in the [Hermitian induction evaluation](hermitian_dual_complexes.md). Here $c_T:T\to\overline T$ is the canonical conjugate-linear identification, $\delta_{\overline T}$ is the rational compact coaction on the conjugate module, and $S^\ast$ is the convolution antipode. Only the total sum is required to be a cycle. No individual summand is assumed closed, and no compact projection threshold is imposed.

**Proof.** Choose the actual inverse-reciprocity cocycle whose adjunction counit is exactly the ordinary Hermitian transpose of $\theta$. The established derived Hermitian evaluation computes its value on $z$ by the corresponding closed dual cochain. Evaluate this additive functional on the displayed finite sum. Apply the general compact Hom evaluation to each summand and use the Hermitian transpose evaluation. This proves the formula. $\square$

**Corollary.** Every $z\in Z_n(J_\bullet)$ admits one such finite compact expansion, chosen independently of $\theta$ and $t$. The displayed formula holds for all $\theta$ and $t$ with that same expansion.

**Proof.** The previously proved surjectivity of the compact Bernstein generator gives a compact Hecke tensor representing $\iota_nz$. The existing finite-sum decomposition theorem for tensor products expresses that tensor as a finite sum of elementary tensors. Apply the proposition. $\square$

Both results hold in every degree, including zero. Their principal source and imported declarations have been verified, together with the two earlier compact-unit projection formulas, using only propositional extensionality, classical choice and quotient soundness. The normalized inducing-form identity and selected-constituent signature comparison required by External Theorem 2.3 remain unproved.


**Proposition.** Retain the actual compact middle-degree Bernstein--Zuckerman construction above. Fix a finite-dimensional compact pair module $T$ and a determinant coordinate $\varepsilon$. There exists a single constructed middle comparison $E$ characterized on all finite compact Hom spaces for all coefficients. Put $s=\dim_{\mathbb C}(\mathfrak u\cap\mathfrak k)$. Given a coefficient morphism $b:X\to D(X)$ and a compact-type morphism $f:T\to L_s\Pi(X)$, choose the prescribed relative determinant cycle $\xi$ and one absolute representative $\zeta$ of its inverse determinant untwist. This choice is made before all vectors and compact generators.

Let $\mathfrak m$ be the compact Levi tangent Lie algebra and $q:\mathfrak k\to\mathfrak k/\mathfrak m$ the quotient map. In the standard relative resolution $R_\bullet\to X$, define
$$
w(v,x)=[1\otimes(qv_1\wedge\cdots\wedge qv_s)]\otimes x
\in\bigl(U(\mathfrak k)\otimes_{U(\mathfrak m)}\textstyle\bigwedge^s(\mathfrak k/\mathfrak m)\bigr)\otimes X.
$$
The bracket denotes the class in the displayed balanced tensor product. Let $I$ be a finite index set, with compact Hecke elements $a_i$, exterior tuples $v_i$ and vectors $x_i$. Suppose that an actual cycle $z$ in the standard Bernstein complex satisfies
$$
\iota_s z=\sum_{i\in I}[a_i\otimes w(v_i,x_i)].
$$
Let $B_b$ be evaluation of the actual derived coefficient-form morphism constructed with this same middle comparison. Write $q_s$ for the actual exterior quotient chain map and $A$ for normalized rational averaging. Define
$$
C_\zeta(v,t,x)=
\operatorname{ev}_X\!\left(
  \operatorname{ev}_{T^\vee}
    \left(\operatorname{contr}_{s,s}(Aq_s\zeta)(q\gamma(v)),t\right),x\right).
$$
The contraction and finite dual evaluations are the actual previously defined maps; $\gamma$ is the compatible Lie conjugation. With the compact adjoint action $a^\dagger$ defined above,
$$
B_b\bigl(f(t),A_R^{-1}[z]\bigr)
 = c_s\sum_{i\in I} C_\zeta(v_i,a_i^\dagger t,x_i),
\qquad
c_0=1,\quad c_{n+1}=c_n(-1)^{n+1}.
$$
Only the total sum must be closed. No compact projection threshold, positivity, or finite-dimensionality of $X$ is assumed. The absolute representative $\zeta$ need not be closed.

**Proof.** Apply the established relative Ext description of the actual middle pairing, retaining its prescribed transposed projective cocycle and the same determinant representative. Apply the finite-sum inverse-reciprocity evaluation to the displayed cycle. On each summand, the actual exterior-generator transpose formula cancels the two Hermitian conjugations. The established complementary-duality projection formula identifies the remaining value with $C_\zeta$. The previously proved integer-unit scaling formula gives the factor $c_s$. $\square$

The compact-unit formula retains its previously checked proof. Its proposed derivation as a singleton specialization encountered a verification timeout; that separate draft is preserved. The new principal-source declaration and all five previous middle-pairing declarations have been examined after import, using only propositional extensionality, classical choice and quotient soundness.

The formula must still be identified with the normalized inducing Hermitian form on the actual bottom layer. The selected constituent, simultaneous signatures with one common nonzero real scale, the proper-parabolic clause of External Theorem 2.3, and the requested unitarity and nonunitarity conclusions remain unproved.


**Definition.** Fix the determinant coordinate $\varepsilon$. A natural middle comparison $E:L_s\Pi\overset{\sim}{\longrightarrow}R^s\Gamma$ has the prescribed compact Hom characterization if, for every coefficient module $Y$, every finite-dimensional compact module $T$, and every $f:T\to L_s\Pi(Y)$,
$$
E_Y\circ f=\mathcal C_{T,Y,\varepsilon}(f).
$$
Here $\mathcal C_{T,Y,\varepsilon}$ is the actual determinant-coordinate compact Hom comparison already constructed.

**Theorem.** There is exactly one natural middle comparison with this characterization. This comparison is independent of the compact module, coefficient module and compatible conjugation. The preceding finite-sum pairing formula holds for every comparison satisfying this characterization. Consequently the same comparison may be fixed before any compact types or coefficient forms are varied.

**Proof.** The established construction gives existence. If $E$ and $E'$ have the characterization, their components have the same composite with every morphism from a finite-dimensional compact module. The previously proved finite-compact-Hom extensionality theorem identifies each component. Function extensionality and extensionality of natural transformations and isomorphisms give $E=E'$. For a given characterized comparison, apply the preceding existential finite-sum pairing theorem and identify its comparison with the given one by this uniqueness. Transfer the complete pairing formula along that equality. $\square$

The characterization and all three new propositions have been verified in the principal source and examined after import, with only propositional extensionality, classical choice and quotient soundness. The structural projectivity needed for the derived Bernstein functor is supplied by the preceding algebraic coalgebra-decomposition results. The normalized inducing-form identity, the selected-module assertions and the common real signature scale of External Theorem 2.3 remain to be proved.


**Theorem (prescribed relative representatives of the actual pairing).** Fix the determinant-characterized middle comparison $E$ constructed above. Let $T$ be a finite-dimensional compact module, let $X$ be an arbitrary inducing coefficient module, and let $b:X\to D X$ be a morphism to its algebraic Hermitian dual. Write $C_T(X)$ for the established compact relative chain complex with coefficient $X\otimes T^\vee$, and write $h_X$ for the actual compact-multiplicity isomorphism with its middle homology. If $f:T\to L_s\Pi(X)$ and $\xi\in C_T(X)_s$ is a cycle satisfying $h_X(f)=[\xi]$, then the reciprocal ordinary Ext class of the actual derived coefficient-form morphism is represented by the determinant dual of $C_T(b)(\xi)$. Here $C_T(b)$ is the actual relative coefficient chain morphism. The representative is thus prescribed in the original inducing coefficient before $b$ is applied.

More precisely, the standard tensor--Hom correspondence gives a closed projective representative $\theta$ of this determinant dual. Its actual standard relative Hermitian transpose $\psi$ represents the reciprocal Ext class with the previously proved degree unit $c_s$. Both the exact cochain equality and every exterior-generator evaluation hold for these prescribed representatives. The unit satisfies $c_0=1$ and $c_{n+1}=c_n(-1)^{n+1}$. No positivity or finite-dimensionality of $X$ is assumed.

**Proof.** First prescribe an arbitrary relative representative of the required class in $C_T(DX)$. The established determinant-cycle theorem supplies the corresponding projective representative. Its projective homology class agrees with the representative in the previously proved actual pairing formula, since both map to the same compact Hom element. Applying the projective Hom--Ext comparison and the Hermitian Ext transpose therefore gives the same reciprocal class. Next apply the established naturality of the actual compact-multiplicity comparison to $b$. Naturality identifies the required relative class with $[C_T(b)(\xi)]$, independently of the lift between projective resolutions. Finally apply the proved standard-relative transpose theorem, including its degree unit, and the explicit exterior-generator evaluation theorem. This proves all assertions. $\square$

The three principal-source declarations and their imported examinations use only propositional extensionality, classical choice and quotient soundness. The normalized inducing-form identity on the actual bottom layer, its passage to the selected irreducible constituent, and the remaining assertions of External Theorem 2.3 are not asserted here.


**Theorem (change of Lie pair on compact relative chains).** Let $\mathfrak g$ and $\mathfrak g'$ be complex Lie algebras with compatible rational actions of the same compact algebraic group. Let $\mathfrak m\subseteq\mathfrak g$ and $\mathfrak m'\subseteq\mathfrak g'$ be invariant Lie subalgebras, and let $X$ and $X'$ be rational coefficient modules. Suppose that $j:\mathfrak g\to\mathfrak g'$ is a rational Lie morphism carrying $\mathfrak m$ into $\mathfrak m'$ and that $f:X\to X'$ is a rational linear map satisfying $f(xv)=j(x)f(v)$ for all $x\in\mathfrak g$ and $v\in X$. Then $\Lambda^n j\otimes f$ descends through the relative relations and compact coinvariants to a morphism of the established compact relative complexes. On every absolute representative it is precisely the image of $\Lambda^n j\otimes f$. No positivity, finite-dimensional coefficient, or nonzero-degree hypothesis is imposed.

**Proof.** Compatibility with the evaluated group actions proves colinearity of the exterior map. The previously proved naturality of the relative relations permits passage to the relative quotient. Functoriality of rational compact coinvariants then gives the required map. The absolute-representative identity follows from the quotient definitions. Finally, the established naturality of the exterior boundary, followed by the actual quotient projections, proves compatibility with the differential. $\square$


**Theorem (resolution and cycle formula for the actual Shapiro map).** Let $\mathfrak q\subseteq\mathfrak g$ be an inclusion of algebraic Lie pairs at fixed compact algebraic group, let $Z$ be an arbitrary coefficient module for the smaller pair, and let $J_\bullet\to Z$ be a projective resolution. Write $I$ for the existing algebraic enveloping-induction functor and $C_0,C_1$ for simultaneous coinvariants over the smaller and larger pairs. Applying the ordinary Shapiro isomorphism termwise gives
$$
a_J:C_0(J_\bullet)\overset{\sim}{\longrightarrow}C_1(IJ_\bullet).
$$
Its degree-$n$ component sends the class of $z\in J_n$ to the class of the actual inducing vector $1\otimes z$. The existing derived Shapiro isomorphism is the homology map of $a_J$, transported by the established projective-resolution comparisons.

If $K_\bullet\to IZ$ is any projective resolution and $\phi:IJ_\bullet\to K_\bullet$ preserves augmentation, then this same Shapiro map is computed by $H_n(C_1(\phi)\circ a_J)$. In particular, take $K_\bullet$ to be the established standard relative resolution of $IZ$. If $e$ denotes its actual compact relative-chain isomorphism, the Shapiro image of every prescribed cycle is represented by
$$
e^{-1}\circ C_1(\phi)\circ a_J.
$$
All degrees, including zero, and arbitrary $Z$ are allowed. The map $\phi$ is not required to be invertible.

**Proof.** Apply the existing derived projection formula to the ordinary coinvariant Shapiro isomorphism on $J_\bullet$. The comparison for the identity functor on scalar modules is the identity on homology. This gives the stated formula for the actual derived isomorphism. Naturality of the projective-resolution comparison identifies the result after any augmented lift $\phi$. Compose with the established standard relative-chain isomorphism. Naturality of the homology projection gives the asserted formula on each prescribed cycle. The inducing-vector identity follows by applying the inverse ordinary coinvariant isomorphism to its previously proved generator identity. $\square$

This result establishes the actual Shapiro formula for every augmented lift. The canonical exterior lift still requires its rational and enveloping compatibility and its augmentation identity before the top opposite-nilradical contraction can be applied. No normalized inducing-form identity or selected-constituent conclusion is inferred solely from this formula.


**Theorem (canonical map on standard relative enveloping complexes).** Let $j:\mathfrak g\to\mathfrak g'$ be a complex Lie morphism with $j(\mathfrak m)\subseteq\mathfrak m'$. Write $U(j)$ for the induced morphism of universal enveloping algebras and $q,q'$ for the quotient maps by $\mathfrak m,\mathfrak m'$. The established standard relative induced terms admit the canonical linear map $f_n$ satisfying, for every $u\in U(\mathfrak g)$ and $\omega\in\Lambda^n\mathfrak g$,
$$
f_n\bigl(u\otimes\Lambda^n(q)\omega\bigr)
 =U(j)(u)\otimes\Lambda^n(q'\circ j)\omega.
$$
This map commutes with the actual standard relative differentials, satisfies $f_n(av)=U(j)(a)f_n(v)$ for all $a\in U(\mathfrak g)$, and preserves the actual degree-zero augmentation. These identities impose no dimension or range restriction.

**Proof.** The universal enveloping map intertwines the negative right regular coefficient actions, since $U(j)(-u\iota(x))=-U(j)(u)\iota(jx)$. The established map on relative Lie chains therefore applies. Transport through the actual relative enveloping-to-induced equivalences defines $f_n$ and gives its displayed generator formula. Naturality of the relative boundary proves compatibility with the standard differential. Surjectivity of the relative quotient and the enveloping action on induced generators prove semilinearity. Finally the universal property of $U(\mathfrak g)$ identifies the scalar augmentation after $U(j)$ with the original augmentation. The actual degree-zero relative augmentation then gives the asserted augmentation identity. $\square$

This proves the canonical comparison at the enveloping level. Its rational compatibility and its extension by the actual coefficient unit to an augmented pair-resolution lift remain necessary before applying the preceding Shapiro cycle formula to the opposite-parabolic inclusion. The normalized inducing-form identity and the selected-constituent assertions remain unproved.


**Definition (rational relative-chain morphism).** Before taking compact coinvariants, the exterior map in the change-of-Lie-pair theorem descends to a rational morphism between the relative chain quotients themselves. On an absolute representative its value is the relative class of $\Lambda^n j\otimes f$. The declaration `rationalRelativeChainHom` retains this established colinear quotient morphism, so that it can be used in constructing actual algebraic pair morphisms. Its proof and the subsequent compact relative map are unchanged; the previously private quotient construction is now public.

The complete principal source and all five public declarations were examined again after this additional rational morphism was exposed. All five imported reports use only the standard axioms. The canonical exterior lift still requires its rational realization as a pair-resolution morphism before the normalized bottom-layer pairing is established.


**Lemma (adjunction and augmented comparisons).** Let $F\dashv G$ be an adjunction of functors preserving zero morphisms. A chain map $\psi:J_\bullet\to G(K_\bullet)$ has a degreewise adjoint $\phi:F(J_\bullet)\to K_\bullet$. If $p:J_0\to Z$ and $q:K_0\to FZ$ satisfy $G(q)\psi_0=\eta_Zp$, then $q\phi_0=F(p)$.

**Proof.** Naturality of the adjunction bijection proves compatibility with the differentials. Apply the same bijection to the augmentation equality, and use the unit identity. $\square$


**Corollary (the actual algebraic induction extension).** Apply the preceding lemma to the established enveloping-induction/restriction adjunction. The extended chain map sends the inducing generator $1\otimes v$ to $\psi_n(v)$ in every degree. If the original comparison is augmented over the actual coefficient unit, the extension is an augmented lift of the identity on the induced module. No invertibility assertion about the chain map is required.

**Proof.** The generator formula is the established induction adjunction bijection followed by evaluation on $v$. The augmentation assertion is the preceding lemma. $\square$


**Theorem (canonical comparison with coefficients).** Let $j:\mathfrak g\to\mathfrak g'$ be a rational Lie morphism between algebraic pairs with the same compact group, carrying the chosen compact Lie subalgebra into the target compact Lie subalgebra. The established relative enveloping map is a rational pair morphism and commutes with the standard differential. For every coefficient morphism $a:Z\to\operatorname{Res}_jY$, it induces a chain map between the established standard resolutions. On a pure tensor $k\otimes z$ this chain map is $f_n(k)\otimes a(z)$, where $f_n$ is the actual relative enveloping comparison. Its augmentation is the prescribed coefficient morphism $a$. No finite-dimensionality or positivity hypothesis is imposed on the coefficients.

**Proof.** The established rational exterior map for the negative right regular enveloping action is transported through the actual relative enveloping-to-induced equivalences. Enveloping semilinearity gives Lie equivariance. Naturality of the boundary and the enveloping augmentation gives the chain and augmentation identities. Tensor the resulting map with $a$ and use the existing restriction--tensor isomorphism. The inverse component of this isomorphism acts as the identity on underlying tensors, by its hom--inverse identity. Scalar evaluation of the trivial-factor augmentation proves the coefficient augmentation formula. $\square$


**Theorem (canonical standard Shapiro comparison).** Fix an inclusion of algebraic Lie pairs at the same compact group and the established arbitrary-coefficient standard resolutions of $Z$ and $IZ$, where $I$ is the actual enveloping-induction functor. The canonical exterior map, tensored with the actual adjunction unit, extends by the induction adjunction to a chain map $IJ_Z\to J_{IZ}$. This specific map is an augmented lift of the identity on $IZ$. On every inducing generator it retains the original exterior comparison and the inducing coefficient vector $1\otimes z$.

Compose its simultaneous-coinvariant map with the ordinary Shapiro comparison and the inverse established relative-chain comparison. The resulting canonical map induces the existing derived Shapiro isomorphism and computes its image on every prescribed cycle. On the standard representative of $\omega\otimes z$, its value is the actual relative class of $\Lambda^n(j)(\omega)\otimes(1\otimes z)$, where $j$ is the Lie inclusion. Neither a freely chosen comparison isomorphism nor invertibility of the chain lift is assumed.

**Proof.** Apply the verified coefficient comparison to the actual adjunction unit. Its augmentation identity and the degreewise adjunction lemma give an augmented identity lift. Evaluate the established induction bijection on the original inducing generator and apply the coefficient pure-tensor identity. The previously proved Shapiro theorem for augmented lifts now applies to this particular map. Finally use the actual ordinary Shapiro generator formula and the inverse relative-chain comparison on exterior generators. $\square$

The opposite-nilradical normalization of the resulting Hermitian pairing and its descent to the selected irreducible constituent remain unproved.


**Lemma (the actual nilradical comparison on representatives).** The established compact opposite-nilradical chain isomorphism sends the class of every absolute nilradical chain to its actual relative-chain class under the nilradical inclusion. The coefficient is unchanged.

**Proof.** The established term equivalence has precisely this exterior-inclusion formula. Its component is the forward component of the already proved chain isomorphism. $\square$

The preceding source is preserved. The only addition is this public representative formula; the established isomorphism, coefficient action and normalization are unchanged.


**Theorem (the actual compact opposite-nilradical comparison).** For the compact opposite parabolic and its full compact Levi tangent algebra, compose the established nilradical-to-relative chain isomorphism, the standard relative-to-coinvariant comparison, and the canonical standard Shapiro map. This actual chain map sends every exterior tensor to the relative class of its two actual Lie inclusions with coefficient the original inducing vector. Its homology map is the existing derived Shapiro isomorphism, transported through the fixed standard-resolution source comparison. The same equality holds on every prescribed cycle class, in all degrees.

The pre-existing bottom-layer multiplicity-to-nilradical-homology isomorphism equals the pre-existing derived-coinvariant multiplicity isomorphism followed by the inverse standard nilradical comparison. Consequently its composite with homology of the explicit nilradical map is the existing derived Shapiro comparison. No freely chosen replacement isomorphism is used.

**Proof.** Compose the three verified chain comparisons and apply their established representative formulas. The canonical standard Shapiro homology and cycle formulas give the first assertions. In the pre-existing multiplicity isomorphism, the comparison attached to the arbitrary chosen resolution cancels with its inverse. This yields exactly the standard normalization. The final equality follows by cancellation of that standard isomorphism with its inverse. $\square$


**Definition.** The standard derived-coinvariant-to-relative-homology isomorphism is the established standard resolution's left-derived comparison followed by the homology isomorphism of the inverse relative-chain comparison.

**Theorem.** Every previously established projective-resolution-to-relative-homology comparison factors through this same standard isomorphism. The standard isomorphism is natural in every morphism of algebraic coefficient modules, with the actual compact relative coefficient chain map.

**Proof.** In the definition of the old resolution comparison, cancel the given resolution's left-derived isomorphism with its inverse. For naturality, use the established morphism of arbitrary-coefficient standard resolutions. Combine the existing naturality theorem for the left-derived resolution comparison with the existing naturality theorem for relative homology, and apply the preceding factorization on both sides. $\square$


**Theorem (actual bottom-layer coefficient representatives).** Apply the established induction--tensor isomorphism to the determinant-normalized compact opposite-parabolic multiplicity coefficient. The canonical nilradical representative then has the original inducing vector and unchanged restricted-contragredient coefficient. The original Bernstein relative-homology isomorphism equals the pre-existing multiplicity comparison followed by actual Shapiro and this tensor transfer.

Use precisely the opposite-induced-to-compact-submodule isomorphism chosen in the existing bottom-layer multiplicity definition. Composing the explicit chain representative with this coefficient map gives the actual Bernstein relative class in that compact submodule. On exterior tensors it retains the original two coefficient vectors; under inclusion in ambient opposite induction its inducing vector is the original ambient inducing generator. Every prescribed nilradical cycle representing the established bottom-layer multiplicity therefore gives the actual relative cycle class required by the derived Hermitian pairing theorem.

**Proof.** The induction--tensor isomorphism has the established inducing-generator identity. Naturality of the standard derived-coinvariant-to-relative comparison cancels the tensor isomorphism and its inverse in the pre-existing multiplicity formula. Its standard factorization cancels the remaining projective-resolution comparison. For the compact submodule, use the exact isomorphism already chosen in the old definition and its ambient-generator identity. Naturality of the existing Bernstein relative-homology comparison cancels that isomorphism with its inverse. Functoriality of homology projections gives the cycle formula. $\square$

For every invariant Hermitian Levi form, the existing algebraic opposite-induced form may be chosen so that its restriction to these actual compact-submodule inducing generators equals the original Levi form exactly. This assertion imposes no positivity hypothesis.

This identifies the actual coefficient representatives and their inducing-generator form normalization. The normalized derived Hermitian pairing and its signature comparison in the selected irreducible constituent remain unproved.


**Lemma (the actual conjugated arguments).** The positive nilradical inclusion followed by the actual compact Levi quotient map is precisely the positive summand of the established quotient decomposition. Real conjugation on the included opposite nilradical agrees with the established opposite-to-positive conjugation followed by this positive inclusion. Consequently the conjugated Lie arguments in the existing Hermitian transpose formula, using the actual compact pair conjugation, are exactly the positive-summand arguments in the corrected opposite-first determinant contraction, in every degree.

**Proof.** Evaluate the established quotient decomposition at the positive summand. The proved underlying formula for opposite-to-positive conjugation identifies its ambient vector with actual real conjugation. Apply the quotient map and evaluate pointwise on a tuple of nilradical vectors. $\square$


**Theorem (actual untwisted contraction).** The two established nilradical inclusions followed by the compact Levi quotient map equal the opposite summand of the established compact quotient decomposition. The same identity holds on all exterior powers and exterior chains, retaining the coefficient vector.

For every algebraic coefficient module and every scalar coordinate on the dual determinant line, inverse determinant untwisting inserts precisely the inverse image of one under that coordinate. The existing untwisted complementary term, on any absolute representative, is contraction after this inverse untwisting, passage to the actual relative quotient, and normalized algebraic averaging. The same formula computes the existing complementary cocycle of any prescribed cycle. For a finite sum of nilradical representatives, only the total sum is required to be a cycle.

Apply the actual bottom-layer nilradical chain map followed by the prescribed coefficient morphism tensored with the restricted contragredient. On each exterior tensor, the coefficient is exactly the image of the original inducing generator under the already chosen compact-submodule realization and the prescribed coefficient morphism. For any finite representative of a nilradical cycle, the existing untwisted duality cycle map of its actual coefficient image is contraction of the averaged sum of these coefficients. Thus the same formula applies to the dual morphism of the established restricted opposite-induced Hermitian form.

With the corrected opposite-first determinant coordinate, contraction in the actual relative dimension gives the original normalized Levi coefficient pairing, including indefinite forms and degree zero.

**Proof.** Evaluate the compact quotient decomposition at its opposite summand and apply exterior functoriality. Apply the inverse of the existing determinant untwisting to its proved scalar-evaluation formula. The existing relative coefficient-map representative formula and compact duality projection formula give the averaged contraction. The established cycle-map inclusion identity gives the assertion on cycles, and linearity gives the finite-sum formula. Transport determinant contraction along the established equality of the actual relative dimension with twice the middle degree, and apply the corrected opposite-first volume pairing. $\square$

The normalized derived Hermitian pairing on the actual bottom-layer image and its passage to the selected irreducible constituent remain unproved. The averaging in the proved formulas has not been removed.


**Theorem (transfer of the actual normalized average).** The original nilradical inclusion in the actual relative quotient and the original inducing-generator map into the compact submodule defining the bottom layer are rational compact Levi homomorphisms. Tensor the latter with the original restricted contragredient, apply the prescribed coefficient morphism and inverse determinant untwisting, and apply the former on exterior powers. This gives a rational homomorphism on absolute chains. On an exterior tensor it has exactly the original inducing-generator coefficient and the inverse image of one under the prescribed determinant coordinate.

The normalized algebraic average commutes with this actual homomorphism. Consequently the complete averaged finite sum in the existing coefficient-duality cocycle is precisely the image of the averaged original nilradical coefficient sum. Neither individual closedness nor positivity is required.

**Proof.** Compose the actual rational subcomodule inclusion, compact-parabolic inclusion and relative quotient. Compose the established rational inducing-generator map with the exact compact-submodule realization already chosen in the existing bottom-layer definition. Tensor with the identity on the underlying restricted contragredient and apply the existing inverse determinant untwisting. The established exterior-chain comodule homomorphism gives the resulting rational map. Its pure-tensor formula follows from the existing inducing-generator and inverse-untwisting formulas. Apply naturality of normalized algebraic averaging and linearity on finite sums. $\square$


**Definition.** For a finite compact type, the source coefficient evaluation is the original Levi Hermitian form tensored with the corrected opposite determinant pairing and evaluated against the original finite contragredient. The target scalar evaluation is the actual restricted opposite-induced Hermitian functional, evaluated on the original inducing generator after corrected determinant contraction on the actual conjugated nilradical arguments.

**Theorem (normalized averaged coefficient pairing).** Choose the established algebraic opposite-induced invariant Hermitian form with its proved inducing-generator normalization. For every finite compact type and every scalar coordinate on the opposite determinant line, the target scalar evaluation on the normalized average of the actual absolute coefficient transfer equals the source coefficient evaluation on the normalized average of the original nilradical coefficient chain. A single opposite-induced form works for all these choices. The Levi form may be indefinite, and no nondegeneracy hypothesis is imposed.

**Proof.** Both unaveraged scalar evaluations are linear in the original coefficient chain. On exterior tensors, use the actual transfer formula, the established identification of conjugated arguments, the corrected opposite-first contraction in the true relative dimension, finite contragredient evaluation and the proved inducing-generator normalization. Tensor extensionality gives equality on every chain. Naturality transfers the complete normalized algebraic average to the original coefficient space. Finally choose the opposite-induced form once by its established generator-normalization theorem, before quantifying over compact types or determinant coordinates. $\square$

The coefficient identity is now inserted into the actual reciprocal Ext representative and evaluated on total finite standard nilradical-generator cycles below. Identification with the actual right bottom-layer image and its selected-constituent signature comparison remain unproved.

**Theorem (the actual complementary coefficient cocycle).** Fix an inducing invariant Hermitian form and the corrected opposite determinant coordinate. Let a nilradical cycle be represented by a finite sum of absolute exterior tensors with the original inducing and contragredient coefficients. Apply the actual bottom-layer nilradical chain map, the actual dual morphism of the normalized opposite-induced Hermitian form, and the established complementary duality cycle map. Evaluation of the resulting cocycle on the actual conjugated nilradical arguments equals the original Levi coefficient evaluation on the normalized algebraic average of the original finite sum. A single opposite-induced Hermitian form gives this equality for every finite compact type and every determinant coordinate. Only the total representative is required to be a cycle; the inducing form may be indefinite, and the assertion includes degree zero.

**Proof.** Apply the established coefficient-duality cycle formula to the original cycle and its finite representative. The actual absolute coefficient transfer carries the original finite sum to precisely the finite sum in that formula. Apply the proved normalized averaged coefficient pairing. The common choice of opposite-induced form follows from its established simultaneous generator normalization. $\square$

The actual right bottom-layer image in the selected irreducible constituent and its simultaneous signature comparison remain unproved.


The actual complementary coefficient-cocycle theorem above is now incorporated into the principal imported module CompactBottomLayerCocyclePairing. All three declarations have only propext, Classical.choice and Quot.sound. The simultaneous signature comparison on the actual right bottom-layer image in the selected irreducible constituent remains unproved.


**Theorem (the reciprocal Ext pairing on finite standard cycles).** Fix the corrected opposite determinant coordinate and its prescribed compact middle comparison. Choose the original opposite-induced invariant Hermitian form with its simultaneous complementary coefficient-cocycle normalization. For every finite compact type and every prescribed nilradical cycle representing the original bottom-layer multiplicity class, the reciprocal Ext class of the actual induced pairing has a standard relative cocycle representative. Its values on the original nilradical exterior generators and original inducing vectors are the complex conjugates of the averaged Levi coefficient evaluations. The reciprocal class is the class of this cocycle multiplied by the established degree unit.

For every total finite standard Bernstein cycle composed of these generators with arbitrary compact Hecke coefficients, the induced pairing equals the sum of the averaged Levi coefficient evaluations on the conjugate antipode-transformed compact arguments, multiplied by that same degree unit. Individual summands need not be cycles. One original opposite-induced form works for every determinant coordinate, and for each fixed coordinate one prescribed compact comparison works for all finite compact types. Neither positivity nor nondegeneracy is assumed.

**Proof.** The established bottom-layer chain comparison identifies the original nilradical class with its actual Bernstein relative-homology class. Apply the prescribed coefficient-cycle reciprocal Ext theorem to this class and to the actual dual morphism of the normalized opposite-induced form. Functoriality of cycle maps and the proved complementary coefficient-cocycle identity give the generator formula. Apply the existing inverse Hermitian Ext evaluation to the total finite standard cycle. The two complex conjugations cancel term by term. The proved compatibility with the integer degree unit gives the asserted pairing formula. The simultaneous existence follows by choosing the original Hermitian form first and then the unique determinant-normalized compact comparison before quantifying over finite compact types. $\square$

Identification of these finite standard cycles with the actual right bottom-layer image in the selected constituent, and the simultaneous signature comparison there, remain unproved.


**Definition.** Compose the original compact tensor-Hom comparison, the original Bernstein tensor-coinvariant transfer, the augmented reassociation of the standard relative resolutions, and the inverse compact relative coinvariant chain comparison. The resulting chain isomorphism identifies the standard Bernstein complex evaluated covariantly at a finite compact module with the original relative complex with contragredient coefficients. Its inverse, followed by the exact functor comparison on cycles, defines the standard equivariant lift of a relative cycle.

**Theorem (the prescribed standard cycle).** For every algebraic inducing coefficient, every finite compact module and every relative cycle, this lift has exactly the inverse chain representative just defined. Its standard homology class corresponds to the original inverse Bernstein multiplicity class. Consequently, if the prescribed relative cycle represents a specified multiplicity morphism, the constructed equivariant cycle is a lift of that same morphism.

On an original exterior coefficient tensor, the inverse chain comparison is the original compact averaging comparison applied after inverse Bernstein tensor-coinvariant transfer to the original relative inducing generator, retaining the coefficient and restricted contragredient in their original order. These assertions hold in every degree and require no positivity.

**Proof.** The existing augmented tensor reassociation and compact relative coinvariant chain comparison are isomorphisms. Compose their actual maps with the original two compact multiplicity comparisons. The established homology comparison for the tensored standard resolution identifies the homology action with the original Bernstein multiplicity isomorphism. Naturality of the cycle inclusion and homology projection gives the inverse-cycle formula and its class. Injectivity of the original multiplicity isomorphism identifies a prescribed morphism. The established reassociation formula on exterior tensors, followed by inversion of these same maps, gives the last assertion. $\square$


**Theorem (finite-target evaluation of the original incoming comparison).** Let the compact source and target modules be finite dimensional. Let $p$ be a morphism from ordinary Bernstein induction of an algebraic coefficient module to the compact target. Let $b$ be the original inducing-coefficient morphism corresponding to $p$ under ordinary finite-target Bernstein reciprocity. Let the finite counit be the morphism corresponding to the identity of the restricted compact target.

For every original tensor-coinvariant coefficient, postcomposition of its incoming compact comparison with $p$ equals the incoming compact comparison of its image under $b$, followed by this finite counit. The incoming comparison is precisely inverse Bernstein tensor-coinvariant transfer followed by the original normalized compact averaging comparison.

**Proof.** Naturality of this original composite comparison gives its compatibility with $b$. Ordinary finite-target Bernstein reciprocity identifies $p$ with the Bernstein image of $b$ followed by the finite counit. Substitute this identity into the naturality equality. $\square$

This is a direct evaluation identity for the original averaged expression. Its further scalar evaluation and the selected-constituent signature comparison remain unproved.


**Theorem (the actual bottom-layer standard lift).** Apply the preceding construction to the actual compact coefficient used in the bottom-layer map and to the actual nilradical chain image. A prescribed nilradical cycle representing the original bottom-layer multiplicity morphism determines an equivariant cycle in the standard Bernstein complex representing that same morphism. Its term is the inverse actual compact chain comparison of the original nilradical chain image.

For every complete finite nilradical coefficient representative, the entire equivariant standard term is the corresponding finite sum of original compact averaging comparisons after inverse Bernstein tensor-coinvariant transfer. Each summand retains the original nilradical exterior inclusion, original inducing generator and original finite contragredient coefficient. Only the total representative is assumed closed. The construction uses exactly the compact realization already chosen in the original bottom-layer definition.

**Proof.** The established nilradical chain comparison identifies the original multiplicity class with its actual Bernstein relative-homology class. Resolution independence permits use of the standard relative resolution. Apply the preceding inverse-cycle construction and its exact class identity. The proved nilradical chain formula, linearity on the complete finite representative and the inverse projection formula give the term assertion. $\square$

The subsequent finite compact Hecke generator expansion, or an equivalent direct evaluation of this original averaged expression, remains to be established. Passage to the actual right bottom-layer image in the selected irreducible constituent and the simultaneous signature comparison remain unproved.


**Theorem (the original finite-counit coefficient formula).** Let $R$ denote compact restriction and let $\mathcal B$ denote the existing ordinary Bernstein induction. Let $T$ and $Y$ be finite-dimensional compact pair modules. Write $d:R(T^*)\simeq(RT)^*$ for the established contragredient restriction isomorphism. Let $\tau_X$ be the existing Bernstein tensor-coinvariant transfer, and let $c_V$ be the existing normalized compact multiplicity isomorphism from the coinvariants of $V\otimes T^*$ to $\operatorname{Hom}(T,V)$. Set $E_X=c_{\mathcal B X}\circ\tau_X^{-1}$.

Let $p:\mathcal B X\to Y$, and let $b:X\to RY$ be its image under the original ordinary finite-target Bernstein reciprocity. For every $x\in X$ and every $\varphi\in(RT)^*$,
$$
p\circ E_X([x\otimes\varphi])
 =c_Y([b(x)\otimes d^{-1}\varphi]).
$$
Under the usual tensor-to-Hom identification, the right-hand side is the original normalized full-compact algebraic average of $b(x)\otimes d^{-1}\varphi$. The inducing module $X$ is arbitrary. No Hermitian form, positivity, nondegeneracy or irreducibility is assumed.

**Proof.** The inverse tensor-coinvariant adjunction commutes with restriction on the original quotient tensors. This follows from the underlying identity on trivial tensor coefficients, tensor evaluation, bidual evaluation and the inverse identity of the actual contragredient restriction isomorphism. The defining reciprocity identity for $\tau$, naturality of the tensor-coinvariant adjunction and ordinary Bernstein reciprocity show that $\tau_{RY}^{-1}$ followed by the tensor-coinvariant image of the finite counit is the transpose of the restricted adjunction unit. The restriction identity evaluates this transpose on the displayed quotient tensor as $[y\otimes d^{-1}\varphi]$. Naturality of $c$ gives the asserted formula for the finite counit. Factor $p$ through that same counit using the original ordinary reciprocity map $b$. Naturality of $E$ gives the formula for $p$. Finally apply the established normalized averaging formula for $c_Y$. $\square$

This computes the original coefficient expression. Its application to the actual derived Hermitian transpose and the actual right bottom-layer image in the selected constituent remains to be proved.


**Theorem (ordinary reciprocity of the actual Hermitian transpose).** Suppose that the compact restriction and the conjugations of the two algebraic pairs are compatible. Write $\mathcal B$ for the original Bernstein induction, $\mathcal H_P$ and $\mathcal H_Q$ for the rational Hermitian duals, and $\delta$ for the original Hermitian induction comparison. Let $U$ be finite dimensional, let $X$ be an arbitrary inducing module, and let $f:U\to\mathcal H_P(\mathcal B X)$. Let $g:RU\to\mathcal H_QX$ correspond to $\delta\circ f$ under the original restriction--Zuckerman adjunction.

Define the Hermitian transpose $f^\dagger:\mathcal B X\to\mathcal H_PU$ by
$$
(f^\dagger(y))(v)=\overline{(f(v))(y)}.
$$
The rational Hermitian dual $\mathcal H_PU$ is finite dimensional. Let $b:X\to R(\mathcal H_PU)$ be the original ordinary finite-target Bernstein reciprocity image of $f^\dagger$. Then, for every $x\in X$ and $v\in U$,
$$
(b(x))(v)=\overline{(g(v))(x)}.
$$
The evaluations in this formula are the original rational Hermitian evaluations.

**Proof.** The canonical conjugate-semilinear isomorphism preserves finite generation, and the established finite-dimensional rational-dual equivalence identifies the rational Hermitian dual with the ordinary dual of the conjugate module. This proves finite dimensionality.

Choose one sufficiently large compact idempotent fixing both the reciprocity vector $b(x)$ and the conjugate argument $v$. Evaluate ordinary Bernstein reciprocity on its original inducing generator. The established compact-generator formula for $\delta$ identifies the resulting value of $f$ with $g(v)(x)$. Hermitian transposition gives the asserted complex conjugate. No scalar normalization is changed. $\square$

**Corollary.** Suppose that $q:U\to\Gamma(\mathcal H_QX)$ and that the original restriction--Zuckerman counit applied to $q$ is the Hermitian transpose of a prescribed coefficient morphism $\theta:X\to\mathcal H_Q(RU)$. Form $f=\delta^{-1}\circ q$ and let $b$ be the original ordinary reciprocity image of $f^\dagger$. Then
$$
(b(x))(v)=(\theta(x))(v)
$$
for every $x\in X$ and $v\in U$.

**Proof.** The preceding theorem and the prescribed counit identity give two successive complex conjugations of the original coefficient evaluation. These cancel. $\square$

The established inverse Ext cocycle theorem supplies exactly this counit identity for the actual reciprocal representative. Together with the original finite-counit coefficient formula, the corollary identifies its original coefficient functional without a new scalar. The pairing on the actual right bottom-layer image in the selected constituent remains unproved.


**Definition.** Fix the original inverse Ext cocycle representative $\beta$, the original Hermitian induction comparison $\eta$ and the original restriction--Zuckerman adjunction. Compose $\beta$ with its cycle inclusion and then with $\eta^{-1}$, obtaining $\Phi_\beta$. Let $p_\beta$ be the actual Hermitian transpose of $\Phi_\beta$. For finite-dimensional compact $U$, its rational Hermitian dual is finite dimensional, so the original ordinary finite-target Bernstein reciprocity applies to $p_\beta$. Denote its coefficient morphism by $b_\beta$.

**Theorem (the actual inverse Ext representative).** Suppose that $\beta$ has the original prescribed derived class and the original counit identity of the inverse Ext cocycle theorem for a prescribed closed projective cocycle $\theta$. Then $b_\beta(x)$ evaluated at $u$ equals the original evaluation of $\theta(x)$ at $u$. For every closed standard cycle $z$, evaluation of the reciprocal Ext class on its original derived homology class equals
$$
\overline{(p_\beta(i z))(u)},
$$
where $i$ is the actual cycle inclusion.

For every complete finite incoming representative of an equivariant standard cycle, its evaluation is consequently the sum of the original full-compact averages of
$$
b_\beta(x_j)\otimes d^{-1}\varphi_j,
$$
followed by the usual tensor-to-Hom map and the displayed Hermitian evaluation. Here $d$ is the actual contragredient restriction isomorphism. Only the total representative is required to be closed.

**Proof.** The original counit identity and the established Hermitian mate theorem identify the ordinary coefficient without a scalar. The actual derived Hermitian comparison and naturality of the cycle inclusion give evaluation through $\Phi_\beta$. Hermitian transposition gives the displayed conjugate. Apply the original finite-counit averaging formula to each incoming coefficient and use additivity on the complete finite representative. $\square$

No positivity, nondegeneracy or irreducibility is assumed. The actual right bottom-layer image in the selected irreducible constituent and its simultaneous signature comparison remain unproved.


**Theorem (contraction and the original compact average).** Let $V$ be a finite-dimensional complex rational comodule over a commutative Hopf algebra whose algebraic points separate its coordinate functions. Equip $V^*$ with its actual contragredient coaction and $V\otimes V^*$ with the tensor coaction. Let $E$ be the original normalized compact averaging operator. Contraction $\operatorname{ev}(v\otimes\varphi)=\varphi(v)$ is a rational comodule morphism to the trivial line, and for every $w\in V\otimes V^*$,
$$
\operatorname{ev}(Ew)=\operatorname{ev}(w),\qquad
\operatorname{tr}\bigl(\operatorname{dualTensorHom}(\operatorname{comm}(Ew))\bigr)=\operatorname{ev}(w).
$$
Here $\operatorname{comm}$ interchanges the two tensor factors, and $\operatorname{dualTensorHom}(\varphi\otimes v)$ sends $u$ to $\varphi(u)v$.

**Proof.** At an algebraic point, contragredience and the inverse action identity preserve contraction. Separation by algebraic points gives rational equivariance. The existing naturality theorem for the original average and its identity on the trivial comodule give the first equality. Mathlib's trace-contraction theorem and tensor interchange give the second equality. $\square$

No positivity or irreducibility is assumed. This finite trace identity does not establish signatures on the actual right bottom-layer image in the selected constituent.


**Theorem (the actual bottom-layer sesquilinear pairing with both normalized averages).** Fix the original normalized opposite-induced Hermitian form, the prescribed middle compact comparison, and a finite compact module $T$. Let $f$ and $g$ be original bottom-layer multiplicity morphisms represented by complete nilradical cycles. Choose the reciprocal Ext cocycle supplied by the established normalized bottom-layer Ext theorem and its actual inverse Ext representative.

The ordinary finite-target coefficient of the Hermitian transpose of this representative evaluates exactly as the prescribed reciprocal cocycle. On the original nilradical inducing generators, this is the complex conjugate of the original normalized Levi coefficient pairing. The sesquilinear pairing defined by the actual derived Hermitian comparison, evaluated between $f(u)$ and $g(v)$, is the established real degree unit times the complete finite full-compact average of these same coefficients and the contragredient coefficients of the representative of $g$.

Both original compact averages remain explicit. The inducing vectors, exterior inclusions, determinant coordinate, original multiplicity morphisms and actual standard homology classes are unchanged. The inducing Hermitian form may be indefinite. Closedness is required only of each total nilradical representative.

**Proof.** Choose the actual reciprocal cocycle and its normalized generator evaluation from the established bottom-layer Ext theorem. Choose its actual inverse Ext representative, retaining both its derived class and its original counit identity. The preceding theorem identifies the ordinary coefficient. Use the actual standard lift of the second nilradical cycle and its complete coefficient formula. Its established homology identity identifies the resulting derived argument with $g(v)$. Apply the complete incoming evaluation formula and the proved compatibility with the same real degree unit. $\square$

The established existence theorem supplies ONE opposite-induced form before all determinant coordinates, and the prescribed comparison is fixed before ALL finite compact types. The subsequent comparison with the source Hermitian form after compact averaging, the actual right image in the selected irreducible constituent, and the single nonzero real scale for all shifts remain unproved.


**Theorem (the original finite compact normalization).** Let $T$ be a finite-dimensional irreducible algebraic pair module. Every pair endomorphism of $T$ is a complex scalar times the identity.

Suppose that the pair is full, meaning that its Lie inclusion from the compact tangent algebra is surjective, that algebraic points separate the coordinate algebra, and that the original normalized compact average is defined by the prescribed coalgebra decomposition. Put $d=\dim_{\mathbb C}T>0$. For $w\in T\otimes T^*$, let $\Phi([w])$ be its image under the ORIGINAL compact coinvariant-to-Hom equivalence, with its original contragredient and average. Then
$$
\Phi([w])=\frac{\operatorname{ev}(w)}{d}\,\operatorname{id}_T,
\qquad \operatorname{ev}(v\otimes\varphi)=\varphi(v).
$$

**Proof.** A complex endomorphism has an eigenvector. The pair kernel after subtracting the corresponding scalar is nonzero; irreducibility makes that kernel the whole module. Apply this scalar conclusion to the endomorphism given by the original compact multiplicity equivalence. Its established representative formula is the actual averaged endomorphism tensor. The verified contraction-trace identity computes its trace as $\operatorname{ev}(w)$. The trace of $a\operatorname{id}_T$ is $ad$, and $d\ne0$, which gives the displayed scalar. $\square$

No positivity of an inducing form is assumed. The selected-constituent signature comparison, its common real scale for all shifts, and External Theorem 2.3 remain unproved.


**Theorem (all exterior coefficients).** Fix the original top nilradical coefficient chain and the original normalized Levi coefficient pairing. The actual standard inducing coefficient on a decomposable exterior vector has precisely the prescribed nilradical generator arguments. If the actual projective cocycle has the established normalized generator evaluation on all decomposable exterior vectors, the same evaluation identity holds on EVERY exterior vector.

**Proof.** For a fixed inducing vector, the actual standard coefficient is linear in the exterior vector. After applying the original complex conjugation, the original Levi coefficient evaluation is also linear in that vector. The established generator identity identifies the two linear maps on decomposable vectors. Apply Mathlib's exterior-power universal property. $\square$

The coefficient chain, including its original normalized average when present, is unchanged. No positivity or nondegeneracy of the inducing form is assumed. The selected-constituent signatures remain unproved.


**Theorem (the actual finite Hermitian dual map).** Let $T$ be a finite-dimensional algebraic pair module whose coordinate algebra has separating algebraic points. Its rational Hermitian dual $\mathcal H T$ has the same complex dimension. For every nondegenerate invariant Hermitian form $H$, its ACTUAL dual morphism
$$
j_H:T\longrightarrow\mathcal H T,\qquad (j_Hx)(v)=H(v,x),
$$
is a pair isomorphism. Its actual inverse satisfies
$$
H(v,j_H^{-1}\ell)=\ell(v)
\quad(\ell\in\mathcal H T,\ v\in T).
$$

**Proof.** Conjugate-semilinear equivalence preserves dimension, and the established finite rational-dual equivalence identifies the restricted dual with the ordinary finite dual. Nondegeneracy makes the actual dual morphism injective; equal finite dimensions make it surjective. Apply the existing isomorphism construction for a bijective pair morphism. Its inverse identity and the original dual-morphism evaluation give the displayed normalization. $\square$

No positivity is assumed. This is the isomorphism induced by the original form, and it establishes no signature assertion for a selected cohomologically induced constituent.


**Theorem (the actual Hermitian compact average).** Let $T$ be an irreducible finite-dimensional module for a full compact algebraic pair, and let $H$ be a nondegenerate invariant Hermitian form. Let $j_H:T\to\mathcal H T$ be its ACTUAL dual isomorphism and put $d=\dim_{\mathbb C}T>0$. For $w\in\mathcal H T\otimes T^*$, let $Ew$ be its ORIGINAL normalized compact average, and let
$$
L_w=\operatorname{dualTensorHom}(\operatorname{comm}(Ew)):T\longrightarrow\mathcal H T.
$$
Here $\operatorname{comm}$ interchanges tensor factors, and $\operatorname{ev}(x\otimes\varphi)=\varphi(x)$. Then
$$
(L_wv)(u)=
\frac{\operatorname{ev}((j_H^{-1}\otimes 1)w)}{d}\,H(u,v)
\qquad(u,v\in T).
$$

**Proof.** Naturality of the ORIGINAL compact multiplicity equivalence with the actual inverse $j_H^{-1}$ gives its endomorphism-valued average on $(j_H^{-1}\otimes1)w$. Apply the proved finite compact normalization. Compose with $j_H$ and use its original invariant-form evaluation. $\square$

The inducing form need not be positive. The actual right bottom-layer image in the selected constituent and its one common nonzero real scale for all shifts remain unproved.


**Theorem (the actual averaged Levi coefficient map).** Let $T$ be the prescribed finite compact type and put $U=\Lambda^s\overline{\mathfrak n}\otimes Z_{\mathrm{norm}}$, with its original rational compact Levi action and original coefficient Hermitian form $b_U$. For every coefficient chain $q\in\Lambda^s\overline{\mathfrak n}\otimes(Z_{\mathrm{norm}}\otimes T^*)$, let $F_q:T|_{K\cap L}\to U$ be the rational equivariant map obtained from the ORIGINAL normalized Levi average, tensor reassociation and the established finite-dual coinvariant-to-Hom equivalence. For every $a\in U$ and $t\in T$, the ORIGINAL coefficient evaluation satisfies
$$
\operatorname{CoeffEval}(a,t,E_Lq)=b_U(a,F_q(t)),
$$
where $E_L$ is the original normalized Levi average.

**Proof.** Reassociation is a rational comodule morphism, so it commutes with the original normalized average. The existing finite-dual coinvariant-to-Hom theorem computes $F_q$ as evaluation of that averaged tensor. On each pure coefficient tensor, the original coefficient evaluation and the displayed form evaluation both equal the same dual scalar times the original coefficient form. Linearity proves the identity on every chain. $\square$

No positivity or nondegeneracy assumption is imposed on the inducing form. Identification with the actual nilradical-coinvariant Levi multiplicity map, and signatures in the selected RIGHT constituent with one common real scale, remain unproved.


**Theorem (the actual bottom-layer contraction formula).** Fix the original normalized middle compact comparison and opposite-induced form. Let $T$ be an irreducible finite compact type, let $b_T$ be a nondegenerate invariant Hermitian reference form, let $j_T:T\to\mathcal H T$ be its ACTUAL dual isomorphism, and put $d=\dim_{\mathbb C}T>0$. Fix an original bottom-layer multiplicity morphism $f$ and its complete nilradical representative. The original normalized Ext theorem supplies the reciprocal cocycle and its actual inverse representative $\beta$.

For a second original multiplicity morphism $g$ represented by the complete sum $\sum_i\omega_i\otimes z_i\otimes\eta_i$, let $x_i$ be the ACTUAL standard inducing coefficient of $\omega_i\otimes z_i$, let $\varphi_i$ be the image of $\eta_i$ under the ACTUAL inverse contragredient restriction isomorphism, and let $c_\beta$ be the original ordinary reciprocity coefficient of the actual Hermitian transpose. Define
$$
r_i=\varphi_i\bigl(j_T^{-1}(c_\beta(x_i))\bigr).
$$
The original derived sesquilinear pairing satisfies
$$
\mathcal B_E(f(u),g(v))
=\epsilon_s\,\frac{\sum_i\overline{r_i}}{d}\,b_T(v,u),
$$
where $\epsilon_s$ is the established real cohomological degree unit. The reciprocal Ext class is unchanged. Its original normalized Levi coefficient evaluation holds on ALL exterior vectors and retains the original Levi average of the first representative.

**Proof.** Apply the verified exterior extension to the original cocycle generator identity. Apply the exact Hermitian compact-average theorem to each original rank-one coefficient tensor in the already proved incoming pairing. The actual inverse reference-form map gives $r_i$. Conjugate the scalar equality, use Hermitian symmetry of $b_T$ and reality of the integer dimension, and sum. The original real degree unit remains outside the sum. $\square$

Only each TOTAL representative is required to be closed, and the inducing form may be indefinite. This calculation still requires the original Levi multiplicity comparison and passage to the ACTUAL RIGHT-map image in the SELECTED constituent before any simultaneous signature or unitarity conclusion.


**Theorem (the actual Levi adjoint identity).** Fix the actual incoming reciprocity coefficient $c_\beta$ and its prescribed reciprocal cocycle. Let $q$ be the original coefficient representative, and let $F_q:T|_{K\cap L}\to U$ be its ORIGINAL normalized Levi coefficient map, where $U$ is the actual determinant-twisted normalized inducing coefficient. Suppose that the coefficient and cocycle satisfy the already established incoming coefficient equality and normalized generator evaluation. Let $b_T$ be the given nondegenerate invariant Hermitian reference form, let $j_T$ be its ACTUAL Hermitian dual isomorphism, and let $b_U$ be the ORIGINAL coefficient form. On every actual standard inducing coefficient $\operatorname{Gen}(\omega,z)$,
$$
b_T\bigl(t,j_T^{-1}c_\beta(\operatorname{Gen}(\omega,z))\bigr)
=b_U\bigl(F_q(t),\omega\otimes z\bigr).
$$

**Proof.** The proved inverse-form evaluation converts the left side into the actual Hermitian-dual coefficient evaluation. The incoming coefficient identity and the established all-exterior cocycle identity identify this with the complex conjugate of the original normalized Levi coefficient pairing. Apply the proved averaged coefficient-form identity, followed by Hermitian symmetry of the original determinant-twisted inducing form. $\square$

The two coefficient identities are supplied by the previously proved normalized incoming pairing; they are not signature assumptions. The same actual reciprocal representative is retained. No positivity of the inducing form, freely chosen isometry, selected constituent or signature conclusion is assumed. The actual nilradical-coinvariant multiplicity identification and selected RIGHT-constituent assertions remain unproved.


**Definition and theorem (the actual linear incoming coefficient).** On the actual determinant tensor $U=\Lambda^s\overline{\mathfrak n}\otimes Z_{\mathrm{norm}}$, compose the ORIGINAL exterior inclusions and quotient map with the existing linear enveloping-induction generator, and tensor with the ORIGINAL inducing coefficient map. This gives a linear map $G:U\to J_s$ into the actual standard-resolution coefficient. For every $\omega$ and $z$,
$$
G(\omega\otimes z)=\operatorname{Gen}(\omega,z),
$$
where the right side is precisely the standard coefficient already used in the normalized incoming pairing.

**Proof.** The construction is the tensor product of the two established linear maps. Their pure-tensor formula is the defining formula for the original coefficient. $\square$

The standard resolution, normalized Levi coefficient, original generator and determinant line are unchanged. No positivity or signature assumption is introduced.


**Theorem (rationality of the adjoint).** Let $V,W$ be rational modules over a commutative complex Hopf algebra whose algebraic points separate its coordinate functions, and fix its original coordinate conjugation. Let $H$ on $V$ and $K$ on $W$ be sesquilinear forms invariant under conjugate pairs of algebraic points. Suppose that $H$ is right-separating, meaning that $H(v,x)=0$ for every $v$ implies $x=0$. Let $F:V\to W$ be a rational equivariant map. Every complex linear map $A:W\to V$ satisfying
$$
H(v,Aw)=K(Fv,w)\qquad(v\in V,\ w\in W)
$$
is rational equivariant.

**Proof.** Invariance moves an algebraic point in the second argument of each form to the inverse conjugate point in the first argument. Equivariance of $F$ and the displayed identity then show that $H(v,A(pw))=H(v,pAw)$ for all $v$. Right separation of $H$ gives $A(pw)=pAw$. The existing separation-by-algebraic-points theorem gives rational colinearity. $\square$

The form $K$ may be degenerate or indefinite. No finite-dimensionality, analytic averaging, or signature assertion is assumed.


**Theorem (the original form under compact restriction).** Fix an actual compact restriction of algebraic pairs and the prescribed coordinate conjugations on both pairs. Suppose that the coordinate morphism commutes with those conjugations. Every original invariant Hermitian form remains invariant under conjugate pairs of points of the restricted compact group, on the SAME underlying vector space and with the SAME form.

**Proof.** Evaluate the two restricted actions by the existing point-pullback identity. Compatibility of coordinate conjugations identifies the pulled-back conjugate point with the conjugate of the pulled-back point. Apply the original compact invariance identity. $\square$

No change of form, scalar normalization, nondegeneracy assumption or positivity assumption is made.


**Theorem (the original multiplicity trace).** Let $T$ be a finite-dimensional rational module and $U$ any rational module over the same complex coordinate Hopf algebra with separating algebraic points and the prescribed normalized averaging operator. For every rational equivariant map $A:U\to T$ and every original tensor $x\in U\otimes T^*$, let $F_x:T\to U$ be the ORIGINAL normalized finite-dual coinvariant-to-Hom map. Then
$$
\operatorname{tr}(A\circ F_x)
=\operatorname{ev}\bigl((A\otimes 1)x\bigr),
$$
where $\operatorname{ev}(t\otimes\varphi)=\varphi(t)$.

**Proof.** Tensor naturality of the ORIGINAL normalized average gives $(A\otimes1)E_Ux=E_T((A\otimes1)x)$. Naturality of ordinary dual-tensor evaluation identifies the endomorphism $A\circ F_x$ with the endomorphism represented by that averaged tensor. The established contraction-trace identity gives the displayed equality. $\square$

No irreducibility or Hermitian positivity assumption is imposed. The actual selected RIGHT constituent and simultaneous signature comparison remain unproved.


**Theorem (the actual rational incoming adjoint).** Fix the actual reciprocal Ext representative $\beta$, its cocycle and the normalized coefficient identities supplied by the established incoming pairing. Let $G:U\to J_s$ be the ACTUAL linear standard generator, $c_\beta$ the ACTUAL reciprocity coefficient and $j_T:T\to\mathcal H T$ the Hermitian dual isomorphism of the original nondegenerate reference form $b_T$. Define
$$
A_\beta=j_T^{-1}\circ c_\beta\circ G:U\longrightarrow T.
$$
For every $a\in U$ and $t\in T$, the ORIGINAL normalized Levi coefficient map $F_q$ and ORIGINAL determinant-twisted inducing form $b_U$ satisfy
$$
b_T(t,A_\beta a)=b_U(F_qt,a).
$$
The map $A_\beta$ is a rational compact Levi morphism, with precisely this underlying linear map.

**Proof.** On pure coefficient tensors the operator equals the already established actual reciprocity coefficient followed by the ACTUAL inverse reference-form isomorphism. Tensor linearity extends the proved Levi adjoint identity to every coefficient vector. The original reference form remains invariant along the ACTUAL compact restriction, by compatibility of the prescribed coordinate conjugations. The original inducing coefficient form is already invariant. The proved rational adjoint theorem now gives colinearity. $\square$

The inducing form may be degenerate or indefinite, and the finite type need not be assumed irreducible for this identity. The coefficient hypotheses are existing normalization identities, not signature assumptions. Identification with the nilradical-coinvariant Levi multiplicity map and the selected RIGHT-constituent assertions remain unproved.


**Theorem (the actual incoming multiplicity trace).** Retain the original normalized incoming cocycle, its actual inverse representative $\beta$, and the ACTUAL rational adjoint $A_\beta$ for the first representative $q$. For every second original coefficient chain $q'$, the ORIGINAL normalized Levi map $F_{q'}$ satisfies
$$
\operatorname{tr}(A_\beta F_{q'})
=\operatorname{ev}\bigl((A_\beta\otimes1)\operatorname{assoc}^{-1}(q')\bigr).
$$
If $q'=\sum_i\omega_i\otimes(z_i\otimes\eta_i)$, put $\varphi_i=d_T^{-1}\eta_i$, where $d_T$ is the ACTUAL contragredient restriction isomorphism. Then
$$
\operatorname{tr}(A_\beta F_{q'})
=\sum_i\varphi_i\bigl(j_T^{-1}c_\beta(\operatorname{Gen}(\omega_i,z_i))\bigr).
$$

**Proof.** Apply the proved original rational multiplicity trace identity to the ACTUAL adjoint morphism and the ACTUAL reassociated coefficient chain. Linearity computes contraction on the complete finite sum. The actual incoming generator formula and the actual inverse contragredient restriction identify each summand with the displayed original reciprocal coefficient. $\square$

The normalized Levi average is unchanged; no positivity or individual-summand cycle assumption is imposed. This still requires agreement with the original nilradical-coinvariant multiplicity correspondence and passage to the selected RIGHT constituent before any simultaneous signature conclusion.


**Theorem (precomposition of the original multiplicity map).** Let $V,W$ be finite-dimensional rational modules and let $U$ be any rational module over the prescribed complex coordinate Hopf algebra. Let $p:V\to W$ be a rational morphism and $x\in U\otimes W^*$. If $F_x:W\to U$ denotes the ORIGINAL normalized finite-dual multiplicity map, then
$$
F_{(1\otimes p^*)x}=F_x\circ p.
$$

**Proof.** The transpose $p^*$ is rational equivariant, so $1\otimes p^*$ commutes with the prescribed normalized average. Ordinary dual-tensor evaluation changes by precomposition with $p$. Apply the established formula for the ORIGINAL finite-dual coinvariant-to-Hom equivalence. $\square$

This statement applies to the actual nilradical quotient. It does not assert survival in the selected RIGHT constituent or any signature comparison.


**Theorem (the actual normalized bottom-layer multiplicity pairing).** Fix the ORIGINAL normalized middle compact comparison and incoming pairing, an irreducible finite compact type $T$, and its given nondegenerate invariant Hermitian reference form $b_T$. Let $f$ be a prescribed bottom-layer multiplicity morphism with a COMPLETE original nilradical representative. The existing normalized reciprocity theorem supplies the SAME reciprocal Ext cocycle and ACTUAL inverse representative $\beta$, retaining its original coefficient equalities and all-exterior normalized generator values.

Let $A_\beta$ be its ACTUAL rational incoming adjoint. For every second bottom-layer multiplicity morphism $g$, with complete original representative $q_g$, let $F_{q_g}$ be the ORIGINAL normalized Levi coefficient map. Put $d=\dim_{\mathbb C}T>0$. The actual derived pairing satisfies
$$
\mathcal B_E(f(u),g(v))
=\epsilon_s\,\frac{\overline{\operatorname{tr}(A_\beta F_{q_g})}}{d}\,b_T(v,u),
$$
where $\epsilon_s$ is the ORIGINAL real cohomological degree unit. The comparison, reciprocal Ext class, representative $\beta$, original coefficient identities and all normalized averages are retained.

**Proof.** Apply the already proved actual contraction formula and retain its reciprocal representatives. The original coefficient identities give the proved full adjoint identity, so the ACTUAL incoming operator is rational equivariant. Apply its proved complete-sum trace formula to the second ORIGINAL representative. Conjugation commutes with the finite sum, and the original real degree unit remains outside the sum. $\square$

Only the TOTAL representatives are required to be cycles. No positivity or nondegeneracy of the inducing form is assumed. The original nilradical-coinvariant Levi multiplicity identification, the selected RIGHT constituent, the common nonzero real scale for all shifts, and the remaining assertions of External Theorem 2.3 are still unproved.


**Theorem (evaluation of the actual quotient dual).** Let $p_T:T\to T_{\overline{\mathfrak n}_c}$ be the actual compact opposite nilradical quotient of the prescribed finite compact type. The already defined equivalence
$$
j:T_{\overline{\mathfrak n}_c}^*\longrightarrow
  (T^*|_{\overline{\mathfrak q}_c})^{\overline{\mathfrak n}_c}
$$
satisfies $j(\varphi)(t)=\varphi(p_Tt)$ for every $\varphi$ and $t$.

**Proof.** The finite-dual invariant equivalence is the transpose of the actual quotient by definition. The prescribed restriction--contragredient isomorphism has identity forward map. Its inverse identity therefore shows that its actual inverse has the same underlying functional values. The established equivalence is precisely this composite. $\square$

This identity concerns the prescribed maps. Passage from complete top homology representatives to the selected RIGHT constituent remains unproved.


**Theorem (the actual nilradical quotient in the Levi coefficient).** Let $T$ be the prescribed finite compact type, let $\overline{\mathfrak n}_c$ be the actual compact opposite nilradical, and let $p_T:T\to T_{\overline{\mathfrak n}_c}$ be its ACTUAL Lie coinvariant quotient. Put $U=\Lambda^s\overline{\mathfrak n}_c\otimes Z_{\mathrm{norm}}$. For every original determinant tensor representative
$$
q\in\Lambda^s\overline{\mathfrak n}_c\otimes
  (Z_{\mathrm{norm}}\otimes T_{\overline{\mathfrak n}_c}^*),
$$
let $q_T=(1\otimes(1\otimes p_T^*))q$. The ORIGINAL normalized coefficient map satisfies
$$
F_{q_T}=\Phi([q])\circ p_T,
$$
where $\Phi$ is the already defined determinant-tensor compact-coinvariant-to-Levi-Hom equivalence.

**Proof.** The actual quotient is rational equivariant. Apply the proved precomposition identity to its transpose and the reassociated tensor $q$. Tensor associativity identifies the left side with the ORIGINAL averaged coefficient; the definition of the established Levi Hom equivalence identifies the right side. $\square$

Identification of arbitrary original top homology classes with these actual quotient representatives, and passage to the selected RIGHT constituent, remain to be proved.


**Theorem (complete representatives of the original top homology).** Let $\mathfrak n$ be a finite-dimensional complex Lie algebra with $\operatorname{tr}(\operatorname{ad}x)=0$ for every $x$, and let $U$ be a Lie module. Suppose that the prescribed rational compact actions preserve the bracket and the coefficient action and admit the given normalized averaging operator. Write $m=\dim\mathfrak n$, $U^{\mathfrak n}=\{u:\rho(x)u=0\text{ for every }x\}$, and let $K_\bullet$ be the original exterior chain complex followed by rational compact coinvariants. Let
$$
E:(\Lambda^m\mathfrak n\otimes U^{\mathfrak n})_{\mathrm{compact}}
   \xrightarrow{\sim} H_m(K_\bullet)
$$
be the ALREADY DEFINED top-homology isomorphism. For every complete invariant tensor $q$, there is a cycle $\xi$ with $E([q])=\pi\xi$ and $i\xi=[(1\otimes\mathrm{incl})q]$. Conversely, every cycle $\xi$ has a complete representative $q$ satisfying BOTH $E^{-1}(\pi\xi)=[q]$ and $i\xi=[(1\otimes\mathrm{incl})q]$. These assertions include $m=0$.

**Proof.** Retain the actual top-cycle equivalence, the original equivalence between compact coinvariants of a kernel and the kernel on compact coinvariants, and mathlib's concrete-kernel description of abstract cycles. Naturality of the homology projection identifies the resulting class with the ORIGINAL isomorphism $E$. The inclusion identities retain the full coefficient tensor. Above degree $m$ the exterior chain term vanishes, so the top homology projection is an isomorphism. Its injectivity gives the inverse assertion for every complete cycle. $\square$

The prescribed top-homology map is unchanged. This does not prove passage to the selected RIGHT constituent or a signature assertion.


**Theorem (actual compact opposite nilradical representatives).** For every actual compact opposite-parabolic coefficient module $Y$, every complete cycle in the compact opposite nilradical complex in the induction degree has a determinant tensor with actual nilradical-invariant coefficients. Its compact coinvariant class is EXACTLY the image under the already defined inverse top-homology isomorphism, and its included coefficient class is EXACTLY the original cycle coefficient.

**Proof.** Unfold the actual top-homology isomorphism and apply the proved inverse representative theorem. All rational actions, bracket and coefficient identities, trace-zero identity and dimension equality are the ORIGINAL arguments already used in that isomorphism. No Lie-theoretic structure is reproved. $\square$

This theorem concerns complete cycles. The remaining Levi multiplicity and selected RIGHT-constituent signature identifications remain unproved.


**Theorem (the original top-type coefficient correspondence).** Include the actual nilradical-invariant determinant coefficient into the original exterior coefficient by its canonical rational morphism. Compose the already defined compact type-dual correspondence and invariant tensor-factorization correspondence, followed by this ACTUAL inclusion on compact coinvariants. On every complete determinant tensor with dual nilradical-quotient coefficient, the composite equals the original coefficient projection of the tensor obtained by transposing the ACTUAL quotient $T\to T_{\overline{\mathfrak n}_c}$.

**Proof.** The established equivalences descend the prescribed coefficient maps to compact coinvariants. Their underlying composite on pure coefficient tensors is the actual contragredient-invariant identification. Its proved evaluation formula identifies it with the transpose of the ACTUAL quotient. Tensor linearity proves equality on complete representatives. $\square$

The original coefficient maps and projections are retained. Passage to the selected RIGHT constituent and the simultaneous signature assertion remain unproved.


**Theorem (the full original Levi coefficient correspondence).** Fix the prescribed finite compact type $T$ and normalized inducing coefficient $Z$. Let $\Phi$ be the ALREADY DEFINED compact bottom-layer multiplicity isomorphism onto compact Levi morphisms from the ACTUAL nilradical quotient $T_{\overline{\mathfrak n}_c}$ to $U=\Lambda^s\overline{\mathfrak n}_c\otimes Z_{\mathrm{norm}}$. Let $p_T:T\to T_{\overline{\mathfrak n}_c}$ be the ACTUAL quotient. Suppose that $f$ is an original compact bottom-layer multiplicity, $\xi$ is its prescribed nilradical homology representative, and $q$ is ANY complete coefficient tensor representing the coefficient of $\xi$. The ORIGINAL normalized averaged coefficient map satisfies
$$
F_q=\Phi(f)\circ p_T.
$$

**Proof.** The original averaged coefficient depends only on the original compact coinvariant class, by rational tensor reassociation. Use the proved complete representative formula for the ACTUAL inverse top-homology isomorphism, then the prescribed invariant tensor-factorization and type-dual equivalences. Choose a complete representative of their ACTUAL inverse class. The proved top-type coefficient formula identifies its original coefficient projection with the transpose of $p_T$. The established quotient-factor formula gives $F_q=\Phi(f)p_T$, because the definition of $\Phi$ is precisely the same composite of ORIGINAL isomorphisms. $\square$

No positivity, nondegeneracy, individual-summand cycle condition or selected-constituent conclusion is assumed. Passage to the selected RIGHT constituent and one simultaneous nonzero real signature normalization remain unproved.


**Definition.** Fix an irreducible finite compact type $T$ and a nondegenerate invariant reference form $b_T$. Let $p_T:T\to T_{\overline{\mathfrak n}_c}$ be the ACTUAL nilradical quotient, and let $\Phi$ be the ALREADY DEFINED compact Levi multiplicity correspondence. Write $U=\Lambda^s\overline{\mathfrak n}_c\otimes Z_{\mathrm{norm}}$, let $b_U$ be its original determinant-normalized inducing form, and let $B_E$ be the original derived sesquilinear pairing for the prescribed compact Bernstein--Zuckerman comparison $E$. HasLeviBottomLayerPairing is the following pair of identities on all actual compact multiplicities.

For every actual compact bottom-layer multiplicity $f$, there is a cycle $\beta$ in the actual coinduced complex whose ACTUAL incoming adjoint $A_\beta:U\to T$ satisfies
$$
b_T(t,A_\beta a)=b_U(\Phi(f)(p_Tt),a)
$$
for every $t\in T$ and $a\in U$. For every compact multiplicity $g$ and $u,v\in T$,
$$
B_E(fu,gv)=s_Q\,
 \frac{\overline{\operatorname{tr}(A_\beta\circ\Phi(g)\circ p_T)}}{\dim T}\,b_T(v,u),
$$
where $s_Q$ is the ORIGINAL real cohomological degree sign. No cycle or finite tensor presentation is required as an input to this assertion.

**Theorem (simultaneous original Levi trace pairing).** For every invariant inducing form there is ONE original opposite-induced form such that, for every determinant coordinate, there is ONE normalized compact comparison $E$ satisfying the prescribed middle comparison and HasLeviBottomLayerPairing for EVERY finite irreducible compact type and EVERY nondegenerate invariant reference form on that type. The comparison is selected BEFORE the compact type. The fixed-comparison assertion also holds for every original normalized incoming pairing.

**Proof.** The homology projection is surjective by the existing module-category result. Apply the proved representative theorem for the ACTUAL inverse top-homology isomorphism. Existing finite tensor presentations and linearity give BOTH complete coefficient presentations. Apply the original normalized trace-pairing theorem. The proved full coefficient correspondence replaces each averaged coefficient by $\Phi(\cdot)\circ p_T$. The existing actual-adjoint evaluation gives the first identity, and the same substitution in the trace gives the second. Finally apply the ALREADY PROVED simultaneous existence theorem for the original normalized incoming pairing, whose form and comparison are selected before the compact type. $\square$

The inducing form may be indefinite. Hermiticity preservation on the actual ambient induction, passage to the selected RIGHT constituent, and one simultaneous real signature normalization on its actual bottom-layer image remain unproved.


**Definition.** Let $H$ be a positive Hermitian form on a finite-dimensional complex space $T$, and let $S\subseteq T$ be a complex subspace. Let $p:T\to T/S$ be the ACTUAL quotient. The orthogonal section $s:T/S\to T$ is the inverse of the restriction of $p$ to $S^\perp$, using Mathlib's original quotient/complement equivalence. Define
$$
H_{T/S}(q,r)=H(sq,sr).
$$

**Theorem (algebraic quotient reference form and actual adjoint).** The section satisfies $ps=1$, and $H_{T/S}$ is Hermitian and positive. If $K$ is ANY sesquilinear form on a coefficient space $U$, $F:T/S\to U$, and an original adjoint $A:U\to T$ satisfies
$$
H(t,Aa)=K(F(pt),a),
$$
then the ACTUAL quotient adjoint is $pA$, and
$$
H_{T/S}(q,pAa)=K(Fq,a),\qquad
\operatorname{tr}_T(AFp)=\operatorname{tr}_{T/S}(pAF).
$$

**Proof.** Reuse the existing real-part form and Mathlib's finite-dimensional bilinear orthogonal-complement theorem. Since $S$ is complex, vanishing of the real part against both $x$ and $ix$ gives complex orthogonality. The existing restriction-of-scalars theorem transfers the complement to complex scalars. Apply Mathlib's actual quotient/complement equivalence and pull back $H$. The adjoint identity annihilates $S$, so the image of $A$ lies in the original orthogonal complement. The quotient identity and Mathlib's cyclic trace theorem give the displayed identities. $\square$

No topology, smooth representation, independent isometry, or positivity of the inducing form is used. Specialization to the actual nilradical quotient and the selected RIGHT-constituent signature theorem remain separate steps.


**Definition.** Equip the prescribed finite compact type $T$ with a positive invariant reference form $b_T$. On the ACTUAL nilradical quotient $T_{\overline{\mathfrak n}_c}$, use the Hermitian form obtained from the ACTUAL $b_T$-orthogonal section. This reference form is proved Hermitian and positive; no independent quotient form is supplied.

**Theorem (simultaneous actual quotient trace pairing).** For every invariant inducing form there is ONE original opposite-induced form and, for each determinant coordinate, ONE prescribed normalized compact comparison, selected BEFORE the compact type. For EVERY finite irreducible compact type equipped with a positive invariant reference form, the original Levi correspondence $\Phi$ satisfies the actual quotient-adjoint identity, and
$$
B_E(fu,gv)=s_Q\,
 \frac{\overline{\operatorname{tr}_{T_{\overline{\mathfrak n}_c}}
    (B_f\circ\Phi(g))}}{\dim T}\,b_T(v,u).
$$
Here $B_f=p_TA_\beta$ is the ORIGINAL incoming adjoint followed by the ACTUAL nilradical quotient. The denominator remains $\dim T$, and $s_Q$ is the SAME original real degree sign.

**Proof.** Apply the proved algebraic quotient construction to the actual action-coinvariant relation subspace. Its adjoint theorem identifies $p_TA_\beta$ with the quotient adjoint of the original $\Phi(f)$. Cyclicity of trace changes the original trace on $T$ into the displayed trace on the actual quotient. Apply the ALREADY PROVED simultaneous original compact pairing theorem, retaining the same form, determinant coordinate and comparison before all compact types. $\square$

The inducing form may be indefinite or degenerate. This statement assumes a positive invariant reference form on the compact type; existence of all required reference forms, their invariant quotient normalization, the Levi isotypic identification, and passage to the selected actual RIGHT constituent still require proof.


**Theorem (invariance of the original quotient reference form).** Let $H$ be a sesquilinear form on a rational module $T$ for the prescribed coordinate Hopf algebra and real conjugation. Suppose that $S\subseteq T$ has its actual $H$-orthogonal complement, that the ACTUAL projection $p:T\to T/S$ intertwines the given algebraic actions, and that $H$ has the original conjugation invariance. Then the ALREADY DEFINED orthogonal section $s:T/S\to T$ intertwines every algebraic point. Separation by algebraic points implies rational equivariance of this SAME section. The ALREADY DEFINED form $H_{T/S}(q,r)=H(sq,sr)$ inherits the SAME conjugation invariance.

**Proof.** Projection naturality preserves $S$. The original invariance moves an action in the second argument to the conjugated inverse action in the first argument; thus $S^\perp$ is preserved. The original quotient/complement equivalence identifies each quotient vector with its unique lift in $S^\perp$, proving section naturality. Apply the existing algebraic-point separation theorem to obtain colinearity. Substitute section naturality into the original form invariance. $\square$

The complement is constructed from the positive reference form in the intended application. No new invariant form, normalization, smooth action or independent isometry is assumed.


**Theorem (actual compact Levi quotient invariance).** Equip the prescribed finite compact type $T$ with its given positive invariant reference form. The ACTUAL projection to its compact opposite-nilradical coinvariants intertwines the ALREADY DEFINED compact Levi coaction. The orthogonal section of this SAME quotient, fixed by the original reference form, is rationally equivariant. The ALREADY DEFINED positive quotient reference form is invariant for the ACTUAL compact Levi coaction and the ORIGINAL coordinate conjugation.

**Proof.** Unfold the existing actual nilradical coinvariant coaction and apply the established action-coinvariant projection theorem; all original Lie and coaction arguments are inferred. Reuse the proved invariance of the original reference form under the ACTUAL compact restriction. Apply the general quotient-section naturality and quotient-form invariance theorems, and the established algebraic-point separation criterion. The quotient form and its positive normalization are unchanged. $\square$

This proves compact coaction invariance of the actual quotient reference form. Existence of positive invariant reference forms for every required compact type, the actual Levi isotypic identification, and the selected RIGHT-constituent signature comparison remain unproved.


**Definition.** Let $V$ be a finite-dimensional complex vector space with a nondegenerate Hermitian reference form $H$, let $W$ have a Hermitian form $K$, and let $F:M\to\operatorname{Hom}_{\mathbb C}(V,W)$ be linear. Suppose that every $F_m$ has an adjoint $A_m:W\to V$ satisfying $H(v,A_mw)=K(F_mv,w)$. Define
$$
\mathcal B(m,n)=\operatorname{tr}_V(A_mF_n).
$$

**Theorem.** The adjoint is unique and depends conjugate linearly on $m$. The form $\mathcal B$ is sesquilinear and Hermitian. Every map satisfying the original adjoint identity gives the same displayed trace. Neither positivity nor nondegeneracy of $K$ is required.

**Proof.** Right separation of $H$ gives uniqueness and the additive and scalar identities for adjoints. The already formalized bilinear composition and trace give sesquilinearity. Hermitian symmetry shows that $A_mF_n$ and $A_nF_m$ are adjoint endomorphisms for $H$. Apply the existing theorem that adjoint endomorphisms have conjugate traces. $\square$

Adjoint existence in the actual Levi Hom space follows from the proved finite-dimensional algebraic adjoint theorem, independently of an induction comparison; no conclusion of External Theorem 2.3 is assumed. The selected RIGHT-constituent signature assertion remains unproved.


**Theorem (algebraic adjoint existence).** Let $V$ be a finite-dimensional complex vector space, let $W$ be any complex vector space, let $H$ be a right-separating sesquilinear form on $V$, and let $K$ be any sesquilinear form on $W$. For every complex linear map $F:V\to W$, there exists a complex linear map $A:W\to V$ such that
$$
H(v,Aw)=K(Fv,w)\qquad(v\in V,\ w\in W).
$$

**Proof.** The linear map $J:V\to(\overline V)^*$ defined by $J(x)(\overline v)=H(v,x)$ is injective by right separation. The existing dimension theorems for conjugate spaces and duals make $J$ an isomorphism. Define $L(w)(\overline v)=K(Fv,w)$ and take $A=J^{-1}L$. The inverse identity gives the displayed formula. $\square$

This argument is entirely algebraic and does not assume Hermitian symmetry or positivity. In particular it defines the actual Levi multiplicity trace form without any hypothesis about the derived comparison.


**Definition.** Let $Q_T=T_{\overline{\mathfrak n}_c}$ be the ACTUAL nilradical quotient, with the reference form $H_Q$ induced by the original positive compact form on $T$. Put $U=\Lambda^s\overline{\mathfrak n}_c\otimes Z_{\mathrm{norm}}$, with the original coefficient form $K$. On the ACTUAL rational Levi Hom space $M=\operatorname{Hom}_{K\cap L}(Q_T,U)$, define
$$
\mathcal B(m,n)=\operatorname{tr}_{Q_T}(A_m n),\qquad
H_Q(q,A_ma)=K(mq,a).
$$

**Theorem.** Every actual Levi morphism $m$ has this adjoint by the proved finite-dimensional algebraic adjoint theorem. The resulting form $\mathcal B$ is Hermitian, including for indefinite or degenerate inducing form. Its definition contains neither an opposite-induced form nor a compact induction comparison. For the ORIGINAL compact multiplicity correspondence $\Phi$,
$$
B_E(fu,gv)=s_Q\,
 \frac{\overline{\mathcal B(\Phi(f),\Phi(g))}}{\dim T}\,b_T(v,u).
$$
One opposite-induced form and, for each determinant coordinate, one normalized compact comparison supply these forms and identities simultaneously for every finite irreducible compact type equipped with a positive invariant reference form.

**Proof.** Apply the algebraic adjoint-existence theorem to the actual positive quotient reference form and the original coefficient form. Apply the proved Hermitian trace-form theorem. Uniqueness of adjoints identifies its value with the ORIGINAL quotient trace. Finally invoke the ALREADY PROVED simultaneous quotient-pairing existence theorem. $\square$

The denominator is still $\dim T$, the original degree sign is unchanged, and no positivity of the inducing form is assumed. Existence of all positive invariant compact reference forms, the Levi isotypic signature identification, and passage to the selected actual ambient RIGHT constituent remain unproved. This theorem does not prove External Theorem 2.3.


**Theorem (the original simple-type trace normalization).** Let $V$ be a nonzero finite-dimensional simple rational module over the prescribed complex coordinate Hopf algebra, whose algebraic points separate functions. Every rational endomorphism $T$ satisfies
$$
T=\frac{\operatorname{tr}_V T}{\dim V}\,\mathrm{id}_V.
$$
Let $W$ be any rational module, let $H$ and $K$ be sesquilinear forms on $V$ and $W$, and let $F,G:V\to W$ and $A:W\to V$ be rational maps with $H(v,Aw)=K(Fv,w)$. Then
$$
K(Fv,Gw)=\frac{\operatorname{tr}_V(AG)}{\dim V}\,H(v,w).
$$

**Proof.** Apply the ALREADY PROVED finite rational Schur lemma and Mathlib's trace of a scalar identity. Nontriviality makes the dimension nonzero. Evaluate the resulting scalar endomorphism identity for $AG$ and apply the original adjoint identity. $\square$

No positivity of the coefficient form is required. Application to the actual nilradical quotient still requires its simplicity; this prerequisite and the selected RIGHT-constituent signature assertion are not admitted.


**Theorem (actual rational adjoints).** Let $Q_T$ be the ACTUAL compact opposite nilradical quotient of the prescribed finite compact type, with the reference form $H_Q$ induced by its original positive form. Let $U$ have the original determinant-normalized inducing form $K$. For every actual rational Levi morphism $m:Q_T\to U$, its unique adjoint is a rational Levi morphism $A_m:U\to Q_T$, with
$$
H_Q(q,A_ma)=K(mq,a).
$$
This assertion requires no simplicity of $Q_T$, positivity of $K$, projectivity hypothesis, or induction comparison.

**Theorem (simple-quotient factorization and positivity).** Suppose, in addition, that the ACTUAL quotient $Q_T$ is a nonzero simple rational Levi module. For the ALREADY DEFINED multiplicity form $\mathcal B$,
$$
K(mq,nr)=\frac{\mathcal B(m,n)}{\dim Q_T}\,H_Q(q,r).
$$
If the original inducing form is positive, then $\mathcal B(m,m)>0$ for every nonzero $m$.

**Proof.** Apply the existing rational-adjoint theorem to the PROVED invariance of the original quotient reference form and original coefficient form. Retain the adjoint chosen by the existing finite-dimensional existence theorem, which is the same adjoint used in $\mathcal B$. Apply the proved trace-normalized rational Schur identity to $A_mn$. For positivity, choose $q$ with $mq\ne0$ and take real parts of the diagonal factorization. Positivity of $H_Q(q,q)$, of $K(mq,mq)$, and of $\dim Q_T$ gives the result. The existing determinant-line theorem identifies positivity of $K$ with positivity of the original inducing form. $\square$

Simplicity of this actual quotient from irreducibility of the ambient compact type is NOT yet proved here. The stated conditional factorization is not a substitute for that proof or for survival and signatures in the selected actual RIGHT constituent. External Theorem 2.3 and full unitarity preservation and reflection remain unproved.


**Theorem (the original quotient and its extremal space).** Let $L$ be a complex Lie algebra and $V$ an irreducible $L$-module. Let $n,b,l$ be Lie subalgebras with $L=n+b$ as vector spaces. Let $H\in L$ centralize $l$. Suppose that $n$ is contained in a sum of negative $\operatorname{ad}H$ eigenspaces and that $b$ is contained in $l$ plus positive $\operatorname{ad}H$ eigenspaces, where positive and negative refer to the real parts of the eigenvalues. Suppose that the eigenspaces of $H$ span $V$ and that $E=V_z\ne0$ has maximal real eigenvalue. Put $R=nV$, the ACTUAL sum of the images of the original nilradical actions. Then
$$
V=E\oplus R.
$$
The canonical quotient projection $p:V\to V/R$ restricts to an isomorphism on $E$. The quotient is nonzero, and every subspace $U\subseteq V/R$ whose inverse image under $p$ is stable under $l$ is zero or the whole quotient.

**Proof.** Modulo $R$, the $n$-span of any subspace is already spanned by that subspace. A negative grading direction maps each $H$ eigenspace strictly downward; hence $R$ lies in the sum of eigenspaces with real eigenvalue below $z$. This proves $E\cap R=0$. Positive grading directions annihilate $E$, so $b$ preserves $E$. The EXISTING complementary-span theorem and irreducibility of $V$ give $V=E+R$. Apply Mathlib's ORIGINAL quotient-by-a-complement isomorphism, whose inverse is literally $p|_E$. The ALREADY PROVED extremal-eigenspace Levi theorem makes $E$ irreducible under $l$. Pull back each quotient subspace through this canonical isomorphism. $\square$

This is the general Lie-algebraic criterion. The actual compact grading and its module eigenspace decomposition are established below. The algebraic connected-group/Lie-module comparison and the selected RIGHT-constituent signature theorem remain unproved. No analytic integration or assumed quotient simplicity is used in this criterion.


**Theorem (the original compact retraction).** The original compact projector gives a complex linear retraction from the ambient complex Lie algebra to the compact Lie algebra which preserves every eigenspace of the prescribed adjoint grading. The map is the already constructed projector; no new splitting is assumed.

**Proof.** Restrict the codomain of the existing projector to its already proved range. Apply its established fixed-vector identity and its established commutation with the grading. $\square$


**Definition.** Regard the ORIGINAL parabolic grading element as an element of the compact Lie algebra, using its prescribed imaginary compact expression. Its adjoint operator on the compact Lie algebra is the original compact grading.

**Theorem (the actual compact triangular decomposition).** Every grading eigenspace and every sum of grading eigenspaces on the compact Lie algebra is the inverse image of its ORIGINAL ambient counterpart. The compact positive radical, compact opposite radical and compact Levi are exactly the positive, negative and zero-real-part grading spaces. The grading centralizes the compact Levi. The ACTUAL compact parabolic and opposite radical span the compact Lie algebra, and the compact parabolic is contained in the compact Levi plus positive grading spaces.

**Proof.** Use the ALREADY PROVED compact retraction preserving the grading to restrict every ambient eigenspace sum. Apply the EXISTING ambient grading identities for the radicals and Levi, the EXISTING compact Levi-radical decomposition, the original parabolic projection and its original kernel identity. No triangular decomposition is newly assumed. $\square$

The module eigenspace decomposition is established below using the original positive invariant reference form. The algebraic passage from rational compact irreducibility to Lie irreducibility remains to be proved. External Theorem 2.3 remains unproved.


**Theorem (the original compact grading on a finite type).** Let $T$ be a finite-dimensional module for the original compact Lie pair and let $H$ be its invariant Hermitian form. The prescribed grading element is negated by real conjugation, so its action is self-adjoint for $H$. If $H$ is positive definite, the grading eigenspaces span $T$. If $T$ is nonzero, there is a nonzero grading eigenspace whose eigenvalue has maximal real part.

**Proof.** Apply the already proved conjugation identity for the prescribed grading element to the original infinitesimal invariance identity of $H$. Use the existing positive Hermitian inner-product construction and Mathlib's finite-dimensional spectral theorem. The eigenvalue set is finite and nonempty, so its real-part function attains a maximum. The public statements have algebraic hypotheses. $\square$

The purely algebraic rational-to-Lie irreducibility implication and the selected RIGHT-constituent signature comparison remain unproved.


**Theorem (simplicity of the original quotient under Lie irreducibility).** Let $T$ be a finite-dimensional module for the original compact Lie pair. Suppose that $T$ is irreducible as a module for the compact Lie algebra and possesses a positive definite invariant Hermitian form. Then the ACTUAL compact opposite-nilradical coinvariant quotient of the prescribed restricted coefficient module is nonzero and simple for its ORIGINAL rational compact Levi coaction.

**Proof.** Identify the original relation space with the span of the compact opposite-radical actions. Apply the proved extremal-coinvariant criterion using the actual compact triangular decomposition, the original grading eigenspace decomposition and a nonzero maximal eigenspace. Every rational quotient subspace has Levi-stable inverse image: differentiate its original subtype and quotient morphisms, and use the established equality between the compact Levi tangent image and the actual compact Levi. The criterion then makes each rational subcomodule zero or the whole quotient. $\square$

Lie irreducibility and existence of positive invariant reference forms remain explicit hypotheses. This theorem does not prove the rational-to-Lie irreducibility implication, the selected RIGHT-image signature theorem or External Theorem 2.3.


**Definition.** For the original coordinate bialgebra $B$, let $L$ be its Lie algebra of invariant derivations. The homomorphism $U(L)\to\operatorname{End}_{\mathbb C}(B)$ obtained from the existing differentiated regular comodule is the invariant differential action. Its Lie generator associated to $D\in L$ is exactly the original derivation $D$.

**Theorem (original coefficients and invariant differential operators).** Let $V$ be a rational $B$-comodule, $S\subseteq V$ a complex subspace stable under the differentiated $L$-action, and $\varphi\in S^\perp$, where $S^\perp$ is the linear annihilator. For every $v\in S$ and $u\in U(L)$, the ORIGINAL matrix coefficient satisfies
$$
u\,c_{\varphi,v}=c_{\varphi,uv},\qquad
\varepsilon(u\,c_{\varphi,v})=0.
$$
The ideal generated by these coefficients is contained in $\ker\varepsilon$ and is stable under every original invariant derivation. The same all-orders vanishing is proved for the ORIGINAL compact pair module and every subspace stable under its original compact Lie action.

**Proof.** The existing coefficient comultiplication identity makes its linear map a morphism to the original regular comodule. Differentiate that morphism and apply the existing enveloping-algebra homomorphism theorem. Lie stability gives stability under the enveloping algebra by the existing submodule dictionary. Apply the existing coefficient counit identity. The ideal assertions follow from the generator calculation and the Leibniz identity. For the original compact pair, use its original differential compatibility. $\square$

The remaining algebraic separation theorem must deduce coefficient vanishing from this all-orders vanishing for the ORIGINAL connected coordinate algebra. Rational-to-Lie irreducibility and External Theorem 2.3 remain unproved; no such separation assertion is assumed in these results.


**Theorem (original cotangent duality).** Let $B$ be the original complex coordinate Hopf algebra, $\mathfrak m=\ker\varepsilon$ its augmentation ideal, and $L$ its Lie algebra of invariant derivations. The existing invariant-derivation and Hopf cotangent equivalences give
$$
L\simeq (\mathfrak m/\mathfrak m^2)^*.
$$
This equivalence evaluates the ORIGINAL tangent functional on the ORIGINAL augmentation class. Consequently, for every $a\in\mathfrak m$,
$$
a\in\mathfrak m^2\quad\Longleftrightarrow\quad
\varepsilon(Da)=0\quad\text{for every }D\in L.
$$
For the original compact Cartan pair, $\mathfrak m/\mathfrak m^2$ is finite-dimensional.

**Proof.** Compose the existing invariant-derivation equivalence with the existing Hopf cotangent duality. The established formula for the universal differential under that duality and the coalgebra counit identity give the evaluation formula. Apply Mathlib's cotangent-kernel identity and separation by the linear dual. The original tangent algebra embeds in the finite-dimensional ambient Lie algebra; use dual finite-dimensionality. $\square$

The connected-coordinate separation theorem and External Theorem 2.3 remain unproved.


**Theorem (all augmentation powers).** Let $B$ be a complex coordinate Hopf algebra with finite-dimensional augmentation cotangent space. If an ideal $I\subseteq\mathfrak m=\ker\varepsilon$ is stable under every original invariant derivation, then
$$
I\subseteq\mathfrak m^n\qquad(n\ge0).
$$
In particular, this holds for the ORIGINAL coefficient ideal of every Lie-stable subspace of the original compact type, with no additional assumptions on its coordinate algebra. If $B$ is separately assumed to be a Noetherian domain, then $I=0$.

**Proof.** Lift a finite cotangent basis to elements $x_i\in\mathfrak m$, and let $D_i$ be the invariant derivations dual to that basis under the already proved ORIGINAL cotangent duality. Set $E=\sum_i x_iD_i$. Cotangent evaluation gives $Ea-a\in\mathfrak m^2$ for $a\in\mathfrak m$, while derivation stability gives $E(I)\subseteq\mathfrak m I$. The Leibniz identity proves that $E$ acts as multiplication by $n$ on $\mathfrak m^n/\mathfrak m^{n+1}$. Induct on $n$ and divide by the nonzero complex integer $n$. For a Noetherian domain, apply Mathlib's existing Krull intersection theorem. Apply the proved cotangent finite-dimensionality and coefficient-ideal stability for the ORIGINAL compact-type specialization. $\square$

The intersection of augmentation powers for the ORIGINAL connected coordinate algebra remains to be proved zero from its original hypotheses. The Noetherian-domain corollary is a separate conditional result. Rational-to-Lie irreducibility, selected RIGHT-image signatures and External Theorem 2.3 remain unproved.


**Theorem (finite-type connected coordinate separation).** A connected Noetherian algebraic group over an algebraically closed field is irreducible. A connected reduced finite-type coordinate Hopf algebra over that field is therefore a domain, and its augmentation powers have zero intersection.

**Proof.** An existing irreducible-component theorem supplies a nonempty open irreducible subset. Algebraic translations carry a closed point of this subset to every closed point. The Jacobson property then gives an irreducible open neighborhood at every point. Each irreducible component is consequently open and closed, so connectedness makes it the whole space. Use the existing Hopf spectrum, reduced-spectrum criterion, finite-type Noetherianity and Krull intersection theorem. $\square$

Reference: [Milne, Theorem 8.19](https://www.jmilne.org/math/CourseNotes/aag.pdf#page=73).

The original coordinate algebra has not been reduced to this finite-type case. Its coefficient Hopf algebra and tangent compatibility remain to be established. External Theorem 2.3 remains unproved.


**Definition.** Let $B$ be a commutative Hopf algebra over an algebraically closed field $k$, and let $V$ be a finite-dimensional right $B$-comodule with a basis $b$ indexed by $\{1,\ldots,n\}$. Let $f_b:\mathcal O(\mathrm{GL}_n)\to B$ be the existing coordinate morphism. Define
$$
H_b=\mathcal O(\mathrm{GL}_n)/\ker f_b.
$$
The existing Hopf-ideal construction equips $H_b$ with its quotient Hopf structure.

**Theorem (finite coefficient algebra and original integrality).** The induced morphism $H_b\to B$ is injective, and its image contains every matrix coefficient of $V$. The algebra $H_b$ is of finite type. If $B$ is reduced and connected, then $H_b$ is reduced, connected and a domain, and the powers of its augmentation ideal have zero intersection. Moreover, every connected reduced commutative Hopf algebra $B$ over $k$ is a domain, without a finite-type assumption. For $k=\mathbb C$, separation by algebraic points implies reducedness.

**Proof.** Use the existing coordinate morphism, its Hopf kernel and the universal property of the bialgebra quotient. Kernel-quotient injectivity and the existing matrix-coefficient range theorem give the first assertions. Finite type descends through the quotient. Reducedness and the idempotent characterization of connectedness descend through the inclusion. Apply the proved finite-type connected Hopf domain and augmentation-separation theorems to $H_b$.

For the assertion about $B$, place any two proposed zero divisors in a finite-dimensional subcoalgebra, using the existing fundamental theorem of coalgebras. Regard that subcoalgebra as a regular subcomodule. Pairing with the restricted counit shows that both elements belong to its coefficient Hopf algebra. The latter is a domain and embeds into $B$, so one element vanishes. Finally, a nilpotent element has zero image at every complex point; separation makes it zero. $\square$

The map on identity cotangent spaces and the required surjectivity on Lie algebras remain unproved. Augmentation separation for the original algebra, rational-to-Lie irreducibility and External Theorem 2.3 remain unproved.


**Theorem (identity cotangents and the original tangent restriction).** Let $k$ be a field of characteristic zero, let $A$ and $B$ be commutative Hopf $k$-algebras that are domains, and let $f:A\hookrightarrow B$ be an injective Hopf morphism. The induced map
$$
\mathfrak m_A/\mathfrak m_A^2\longrightarrow\mathfrak m_B/\mathfrak m_B^2
$$
is injective, where $\mathfrak m_A$ and $\mathfrak m_B$ are the respective augmentation ideals. Over $\mathbb C$, the induced restriction $r_f:\operatorname{Lie}(B)\to\operatorname{Lie}(A)$ is surjective and satisfies
$$
\varepsilon_A(r_f(D)a)=\varepsilon_B(D(fa)),\qquad
f(r_f(D)a)=D(fa).
$$
In particular, the actual finite coefficient inclusion of the original connected point-separated coordinate algebra has this surjectivity property.

**Proof.** Choose a transcendence basis and use characteristic-zero separability to obtain the algebraic formal-smoothness lifting property for arbitrary extensions of fields. The existing localization theorem and composition give this property for $A\to\operatorname{Frac}(B)$. The Jacobi-Zariski exact sequence makes the base-changed absolute-differential comparison injective. Apply the existing Hopf cotangent trivialization and its naturality. Extension of scalars from $k$ to $\operatorname{Frac}(B)$ detects a zero vector, so the identity-cotangent map is injective. Linear duality and the proved original tangent-cotangent equivalence give tangent surjectivity. Naturality of comultiplication gives compatibility of the original invariant derivations. Apply the previously proved integrality and finite coefficient inclusion theorems for the final assertion. $\square$

This proof uses algebraic differentials and ring-theoretic lifting properties; it invokes no smooth representation or analytic integration. External Theorem 2.3 remains unproved.


**Theorem (connected rational and Lie subspaces).** Let $B$ be a connected commutative complex coordinate Hopf algebra whose algebraic points separate its elements, and suppose that its tangent Lie algebra is finite-dimensional. Every ideal $I\subseteq\ker\varepsilon$ preserved by every invariant derivation is zero. For every rational $B$-comodule $V$, every subspace stable under its original differentiated Lie action is a rational subcomodule with the same underlying subspace.

**Proof.** For $a\in I$, place $a$ in a finite regular subcomodule and use its actual finite coefficient Hopf algebra $H\hookrightarrow B$. Pull $I$ back to $H$. The proved tangent surjectivity and invariant-derivation compatibility make the pulled-back ideal stable under all invariant derivations of $H$. Its tangent and cotangent spaces are finite-dimensional, and $H$ is a Noetherian domain. Apply the proved Euler-derivation and Krull-intersection argument to show that this ideal is zero. Since $a$ belongs to the coefficient algebra, $a=0$.

For a Lie-stable subspace $S\subseteq V$, the ideal generated by its matrix coefficients against its linear annihilator lies in $\ker\varepsilon$ and is invariant-derivation-stable by the earlier coefficient theorem. It therefore vanishes. Evaluating these coefficients and using linear-dual separation shows that every algebraic point preserves $S$. Apply the existing point-separation criterion for subcomodules. $\square$

**Corollary (the original compact module and quotient).** Under the original compact connectedness hypothesis, an irreducible compact pair module is irreducible as a module for the original compact Lie algebra. If it is finite-dimensional and carries the original positive invariant reference form, its actual rational compact opposite-nilradical quotient is nonzero and simple.

**Proof.** Every compact Lie submodule is rational by the theorem, since the original tangent algebra embeds in the finite-dimensional ambient Lie algebra. Pair irreducibility leaves only zero and the whole module. Apply the previously proved actual graded nilradical-quotient theorem. $\square$

No positive reference form is constructed by this result. The selected-constituent signature comparison and External Theorem 2.3 remain unproved.


**Theorem (the full actual coefficient isotypic form).** Let $T$ be the original finite-dimensional irreducible compact pair module and suppose that the original compact coordinate algebra is connected and point-separated. Let $Q_T$ be its actual compact opposite-nilradical quotient, let $H_T$ be the original positive invariant compact reference form, and let $H_Q$ be the induced positive quotient form. Let $U$ be the actual determinant-normalized Levi coefficient, with its original coefficient form $K$, and put
$$
M=\operatorname{Hom}_{L\cap K}(Q_T,U),\qquad d=\dim_{\mathbb C}Q_T.
$$
Write $B_M$ for the independently defined original multiplicity trace form. Then $d>0$, the canonical evaluation $M\otimes Q_T\to U$ identifies its source with the full $Q_T$-isotypic image, and
$$
K(mq,nr)=\frac{B_M(m,n)}{d}H_Q(q,r).
$$
Moreover, $K$ is positive on that full isotypic image if and only if $B_M$ is positive on $M$. The original inducing form may be indefinite or degenerate.

**Proof.** The proved connected-pair theorem makes the actual quotient nonzero and simple. Apply the existing rational isotypic evaluation theorem, which allows arbitrary multiplicity, and the existing rational-adjoint Schur trace identity. For the assertion about the full image, choose an orthonormal basis $(q_i)$ for the given positive quotient reference form, using the existing finite-dimensional basis theorem. Every tensor is a finite sum $\sum_i m_i\otimes q_i$, and the complete diagonal pairing is
$$
K\left(\sum_i m_iq_i,\sum_i m_iq_i\right)
=\sum_i\frac{B_M(m_i,m_i)}{d}.
$$
This proves positivity on the whole image from positivity of $B_M$. Conversely, injectivity of canonical evaluation permits testing a nonzero multiplicity against one fixed nonzero quotient vector; the original pairing identity then implies positivity of its multiplicity diagonal. $\square$

This compares the actual determinant-normalized coefficient isotypic component. Its identification with the prescribed shifted type in the original inducing module, existence of the positive compact reference form, and passage to the selected ambient RIGHT constituent remain unproved. The denominator here is $\dim Q_T$; the previously proved derived compact pairing retains its distinct denominator $\dim T$. Neither denominator is replaced by the other.


**Definition.** Let $\chi$ be the actual group-like coordinate character of $\det(\mathfrak u\cap\mathfrak p)$, obtained from the existing coefficient matrix of the original noncompact radical coaction. Let $U$ be the actual normalized bottom-layer coefficient, and let $Z$ be the original inducing module. Fix the original scalar identification of the compact opposite determinant line.

**Theorem (the actual determinant twist and full inducing isotypic form).** The existing determinant-cancellation equivalence followed by scalar identification of the remaining determinant line gives an underlying linear equivalence $E:U\simeq Z$. It is rational as a map from $U$ to the actual character twist $\chi\otimes Z$. For every irreducible Levi type $\tau$,
$$
E\bigl(U[\chi\otimes\tau]\bigr)=Z[\tau].
$$
Its inverse restricts to a linear equivalence $j_\tau:Z[\tau]\simeq U[\chi\otimes\tau]$. For the original inducing invariant Hermitian form $b$ and the actual normalized coefficient form $K$,
$$
K(j_\tau v,j_\tau w)=b(v,w).
$$
The same $E$, chosen before $\tau$, gives normalization one for every type. No positivity or nondegeneracy of $b$ is required. Moreover, on the prescribed compact Cartan the differential of $\chi$ is exactly the already defined noncompact shift. Consequently every simultaneous Cartan weight $\xi$ becomes $\xi+\operatorname{noncompactShift}$ under the actual twist.

**Proof.** Use the existing determinant cancellation and the existing rational scalar-character twist. A rational linear equivalence carries full isotypic subspaces onto one another. Apply the existing theorem that simultaneous character twisting preserves the full corresponding isotypic subspace, including all multiplicities, and restrict the original equivalence using Mathlib's submodule equivalence. The previously proved determinant-normalized coefficient isometry gives the form identity; the inverse identity gives its restriction to every full type. The existing determinant-differentiation theorem identifies the character differential with the trace of the original noncompact radical action. This is literally the definition of the target's noncompact shift. Apply the existing differentiated twist identity to each Cartan weight vector. $\square$

The full highest-weight raising condition and identification of the actual compact nilradical quotient with the required twisted Levi type remain to be established. This result concerns the actual coefficient, not its survival or signature inside the selected ambient irreducible constituent. The exact selected-constituent symplectic specialization required by Lemma 4.2, the single real scale before every shift, both uniqueness clauses and the full Theorem23Statement remain required and unproved.


**Proposition (characters on a positive intersection).** Let $\mathfrak h$ be a nilpotent subalgebra of a finite-dimensional complex Lie algebra $\mathfrak g$, let $H\in\mathfrak h$, and put $\mathfrak n^+=\sum_{\operatorname{Re}\alpha(H)>0}\mathfrak g_\alpha$, using generalized root spaces. If $\mathfrak h\subseteq\mathfrak q\subseteq\mathfrak g$ and $\psi:\mathfrak q\to\mathbb C$ is a Lie algebra character, then $\psi(\mathfrak q\cap\mathfrak n^+)=0$.

**Proof.** The intersection is an $\mathfrak h$-submodule. Apply Mathlib's generalized weight decomposition to this submodule. Its nonpositive generalized weight spaces vanish by the established complementarity of the positive and nonpositive root sums. On every remaining generalized weight space, the existing character-vanishing lemma applies because $\alpha(H)\ne0$. Thus the character vanishes on the intersection. $\square$

This proposition imposes no containment of the entire positive root subalgebra in the character's domain. The selected-constituent assertions of External Theorem 2.3 remain unproved.


**Theorem (the actual noncompact determinant highest-weight shift).** Let $C$ be the original bottom-layer Cartan datum, let $\chi=\det(\mathfrak u\cap\mathfrak p)$ be its actual rational compact Levi character, and let $\kappa$ be the original noncompact shift. For every original compact Levi type $\tau$ and every weight $\xi$,
$$
C.\operatorname{IsLeviHighestWeight}(\chi\otimes\tau,\xi+\kappa)
\quad\Longleftrightarrow\quad C.\operatorname{IsLeviHighestWeight}(\tau,\xi).
$$

**Proof.** The original compact Levi tangent inclusion is injective, by the surjectivity of the coordinate quotient and injectivity of the ambient Cartan pair inclusion. Its image contains the original compact Cartan. Transport the trace character of the actual noncompact radical action to this image and apply the preceding positive-intersection proposition. The determinant differential therefore vanishes on precisely the positive compact tangent directions in the original highest-weight definition. The existing differentiated twist identity, together with the already proved equality of the determinant differential and the original noncompact shift, gives both implications, with the same highest vectors. $\square$

This proves the full highest-weight assertion for the actual coefficient twist. It does not identify the compact nilradical quotient with a prescribed twisted type, construct the selected ambient RIGHT constituent, or prove its simultaneous signature comparison.


**Theorem (highest lines and graded nilradical quotients).** Let $V$ be an irreducible complex Lie algebra module, let $\mathfrak g=\mathfrak n_0+\mathfrak b_0$ as vector spaces, and suppose that $v\ne0$ spans a $\mathfrak b_0$-eigenline. Let $H\in\mathfrak g$, with $Hv=zv$, and suppose that $\mathfrak n_0$ is spanned by adjoint $H$-eigenvectors of weights $-\alpha_j$. Then $V$ is the sum of the actual eigenspaces of $H$. If $\operatorname{Re}\alpha_j\ge0$ for all $j$, the real parts of all grading eigenvalues are at most $\operatorname{Re}z$.

Suppose additionally that $\mathfrak g=\mathfrak n+\mathfrak q$, that $\mathfrak n$ has strictly negative grading weights, and that $\mathfrak q$ is the sum of a zero-degree Levi subalgebra $\mathfrak l$ and positive grading directions. Then $V/\mathfrak nV$ is nonzero and irreducible under $\mathfrak l$. Moreover, the canonical image of $v$ is nonzero.

**Proof.** The existing complementary-subalgebra generation theorem in LanglandsLean shows that $\mathfrak n_0$ generates $V$ from $v$. The sum of all grading eigenspaces contains $v$ and is stable under every homogeneous lowering direction, so it is all of $V$. Apply the existing nonnegative-lowering-weight bound for maximality. The previously established maximal-eigenspace quotient theorem gives Levi irreducibility. The negative action relations lie strictly below the highest grading eigenvalue, so they have zero intersection with its eigenspace; thus the canonical image of $v$ is nonzero. $\square$

No positive compact reference form is assumed in these assertions. Constructing the required compatible highest-line data for every original Cartan datum, and all selected RIGHT-constituent conclusions of External Theorem 2.3, remain open.


**Proposition (the original highest vector in the actual quotient).** Let $T$ be an original finite-dimensional compact pair module, let $Q_T=T/\overline{\mathfrak u\cap\mathfrak k}\,T$ be its actual rational compact Levi quotient, and let $p:T\to Q_T$ be the canonical projection. For every original compact Levi tangent vector $Y$,
$$
dQ_T(Y)\,p(v)=p\bigl(dT(\iota Y)v\bigr).
$$
Under original connectedness and pair irreducibility, the homogeneous highest-line hypotheses of the preceding theorem imply $p(v)\ne0$, without a positive reference form. If $v$ has original compact Cartan weight $\xi$ and is killed by the prescribed positive compact root subalgebra, the same canonical image has weight $\xi$ and is killed by every prescribed positive compact Levi tangent direction.

**Proof.** The existing actual quotient point-intertwining theorem makes its canonical projection a rational morphism. Differentiate this same morphism and use the original pair module's differential identity. Original connectedness converts pair irreducibility into Lie irreducibility. The established equality of the original nilradical action relations and the abstract negative-grading action relations permits application of the preceding survival theorem. The original Cartan tangent inclusion and the original positive tangent inclusions then give all highest-vector equations by the displayed differential identity. $\square$

This identifies an original surviving highest vector in the actual quotient. The homogeneous highest-line inputs must still be constructed from all the original Cartan hypotheses. The prescribed simple-type isomorphism and the selected ambient RIGHT constituent with its one common real signature scale remain unproved.


**Theorem (dominant diagonal grading).** Let $V$ be an irreducible complex $\mathfrak{gl}_{n+1}$-module and let $v\ne0$ have highest weight $\mu$ for the standard diagonal Cartan and upper triangular positive roots. For every weakly decreasing real tuple $c=(c_i)$, put $G=\operatorname{diag}(c_i)$ and $z=\sum_i\mu_i c_i$. Then $V$ is the sum of the actual $G$-eigenspaces, the eigenspace of $z$ is nonzero, and every grading eigenvalue $t$ satisfies $\operatorname{Re}t\le\operatorname{Re}z$.

**Proof.** Use the existing strictly lower triangular root basis and its actual diagonal weights. Its lowering weights are $c_j-c_i\ge0$ for $j<i$. The existing upper triangular highest-vector theorem makes the original vector span a Borel eigenline, and the existing triangular decomposition supplies the complementary subalgebras. Apply the proved highest-line grading decomposition and nonnegative-lowering maximality theorems. $\square$

No additional homogeneous-generation or positive Hermitian form hypothesis is imposed. Transport to every original compact Cartan datum, the prescribed quotient-type isomorphism, and the selected RIGHT-constituent signature theorem remain unproved.


**Proposition (the original rational compact pair module).** Let $P$ be the original Cartan pair and suppose that its complex algebraic points separate its coordinate functions. Its prescribed faithful tangent inclusion identifies $\mathfrak k$ with the compact algebraic tangent Lie algebra; denote the inverse inclusion by $e$. Every rational compact representation $T$ has a canonical compact pair representation on the same vector space, with original coaction and Lie action $X\mapsto dT(eX)$. This action satisfies the original pair differential and rational covariance identities. For every original compact type, the resulting pair module is irreducible and its highest-vector condition is exactly the original highest-weight condition.

**Proof.** Reuse the original inclusion and its prescribed compact image to construct $e$. The existing tangent-convolution conjugation identity proves $dT(\operatorname{Ad}(p)D)T(p)=T(p)dT(D)$ for every rational representation. The existing subpair covariance theorem identifies this tangent conjugation with the original compact adjoint point action. Point separation gives rational covariance of the tensor action map. The differential identity follows from the inverse inclusion identities. Rational simplicity implies pair irreducibility. The highest-weight equivalence is definitional, with the same vectors and the same Cartan and positive-root actions. $\square$

All covariance assertions are conclusions. This constructs no selected constituent and supplies no signature comparison for External Theorem 2.3.


**Proposition (rational quotient simplicity from grading).** Let $T$ be the original finite-dimensional irreducible compact pair module, and suppose that its original compact coordinate algebra is connected and point-separated. Suppose that the actual parabolic grading operator on $T$ is the sum of its eigenspaces and has a nonzero eigenspace with maximal real eigenvalue. Then the original compact opposite-nilradical quotient, with its actual rational compact Levi coaction, is nonzero and simple. No positive Hermitian form is assumed.

**Proof.** The proved connected-pair theorem gives Lie irreducibility. Apply the existing maximal-eigenspace theorem to the original compact negative, nonnegative and zero grading subalgebras. The previously established grading identities discharge its Lie algebra hypotheses. Its quotient criterion leaves only trivial subspaces stable under the projected Levi action. Every rational subcomodule of the actual quotient satisfies this stability: the original compact Levi tangent image equals the compact Levi intersection, and the proved differential identity for the canonical quotient projection converts subcomodule differential stability into precisely the required criterion. $\square$

The grading assertions are hypotheses of this general proposition. They must be proved for the original modules before applying it. No selected ambient constituent, quotient-type identification or signature comparison is concluded.


**Theorem (the original symplectic compact grading).** Let $\delta$ be an original rational compact type for $\operatorname{Sp}(2n+2,\mathbb R)$, and assume the original compact coordinate algebra is connected and point-separated. Its native general linear differential is irreducible. Suppose that $\delta$ has the prescribed original integral highest weight $\nu$. For every weakly decreasing real diagonal $c$, the same original compact pair representation is the sum of its actual grading eigenspaces, its eigenspace of $\sum_i\nu_i c_i$ is nonzero, and all grading eigenvalues have real part at most $\operatorname{Re}\sum_i\nu_i c_i$.

In particular this holds for the ACTUAL signed-content parabolic associated to a prescribed weakly decreasing integral row $\mu$, with its original grading $c=\operatorname{signedContent}(\mu)$.

**Proof.** The canonical compact pair action equals the original native matrix action through the original compact Lie equivalence. Apply the proved connected-pair Lie irreducibility theorem and transport invariant subspaces through this same Lie equivalence. The existing original highest-vector comparison and the proved general linear diagonal-grading theorem give the grading assertion. The existing signed-content monotonicity and original parabolic grading identity give the final specialization. $\square$

No analytic integration or positive Hermitian reference form enters this argument. The prescribed compact Levi quotient-type isomorphism and all selected RIGHT-constituent conclusions remain unproved.


**Theorem (the actual original compact Levi quotient).** Let $\delta$ be an original rational compact type for $\operatorname{Sp}(2n+2,\mathbb R)$ with prescribed original integral highest weight $\nu$, and assume original compact connectedness and point separation. Let $\mathfrak q$ be an actual theta-stable parabolic whose original grading is the prescribed dominant imaginary compact diagonal $c$, and suppose that its compact Levi algebraic points separate its coordinate functions. Then the actual rational quotient of the same compact type by the original compact opposite nilradical is nonzero and simple.

In particular this applies to the original signed-content parabolic associated to a prescribed weakly decreasing integral row $\mu$ with nonzero signed content, without a grading-comparison hypothesis.

**Proof.** Apply the proved original compact grading theorem to the SAME rational compact type and the specified diagonal. The grading-parameter identity identifies this operator with the ACTUAL parabolic compact grading. Apply the general rational quotient simplicity proposition using the canonical compact pair module and its already proved irreducibility. For signed content, the existing monotonicity and the original parabolic grading identity supply the diagonal hypotheses. $\square$

There is no Hermitian reference form, assumed grading spectrum, or assumed Lie irreducibility in either conclusion. For arbitrary parabolics in the full theorem the compatibility with the specified native dominant parameter still has to be proved. The prescribed quotient highest-type isomorphism and all selected RIGHT-constituent assertions of External Theorem 2.3 remain unproved.


**Proposition (the original highest vector survives the actual quotient).** Let $T$ be a finite-dimensional compact pair module and suppose that its actual parabolic grading operator is diagonalizable. If $z$ is a grading eigenvalue with maximal real part, every nonzero vector in its eigenspace has nonzero image under the canonical compact opposite-nilradical quotient projection. Neither irreducibility nor a Hermitian form is required.

For an original symplectic compact type of prescribed integral highest weight $\nu$, an actual parabolic with prescribed dominant native grading, and the original bottom-layer Cartan, the same rational quotient therefore has a nonzero vector of weight $\nu$, annihilated by every prescribed positive compact Levi tangent direction.

**Proof.** The proved negative-grading action-relation theorem places the actual nilradical relations strictly below the maximal grading eigenvalue. Independence of distinct eigenspaces gives zero intersection with its eigenspace. For the original symplectic compact type, evaluate the original weight on the prescribed diagonal parameter. The proved original grading theorem supplies diagonalizability and maximality for precisely this eigenvalue. Apply the survival assertion to an original highest vector. The previously proved differential identity of the canonical rational quotient projection preserves its Cartan eigenvector and positive Levi annihilation equations. $\square$

The quotient is the original rational quotient, with its original coaction and canonical projection. Identifying it with the prescribed determinant-twisted Levi type and all selected RIGHT-constituent assertions of External Theorem 2.3 remain open.


**Proposition (rational highest-weight comparison).** For a connected point-separated complex algebraic group with finite-dimensional tangent Lie algebra, every linear map intertwining all algebraic tangent actions is rationally equivariant. A simple rational representation is irreducible under its tangent Lie algebra. Consequently the existing highest-weight uniqueness theorem, under its triangular and negative-eigenvalue hypotheses, gives an isomorphism of the ORIGINAL rational representations sending the specified highest vector to the specified highest vector.

**Proof.** Apply the proved connected Lie-stable-subspace theorem to the graph of the intertwiner in the original rational direct product. Naturality of the two projections gives point equivariance; point separation gives rational equivariance. Apply the same Lie-stable-subspace theorem to a Lie submodule to obtain irreducibility. Rationalize the existing highest-weight isomorphism. $\square$

The triangular hypotheses remain explicit in this general result and are discharged for the actual compact Levi below.


**Proposition (the actual Levi triangular decomposition).** An injective Lie morphism whose image contains the original Cartan inherits the negative and nonnegative triangular sum. If the original root spaces are ordinary weight spaces, its negative inverse-image algebra is spanned by strictly negative adjoint eigenvectors. For the original bottom-layer Cartan, the compact root spaces ARE ordinary weight spaces.

**Proof.** Decompose the original Cartan-stable image and its negative intersection using Mathlib's generalized weight decomposition. A linear left inverse carries those decompositions to the subgroup Lie algebra; on the image it is the actual inverse. The original full-Cartan adjoint action is semisimple by Mathlib, and its restriction to the original compact Lie algebra is semisimple. Mathlib's equality of maximal generalized and ordinary eigenspaces gives the root-space assertion. $\square$


**Theorem (highest-weight uniqueness for the original compact Levi).** For the original bottom-layer Cartan, any two simple rational representations of the original connected compact Levi with the same prescribed Levi highest weight are rationally isomorphic.

**Proof.** The original coordinate restriction is surjective, so its differentiated compact inclusion is injective. The given compact tangent image is finite-dimensional and contains the SAME compact Cartan. Apply the proved inverse-image triangular and negative-eigenspace results. The original highest-vector equations give the SAME scalar on every nonnegative direction. Apply the existing algebraic highest-weight uniqueness theorem and the proved connected-group rational equivariance theorem. $\square$

No equality of rational types, arbitrary intertwiner, or highest-weight uniqueness assumption is supplied as a hypothesis.


**Proposition (original compact grading dominance).** For every original bottom-layer Cartan, positive compact root directions have nonnegative parabolic grading. In particular the grading evaluates nonnegatively on every prescribed positive compact root.

**Proof.** Group the original full root spaces by their evaluation on a Cartan element, using Mathlib's independent adjoint eigenspaces. Positivity for the original full Cartan implies nonnegative parabolic grading by the parabolic's GIVEN adaptedness. The original compact root-space equations and prescribed positive-root compatibility carry positive compact directions into that full positive subspace. Independence of grading eigenspaces excludes a negative grading eigenvalue there. $\square$

This is a deduction from the original hypotheses for every Cartan family; it does not require a native diagonal parameter.


**Theorem (grading of an original compact highest module).** Let an irreducible original compact pair module have a nonzero prescribed highest vector of weight $\mu$. For every original bottom-layer Cartan and parabolic, its actual grading operator is the sum of its eigenspaces, its eigenspace of $\mu(G)$ is nonzero, and every grading eigenvalue has real part at most $\operatorname{Re}\mu(G)$.

**Proof.** The original coroot brackets force the opposite root space of every compact root to be nonzero. Apply the proved positive-root grading dominance to the opposite root to obtain nonpositive grading on negative roots. The original compact root-space equations give homogeneous negative generators. The existing triangular highest-line generation, eigenspace decomposition and nonnegative-lowering bound then give all assertions. Original connectedness supplies Lie irreducibility. $\square$


**Theorem (the prescribed rational compact quotient).** Let $T$ be a finite-dimensional irreducible original compact pair module in any base universe, with a specified nonzero highest vector of weight $\mu$. Let the prescribed original Levi type $\tau$ have highest weight $\xi$, and suppose $\mu=\xi+\operatorname{noncompactShift}$. Then the ACTUAL rational compact opposite-nilradical quotient of $T$ is rationally isomorphic to the original noncompact-determinant twist of $\tau$. The assertion for a canonical original compact type $\delta$ is a direct corollary.

**Proof.** The proved general original highest-grading theorem supplies all spectral hypotheses. Apply the proved rational quotient simplicity and canonical highest-vector survival theorems to the SAME quotient. The actual determinant highest-weight theorem gives the prescribed highest weight on the SAME twisted Levi type. Both original rational representations are simple. Apply highest-weight uniqueness for the original compact Levi. $\square$

The weight relation and highest weights are the prescribed comparison hypotheses. No inducing Harish-Chandra module or selected ambient constituent is constructed. Algebraic positive reference-form existence and selected RIGHT-image signatures remain unproved.


**Theorem (existence of the original compact Levi type).** Let $W$ be a finite-dimensional simple rational representation of the original compact Levi. There exists an irreducible Levi type $\tau$ and a rational linear isomorphism from its coordinate representation to $W$. If $W$ has a highest vector of weight $\mu$ for the original bottom-layer Cartan, $\tau$ has the same highest weight.\n\n**Proof.** Transfer the original coaction through a finite basis. The transfer is rationally equivalent to $W$ and therefore simple: the image of any subcomodule is a subcomodule of $W$, and the equivalence carries zero and the whole space bijectively. The differentiated action intertwines the equivalence, so the inverse image of the prescribed nonzero highest vector has the same Cartan eigenvalues and is annihilated by the same positive Levi tangent directions. $\square$\n\nThis theorem constructs the rational type and highest weight. It does not construct a positive compact Hermitian form or the selected ambient constituent.


**Theorem (the Levi type constructed from the actual quotient).** Let $T$ be a finite-dimensional irreducible original compact pair module with a specified nonzero highest vector of weight $\mu$. For every original bottom-layer Cartan and parabolic, there exist an irreducible compact Levi type $\tau$ and its highest weight $\xi$ such that $\mu=\xi+\operatorname{noncompactShift}$ and the determinant twist of $\tau$ is rationally isomorphic to the ACTUAL compact opposite-nilradical quotient of $T$.

**Proof.** The proved grading theorem and canonical projection give a nonzero highest vector in the actual quotient, and the proved quotient theorem makes it simple. Transfer that rational representation to a coordinate vector space to construct its simple type $\sigma$ with highest weight $\mu$. Set $\tau=\chi^{-1}\otimes\sigma$, where $\chi$ is the actual determinant character, and set $\xi=\mu-\operatorname{noncompactShift}$. The proved inverse-character identity gives $\chi\otimes\tau=\sigma$; the proved determinant highest-weight equivalence gives the highest weight $\xi$. The transferred rational isomorphism identifies the SAME quotient. $\square$

This constructs only the finite-dimensional compact Levi type. It does not construct the inducing Harish-Chandra module, positive compact form or selected ambient constituent.
