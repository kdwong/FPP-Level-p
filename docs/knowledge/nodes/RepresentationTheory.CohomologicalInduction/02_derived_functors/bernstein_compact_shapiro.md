---
id: classical_fpp.bernstein_compact_shapiro
title: Compact multiplicities and Shapiro comparison
kind: theorem
status: formalized
primary_topic: RepresentationTheory.CohomologicalInduction
topics:
- RepresentationTheory.CohomologicalInduction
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
    locator: ClassicalFPP.Representations.finiteDualSubalgebraInvariantsEquiv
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
  - artifact: proof-classicalfpp-compactcoefficientinvariance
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
  - artifact: proof-algebraicfpp-hcbottomlayer
    locator: ClassicalFPP.ABPTV.fullParabolic_bottomLayer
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
    locator: ClassicalFPP.Representations.hermitianTransposeCochainIso_naturality
  - artifact: proof-classicalfpp-hermitianexttranspose
    locator: ClassicalFPP.Representations.hermitianExtTransposeEquiv_mk₀
  - artifact: proof-classicalfpp-hermitianextnaturality
    locator: ClassicalFPP.Representations.hermitianExtTransposeEquiv_naturality_left
  - artifact: proof-classicalfpp-hermitianextresolutionindependence
    locator: ClassicalFPP.Representations.hermitianExtTransposeEquiv_resolution
  - artifact: proof-classicalfpp-hermitianextcomplexcocycles
    locator: ClassicalFPP.Representations.exists_hermitianExtTranspose_complex_cocycle
  - artifact: proof-classicalfpp-bernsteinzuckermanhermitiancocycles
    locator: ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_hermitian_cocycles
  - artifact: proof-classicalfpp-derivedhermitiantransposeevaluation
    locator: ClassicalFPP.PairHecke.exists_bernsteinDerivedFormMap_compactType_transpose
  - artifact: proof-classicalfpp-hermitianextscalars
    locator: ClassicalFPP.Representations.hermitianExtTransposeEquiv_smul
  - artifact: proof-classicalfpp-derivedhermitianextreciprocity
    locator: ClassicalFPP.PairHecke.derivedHermitianExtEvaluation_formMap
  - artifact: proof-classicalfpp-bernsteinzuckermanhermitiancocycles
    locator: ClassicalFPP.ProperThetaStableParabolic.exists_bernsteinZuckermanMiddle_determinant_ext_pairing
  - artifact: proof-classicalfpp-pairhermitiantensortranspose
    locator: ClassicalFPP.Representations.tensorHermitianTranspose_evaluation
  - artifact: proof-classicalfpp-pairhermitiantensorequiv
    locator: ClassicalFPP.Representations.tensorHermitianTransposeAddEquiv
  - artifact: proof-classicalfpp-hermitiantensorcochains
    locator: ClassicalFPP.Representations.tensorHermitianCochainIso_evaluation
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
    locator: ClassicalFPP.Representations.tensorHermitianTranspose_precompose_factor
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
    locator: ClassicalFPP.Representations.hermitianProjectiveHomologyIsoExt_connecting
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
    locator: ClassicalFPP.Representations.hermitianInjectiveHomologyIsoExt_connecting
  - artifact: proof-classicalfpp-hermitiancochaincoefficientnaturality
    locator: ClassicalFPP.Representations.hermitianExtTransposeEquiv_resolution_apply
  - artifact: proof-classicalfpp-hermitiancochainconnecting
    locator: ClassicalFPP.Representations.hermitianTransposeConnecting_naturality
  - artifact: proof-classicalfpp-hermitianextconnecting
    locator: ClassicalFPP.Representations.hermitianExtTransposeEquiv_extClass_comp
  - artifact: proof-classicalfpp-pairtensorcoefficientfunctor
    locator: ClassicalFPP.Representations.tensorCoefficientComplexFunctor_map_shortExact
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
    locator: ClassicalFPP.Representations.hermitianProjectiveConnecting_surjective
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
    locator: ClassicalFPP.Representations.exists_zuckermanDerivedHomIso_inverse_cocycle
  - artifact: proof-classicalfpp-hermitianextinversecocycles
    locator: ClassicalFPP.Representations.exists_hermitianExtTranspose_inverse_complex_cocycle
  - artifact: proof-classicalfpp-derivedhermitianextcycleevaluation
    locator: ClassicalFPP.PairHecke.derivedHermitianExtEvaluation_extMk_eventually
lean:
  repository: fpp
  modules:
  - ClassicalFPP.CompactQuotientLeviExistence
  - ClassicalFPP.LeviCompactTypeExistence
  - ClassicalFPP.BernsteinCompactShapiro
  declarations:
  - ClassicalFPP.BottomLayerCartan.compactPair_exists_determinantUntwistedLeviType
  - ClassicalFPP.BottomLayerCartan.exists_leviCompactType_of_simple_highest
  - ClassicalFPP.PairHecke.bernsteinCompactHomIsoDerivedCoinvariant
  - ClassicalFPP.PairHecke.bernsteinCompactHomIsoInducedDerivedCoinvariant
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Compact multiplicities and Shapiro comparison

Compact evaluation and the relative complex compute the multiplicity of a compact type in derived Bernstein induction. The induction comparison is made on the induced relative coinvariants. It retains the determinant twist on the inducing module.

## Lean verification

[`compactPair_exists_determinantUntwistedLeviType`](../../../../../lean/ClassicalFPP/CompactQuotientLeviExistence.lean#L61) · [`exists_leviCompactType_of_simple_highest`](../../../../../lean/ClassicalFPP/LeviCompactTypeExistence.lean#L64) · [`bernsteinCompactHomIsoDerivedCoinvariant`](../../../../../lean/ClassicalFPP/BernsteinCompactShapiro.lean#L42) · [`bernsteinCompactHomIsoInducedDerivedCoinvariant`](../../../../../lean/ClassicalFPP/BernsteinCompactShapiro.lean#L69)

[Detailed supporting calculations in the previous edition](https://github.com/kdwong/FPP-Level-p/blob/a154e110e38b134a0390572b1a9e6cd74979d71c/docs/knowledge/nodes/ClassicalFPP.Foundations/bernstein_compact_shapiro.md)
