"""Check the Section 4 sources using the available ABPTV libraries.

Each checked source is compiled afresh. The report records its hash and
whether it remained unchanged during the check.
"""

from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

sys.stdout.reconfigure(encoding="utf-8")


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
DEFAULT_UPSTREAM = next((LEAN / p["dir"]).resolve() for p in json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf-8"))["packages"] if p["name"] == "LanglandsLean")
MODULES = [
    "SectionFourContents",
    "SectionFourTransfer",
    "SectionFourUnfolding",
    "SectionFourFoldedWeight",
    "SectionFourSymmetricTrace",
    "SectionFourSymplecticRadical",
    "SectionFourSymmetricDeterminant",
    "SectionFourSymplecticGroupCharacter",
    "SectionFourPieriRoots",
    "SectionFourDualPieriRoots",
    "SectionFourPieriOccurrence",
    "SectionFourPieriCompact",
    "SectionFourSymplecticNoncompact",
    "SectionFourSymplecticNeighbors",
    "SectionFourSymplecticCayley",
    "SectionFourSymplecticComplexification",
    "SectionFourSymplecticCartan",
    "SectionFourSymplecticCompactGroup",
    "SectionFourSymplecticRealCompactCoordinates",
    "SectionFourSymplecticPhaseLie",
    "SectionFourSymplecticPhaseCoordinates",
    "SectionFourSymplecticCompactDifferential",
    "SectionFourSymplecticDefiningPoints",
    "SectionFourSymplecticDefiningRepresentation",
    "SectionFourDefiningComodule",
    "SectionFourCompactCoordinateAlgebra",
    "SectionFourCompactDefiningRepresentation",
    "SectionFourScalarSymplecticCoordinates",
    "SectionFourUniversalCompactBlock",
    "SectionFourScalarCompactInverse",
    "SectionFourCompactCoordinateEvaluation",
    "SectionFourCompactCoordinateEquivalence",
    "SectionFourCompactHopfEquivalence",
    "SectionFourCompactPointsEquivalence",
    "SectionFourCompactPointSeparation",
    "SectionFourCompactMatrixAdjoint",
    "SectionFourCompactOriginalAdjoint",
    "SectionFourHomDifferential",
    "SectionFourCompactAdjointDifferential",
    "SectionFourCompactAdjointBracket",
    "SectionFourTangentDualNumbers",
    "SectionFourCompactTangentFaithfulness",
    "SectionFourRationalTangentComplexification",
    "SectionFourRealPointDifferential",
    "SectionFourSymplecticDefiningDifferential",
    "SectionFourZeroReduction",
    "SectionFourLineCharacters",
    "SectionFourSignPieri",
    "SectionFourSignLocalIntegrals",
    "SectionFourSignExteriorIntegrals",
    "SectionFourSignPeriodicIntegrals",
    "SectionFourSignCompactOperator",
    "SectionFourSignCompactMultiplicity",
    "SectionFourSignCoordinateOperator",
    "SectionFourSignPrincipalIntegral",
    "SectionFourSignLieIntegral",
    "SectionFourTwoLineBorel",
    "SectionFourTwoLineIntegral",
    "SectionFourTwoLineMultiplicity",
    "SectionFourCoefficientReflection",
    "SectionFourSineFamilyFormula",
    "SectionFourCoefficientFamily",
    "SectionFourTwoLineFamily",
    "SectionFourCentral",
    "SectionFourCentralCut",
    "SectionFourDeformation",
    "SectionFourPlane",
    "SectionFourPlaneCasimir",
    "SectionFourPlaneFiberSpectrum",
    "SectionFourPlaneNormalization",
    "SectionFourPlaneParabolic",
    "SectionFourPlaneHighestWeight",
    "SectionFourPlaneCompactIntegration",
    "SectionFourPlaneSource",
    "SectionFourPlaneLevi",
    "SectionFourPlaneDetection",
    "SectionFourPlaneIrreducible",
    "SectionFourPlaneWeights",
    "SectionFourPlaneFiberEvaluation",
    "SectionFourPlaneTransition",
    "SectionFourPlaneDerived",
    "SectionFourPlaneMultiplicity",
    "SectionFourPlaneCompactMultiplicity",
    "SectionFourPlaneOpposite",
    "SectionFourPlaneOppositeEvaluation",
    "SectionFourPlaneCompactTransition",
    "SectionFourPlateauSites",
    "SectionFourPlateauSelection",
    "SectionFourPlateauDecomposition",
    "SectionFourPlateauExterior",
    "SectionFourPlateau",
    "SectionFourPlateauBlocks",
    "SectionFourCharacterTwistTransport",
    "SectionFourCharacterTwistTypes",
    "SectionFourCharacterTwistForms",
    "SectionFourPairDeterminantCharacter",
    "SectionFourSelectedTwistTransfer",
    "SectionFourUnitaryDatumTranslation",
    "SectionFourUnitaryInductionTranslation",
    "SectionFourUnitaryInducingCharacter",
    "SectionFourUnitaryCartanCoordinates",
    "SectionFourUnitarySplitReflection",
    "SectionFourUnitaryCartanDeterminant",
    "SectionFourUnitaryDeterminantInduction",
    "SectionFourCharacterDerivedInduction",
    "SectionFourCharacterNormalizedInflation",
    "SectionFourCharacterSuccessiveInduction",
    "SectionFourRestrictedPairCharacter",
    "SectionFourAmbientInductionCharacter",
    "SectionFourDefiningDeterminantSelection",
    "SectionFourUnitaryAmbientUnitarity",
    "SectionFourCompactInfinitesimalMatrix",
    "SectionFourDualNumberTangentLift",
    "SectionFourCompactTangentRange",
    "SectionFourOriginalCartanPair",
    "SectionFourSymplecticLeviRealification",
    "SectionFourSymplecticLeviGroups",
    "SectionFourSymplecticLeviLie",
    "SectionFourSymplecticLeviLevels",
    "SectionFourSymplecticLeviBlocks",
    "SectionFourSymplecticCentralizerUnits",
    "SectionFourSymplecticFormReindex",
    "SectionFourSymplecticZeroRotation",
    "SectionFourSymplecticZeroCentralizer",
    "SectionFourSymplecticFullLevi",
    "SectionFourCompactLeviCoordinateAlgebra",
    "SectionFourCompactLeviCentralizer",
    "SectionFourCompactLeviEvaluation",
    "SectionFourCompactLeviPoints",
    "SectionFourScalarCompactLevi",
    "SectionFourCompactLeviComplexification",
    "SectionFourCompactLeviBlockCoordinates",
    "SectionFourCompactLeviComplexEvaluation",
    "SectionFourCompactLeviComplexPoints",
    "SectionFourCompactBlockUnits",
    "SectionFourCompactFactorBlocks",
    "SectionFourCompactFactorEvaluation",
    "SectionFourCompactFactorEquivalence",
    "SectionFourCompactFactorCoalgebra",
    "SectionFourCompactFactorHopf",
    "SectionFourCompactContragredient",
    "SectionFourCompactFoldedFactor",
    "SectionFourCompactUnitaryCoordinates",
    "SectionFourOriginalDefiningPair",
    "SectionFourOriginalCompactRestriction",
    "SectionFourCompactFactorSeparation",
    "SectionFourOriginalRotationModule",
    "SectionFourOriginalEigenCoordinates",
    "SectionFourSignedSymplecticCayley",
    "SectionFourOriginalPositiveLieCoordinates",
    "SectionFourOriginalPositiveDefiningAction",
    "SectionFourPositiveCompactCompression",
    "SectionFourOriginalPositiveCompactAction",
    "SectionFourOriginalPositiveDeterminant",
    "SectionFourOriginalRealConjugation",
    "SectionFourOriginalUnitaryRealForm",
    "SectionFourOriginalCompactRealConjugation",
    "SectionFourOriginalPairConjugation",
    "SectionFourOriginalDeterminantUnitarity",
    "SectionFourOriginalPhaseCoordinates",
    "SectionFourOriginalContentGrading",
    "SectionFourOriginalContentPartition",
    "SectionFourOriginalNativeDefining",
    "SectionFourOriginalContentLevi",
    "SectionFourOriginalContentFactor",
    "SectionFourOriginalNativeCompact",
    "SectionFourOriginalNativeCompactAction",
    "SectionFourInducingCoefficientComparison",
    "SectionFourFoldedInductionComparison",
    "SectionFourOriginalFoldedTypes",
    "SectionFourOriginalCompactCartan",
    "SectionFourOriginalCompactRoots",
    "SectionFourOriginalCompactCoroots",
    "SectionFourOriginalCompactWeightData",
    "SectionFourOriginalFullCartan",
    "SectionFourOriginalCartanComparison",
    "SectionFourOriginalFullRoots",
    "SectionFourOriginalLowestCartan",
    "SectionFourOriginalCompactRho",
    "SectionFourOriginalShiftedDominance",
    "SectionFourOriginalRealWeights",
    "SectionFourOriginalFullRootSet",
    "SectionFourOriginalFullRho",
    "SectionFourOriginalSignedRho",
    "SectionFourOriginalLowestRho",
    "SectionFourOriginalRhoCoordinates",
    "SectionFourOriginalDominantCone",
    "SectionFourOriginalContentProjection",
    "SectionFourOriginalWeightProjection",
    "SectionFourOriginalProjectionUniqueness",
    "SectionFourOriginalGradedLevi",
    "SectionFourOriginalGradedProjection",
    "SectionFourOriginalParabolicGeometry",
    "LeftTensorComponents",
    "SectionFourOriginalStabilizerCoefficients",
    "SectionFourOriginalCompactStabilizer",
    "SectionFourOriginalGradedCompact",
    "SectionFourOriginalContentParabolic",
    "SectionFourCompactLeviLevelPolynomial",
    "SectionFourCompactLeviLevelCoordinates",
    "SectionFourOriginalCompactConnected",
    "SectionFourOriginalCartanTangent",
    "SectionFourContentLeviDefining",
    "SectionFourContentLeviEigenCoordinates",
    "SectionFourContentLeviFactorAction",
    "SectionFourSupportedSymmetricTrace",
    "SectionFourOriginalNoncompactRadical",
    "SectionFourFoldedNilradicalWeights",
    "SectionFourOriginalNoncompactTrace",
    "SectionFourOriginalCompactTypes",
    "SectionFourOriginalPieriDifferential",
    "SectionFourOriginalPieri",
    "SectionFourContentLeviUnitarity",
    "SectionFourOriginalCommonTwist",
    "SectionFourOriginalTwistWeights",
    "SectionFourPositiveCharacters",
    "SectionFourOriginalPositiveCharacters",
    "SectionFourOriginalTwistHighestWeight",
    "SectionFourSymplecticCoroots",
    "SectionFourSymplecticInvariantForm",
    "SectionFourOriginalInvariantForm",
    "SectionFourOriginalBottomCartan",
    "SectionFourOriginalBottomInput",
    "SectionFourOriginalLowestNorm",
    "SectionFourCentralEigenvalue",
    "SectionFourCentralWeights",
    "SectionFourOriginalCentralSign",
    "SectionFourOriginalTwistLowest",
    "SectionFourOriginalDirectionalTransfer",
    "SectionFourShiftedLowestTransfer",
    "SectionFourReversalSites",
    "SectionFourOriginalShiftedTransfer",
    "SectionFourMatrixBorel",
    "SectionFourMatrixCasimir",
    "SectionFourMatrixRootOperators",
    "SectionFourMatrixVermaFinite",
    "SectionFourMatrixVermaHighest",
    "SectionFourReversalTransport",
    "SectionFourOriginalMatrixHighest",
    "SectionFourMatrixCasimirOrder",
    "SectionFourMatrixHighestComparison",
    "SectionFourMatrixHighestLine",
    "SectionFourMatrixVermaIrreducible",
    "SectionFourGeneralLinearConnected",
    "SectionFourUnitaryReversalSites",
    "SectionFourFoldedReversalSites",
    "SectionFourOriginalTensorDifferential",
    "SectionFourOriginalHighestDominance",
    "SectionFourOriginalReversalTransfer",
    "SectionFourOriginalTangentIntertwiner",
    "SectionFourLocalShiftedSites",
    "SectionFourReductiveHermitianFactors",
    "SectionFourGeneralLinearEvaluation",
    "SectionFourGeneralLinearDifferential",
    "SectionFourOriginalRationalIntegration",
    "SectionFourOriginalRationalOccurrence",
    "SectionFourCompactLeviRealPoints",
    "SectionFourLocalReversalSites",
    "SectionFourReductiveTensorDecomposition",
    "SectionFourOriginalFoldedWitness",
    "SectionFourOriginalLeviCompactRho",
    "SectionFourExplicitLocalReversal",
    "SectionFourReductiveProductHermitian",
    "SectionFourMatrixOpposite",
    "SectionFourMatrixSimpleComplement",
    "SectionFourMatrixSingularLines",
    "SectionFourMatrixHighestModule",
    "SectionFourMatrixRootQuotients",
    "SectionFourMatrixHighestCoefficient",
    "SectionFourMatrixDualPresentation",
    "SectionFourMatrixHighestIntertwiner",
    "SectionFourMatrixTensorOccurrence",
    "SectionFourOriginalPieriTheorem",
    "SectionFourOriginalLemma42Transfer",
    "SectionFourOriginalLocalReversalLowest",
    "SectionFourCoordinateCurveDifferential",
    "SectionFourUnitaryCurveCharacters",
    "SectionFourActualUnitaryWitness",
    "SectionFourReductiveProductWitness",
    "SectionFourTensorHighestFactors",
    "SectionFourActualUnitarySigns",
    "SectionFourUnitaryCompactEvaluation",
    "SectionFourUnitaryHighestDifferential",
    "SectionFourCompactLeviProduct",
    "SectionFourContentLeviProductLie",
    "SectionFourContentLevelProductAxes",
    "SectionFourContentLeviProductCoordinates",
    "SectionFourRationalProductTangent",
    "SectionFourOriginalProductHighestWeight",
    "SectionFourOriginalProductHighestAssembly",
    "SectionFourOriginalContentLocalHighest",
    "SectionFourOriginalCompactPositiveCriterion",
    "SectionFourUnitaryReversalValidity",
    "SectionFourActualUnitaryProductWitness",
    "SectionFourOriginalLocalWeightCoordinates",
    "SectionFourActualUnitaryReversal",
    "SectionFourContentLeviProductForm",
    "SectionFourProductRealConjugation",
    "SectionFourOriginalHighestNativeCriterion",
    "SectionFourOriginalUnitaryProductHighest",
    "SectionFourCoordinatePointPullback",
    "SectionFourOriginalUnitaryWitnessTypes",
    "SectionFourActualUnitaryPredicateTransport",
    "SectionFourSpectatorHighestTensor",
    "SectionFourContentLeviProductCompatibility",
    "SectionFourOriginalLocalReversalTransfer",
    "SectionFourOriginalProductHighestFactors",
    "SectionFourPairCoordinateTransport",
    "SectionFourTangentEquivalenceNaturality",
    "SectionFourCorestrictFiniteMultiplicities",
    "SectionFourOriginalUnitaryTypeOccurrence",
    "SectionFourContentLeviProductModule",
    "SectionFourPairConjugationTransport",
    "SectionFourSemilinearProduct",
    "SectionFourContentLeviProductHermitian",
    "SectionFourOriginalLeviFactorization",
    "SectionFourOriginalUnitaryReversedBase",
    "SectionFourOriginalUnitaryTransfer",
    "SectionFourLemma42Theorem",
    "SectionFourPairFormScaling",
    "SectionFourProductBasePositivity",
    "SectionFourOriginalUnitaryPositivity",
    "SectionFourGradedShiftComparison",
    "SectionFourParabolicCharacterHighest",
    "SectionFourCoarseFoldedWeight",
    "SectionFourFactorFormNormalization",
    "SectionFourParabolicTwistLowest",
    "SectionFourCoarseContentGrading",
    "SectionFourCoarseContentParabolic",
    "SectionFourCoarseBottomLayer",
    "SectionFourTranslatedUnitaryChain",
    "SectionFourGradedDeterminantWeight",
    "SectionFourCoarseSelectedWeights",
    "SectionFourCoarseTwistLowest",
    "SectionFourGradedHighestCriterion",
    "SectionFourGradedProductHighest",
    "SectionFourGradedProductSpectator",
    "SectionFourAdaptedLeviForm",
    "SectionFourCompactRadicalTrace",
    "SectionFourCoarseRhoShift",
    "SectionFourGradedCompactRho",
    "SectionFourCoarseReversalContents",
    "SectionFourCoarseReversalNorm",
    "SectionFourMatrixVermaCartanCharacter",
    "SectionFourMatrixInfinitesimalProjection",
    "SectionFourParabolicCartanProjectionTransport",
    "SectionFourParabolicProductCartanProjection",
    "SectionFourCoarseBottomInput",
    "SectionFourOriginalParabolicTransfer",
    "SectionFourCoarseFactors",
    "SectionFourCoarsePositivity",
    "SectionFourCoarseReversedLowest",
    "SectionFourCoarseFactorNormalization",
    "SectionFourCoarseUnitaryNormalization",
    "SectionFourGradedRhoTrace",
    "SectionFourCoarseUnitaryProductHighest",
    "SectionFourCoarseUnitaryWitnessTypes",
    "SectionFourCoarseOuterRows",
    "SectionFourCoarseDirectionalRows",
    "SectionFourOriginalFactorCartanCoordinates",
    "SectionFourOriginalFactorProductLie",
    "SectionFourOriginalNativeFactorEntries",
    "SectionFourOriginalProductFullCartan",
    "SectionFourOriginalProductCartanLie",
    "SectionFourOriginalNativeFactorCartan",
    "SectionFourParabolicPositiveFactorProjection",
    "SectionFourOriginalProductPositiveRoots",
    "SectionFourOriginalNativeProductFactor",
    "SectionFourParabolicMatrixPositive",
    "SectionFourOriginalNativePositiveMatrix",
    "SectionFourMatrixHeightOrder",
    "SectionFourOriginalNativeOrderedProjection",
    "SectionFourParabolicMatrixSection",
    "SectionFourRankOneCartanEvaluation",
    "SectionFourMatrixCartanReflection",
    "SectionFourMatrixShiftedCharacter",
    "SectionFourCoarseCompactTransfer",
    "SectionFourCoarseLemma42",
    "SectionFourCoarseParameterShift",
    "SectionFourLeviPositiveTrace",
    "SectionFourOriginalNativeOrderedNaturality",
    "SectionFourParabolicMatrixLifts",
    "SectionFourParabolicMatrixDerivedWeights",
    "SectionFourOriginalNativeDerivedWeights",
    "SectionFourParabolicMatrixRootCoroot",
    "SectionFourParabolicMatrixWeylCoroots",
    "SectionFourParabolicMatrixParameterSeparation",
    "SectionFourParabolicMatrixCharacter",
    "SectionFourOriginalNativeOrderedCharacter",
    "SectionFourMatrixLowerTrace",
    "SectionFourParabolicMatrixRho",
    "SectionFourOriginalNativeOrderedRho",
    "SectionFourConnectedEnvelopingCenter",
    "SectionFourMatrixPermutationCenter",
    "SectionFourTensorFactorCharacter",
    "SectionFourCoarseUnitaryNoWitness",
    "SectionFourContentTransformGrading",
    "SectionFourContentTransformInput",
    "SectionFourSignedWeightRoots",
    "SectionFourContentSegmentCoordinates",
    "SectionFourThresholdSelectedDatum",
    "SectionFourCoarseFactorPositiveCartan",
    "SectionFourNativeFactorCartanOrder",
    "SectionFourCoarseFactorParabolic",
    "SectionFourWholeMatrixLeviCharacter",
    "SectionFourWholeMatrixParameterSeparation",
    "SectionFourMatrixCharacterReindex",
    "SectionFourOriginalNativeOrderedParameter",
    "SectionFourCoarseFactorOrderedCharacter",
    "SectionFourOriginalFactorParameterComparison",
    "SectionFourOriginalNativeMatrixGeometry",
    "SectionFourCompactLeviPointConjugation",
    "SectionFourNativeCompactPointConjugation",
    "SectionFourOriginalNativeMatrixCoordinates",
    "SectionFourOriginalNativeParameterComparison",
    "SectionFourUnitaryMatrixCharacterTransport",
    "SectionFourOriginalNativeBlockSpectrum",
    "SectionFourRegularGradingParabolic",
    "SectionFourSiteContentRestriction",
    "SectionFourCoarseSiteContent",
    "SectionFourUnitaryBlockSites",
    "SectionFourUnitaryBlockProgressionContent",
    "SectionFourUnitaryBlockContent",
    "SectionFourOriginalNativeParameterCoordinates",
    "SectionFourSymplecticWeylSpectrum",
    "SectionFourOriginalAmbientParameterSpectrum",
    "SectionFourContentTransformParameterCoordinates",
    "SectionFourCoarseWitnessMargins",
    "SectionFourCoarseBlockContents",
    "SectionFourContentTransformAmbientSpectrum",
    "SectionFourPairCharacterInfinitesimalShift",
    "SectionFourCoarseFullParameterShift",
    "SectionFourCoarseAmbientBlockSpectrum",
    "SectionFourCoarseSelectedSpectralGap",
    "SectionFourChainOuterRows",
    "SectionFourChainDirectionalRows",
    "SectionFourContentChainDirectionalRows",
    "SectionFourUnitaryContentChain",
    "SectionFourGradedCommonCharacter",
    "SectionFourContentTransformTwistLowest",
    "SectionFourContentTransformSelectedWeights",
    "SectionFourContentTransformFactors",
    "SectionFourContentTransformProductHighest",
    "SectionFourContentTransformCompactTransfer",
    "SectionFourContentTransformWitnessTypes",
    "SectionFourContentTransformDirectionalTransfer",
    "SectionFourContentLevelRhoCoefficient",
    "SectionFourContentTransformParameterShift",
    "SectionFourContentLevelDelta",
    "SectionFourContentBoundaryCounting",
    "SectionFourContentChainGrading",
    "SectionFourSiteContentComplement",
    "SectionFourAmbientBoundaryChoice",
    "SectionFourCoarseBoundarySelection",
    "SectionFourContentChainParabolic",
    "SectionFourMatrixParameterPermutation",
    "SectionFourAdaptedNativeBlockSpectrum",
    "SectionFourContentLevelSiteContent",
    "SectionFourContentLevelBlockContents",
    "SectionFourCoarseExteriorBoundary",
    "SectionFourContentChainUnitaryFundamental",
    "SectionFourSmallContentGap",
    "SectionFourParabolicTwistPositivity",
    "SectionFourContentTransformPositivity",
    "SectionFourContentTransformFactorNormalization",
    "SectionFourContentTransformReversalNorm",
    "SectionFourContentTransformReversedLowest",
    "SectionFourContentTransformReversalContents",
    "SectionFourContentTransformShiftedDirectionalTransfer",
    "SectionFourContentTransformSelectedSpectralGap",
    "SectionFourContentTransformUnitaryNormalization",
    "SectionFourContentTransformNoWitness",
    "SectionFourInwardBoundaryRows",
    "SectionFourContentLevelBoundarySelection",
    "SectionFourContentLevelExteriorBoundary",
    "SectionFourContentChainExteriorBound",
    "SectionFourContentChainMargins",
    "SectionFourTranslatedSpectralSeparation",
    "SectionFourContentChainSpectralSeparation",
    "SectionFourRawContentDatum",
    "SectionFourOuterBoundaryRows",
    "SectionFourRectangleBoundaryCounting",
    "SectionFourCoinductionStages",
    "SectionFourContentCompactStages",
    "SectionFourNormalizedStagesInput",
    "SectionFourRelativeNormalizedInduction",
    "SectionFourZuckermanStages",
    "SectionFourRawInwardRows",
    "SectionFourCentralContents",
    "SectionFourCentralCharacters",
    "SectionFourCentralPartition",
    "SectionFourCentralExterior",
    "SectionFourCentralExteriorEmbedding",
    "SectionFourCentralCompactDefining",
    "SectionFourCentralCompactDifferential",
    "SectionFourCentralExteriorRational",
    "SectionFourCentralCompactSigns",
    "SectionFourCentralSelectedWeight",
    "SectionFourRawParallelogramSignature",
    "SectionFourRawParallelogramExclusion",
    "SectionFourRawRectangleSignature",
    "SectionFourContentChainInteriorBound",
    "SectionFourContentChainBound",
    "SectionFourContentStagesRadical",
    "SectionFourNestedCompactDegree",
    "SectionFourNestedRelativeDegree",
    "SectionFourUnitaryBlockSpectralCenters",
    "SectionFourRectangleNeighbour",
    "SectionFourRectangleBoundaryRows",
    "SectionFourRectangleWitnessChoice",
    "SectionFourRawContentParity",
    "SectionFourRaisedPairStrict",
    "SectionFourContentLevelUnitaryRealization",
    "SectionFourRawSmallContentExclusion",
    "SectionFourDerivedCentralScalars",
    "SectionFourZuckermanCentralAction",
    "SectionFourConstantCompactLevi",
    "SectionFourRationalTangentFixed",
    "SectionFourCompactLeviTangentFixed",
    "SectionFourOriginalLeviCenterFixed",
    "SectionFourContentStagesAmbient",
    "SectionFourContentStagesLie",
    "SectionFourContentStagesParabolic",
    "SectionFourContentStagesAdjoint",
    "SectionFourContentStagesRelativeData",
    "SectionFourContentTransformStages",
    "SectionFourContentTransformDegree",
    "SectionFourZeroFactorWeights",
    "SectionFourRelativeLowestTypeCorrespondence",
    "SectionFourContentStagesRelativeRoots",
    "SectionFourContentStagesRelativeSelection",
    "SectionFourPacketStagesCorrespondence",
    "SectionFourReductiveCentralProjection",
    "SectionFourOrdinaryRootCentralProjection",
    "SectionFourNestedRelativeTriangular",
    "SectionFourNestedRelativeGrading",
    "SectionFourNestedRelativePBW",
    "SectionFourPBWCenterProjection",
    "SectionFourNestedRelativeCenterProjection",
    "SectionFourNestedRelativeCoinductionCharacter",
    "SectionFourNestedRelativeCartanProjection",
    "SectionFourNestedRelativeCharacters",
    "SectionFourFilteredDeterminant",
    "SectionFourRationalSumDeterminant",
    "SectionFourContentStagesRadicalSplit",
    "SectionFourZeroSignCoordinates",
    "SectionFourGroupAlgebraWeights",
    "SectionFourZeroFineOccurrence",
    "SectionFourZeroSplitParabolic",
    "SectionFourZeroSplitPair",
    "SectionFourZeroLeviPair",
    "SectionFourZeroFactorAxes",
    "SectionFourEnvelopingFiniteTransport",
    "SectionFourPairCoordinateHarishChandra",
    "SectionFourProductWeightCost",
    "SectionFourDiagonalLie",
    "RationalExteriorCharacters",
    "FiniteOrderPairCharacters",
    "SectionFourCentralRationalCharacters",
    "SectionFourCentralFineCharacters",
    "ExternalOrdinaryInduction",
    "SectionFourCentralPrincipalSeries",
    "SectionFourCentralPlaneWeights",
    "CartanInducedRankOne",
    "SectionFourProductFirstHighest",
    "SectionFourOrderedProductHighest",
    "SectionFourProductTypeOccurrence",
    "SectionFourZeroFactorTypes",
    "SectionFourOriginalCompactHighestCriterion",
    "SectionFourZeroGradePair",
    "SectionFourZeroGradeTransport",
    "SectionFourZeroPrescribedWeight",
    "SectionFourChainCoordinateBounds",
    "SectionFourSelectedFactorCharacterSpectrum",
    "SectionFourContentStagesNormalizedCharacter",
    "SectionFourContentStagesSelectedCompatibility",
    "SectionFourContentStagesSelectedCharacter",
    "SectionFourZeroLeviHarishChandra",
    "SectionFourZeroFibreCompactParameter",
    "SectionFourZeroFibreSignedOrder",
    "SectionFourRelativeFullRho",
    "SectionFourContentStagesFullCartan",
    "SectionFourContentStagesRho",
    "SectionFourZeroSplitProjection",
    "SectionFourScalarPairCharacter",
    "SectionFourZeroPrincipalNormalization",
    "SectionFourZeroSplitCharacters",
    "SectionFourZeroSplitCartan",
    "SectionFourZeroPrincipalData",
    "RealMixedCartan",
    "SectionFourCentralMixedCartan",
    "SectionFourCentralSplitSpace",
    "SectionFourCentralSplitDimension",
    "ExternalRankOneDiscreteSeries",
    "SectionFourCentralCircle",
    "SectionFourCentralLineDatum",
    "RealSplitCentralizer",
    "SplitCompactCentralizer",
    "SplitAxisMultiplicities",
    "SplitDeterminantParameters",
    "OrdinaryCohomologicalComparison",
    "OrdinaryComparisonGeometry",
    "OrdinaryInductionGeometry",
    "ExternalDiscreteSeriesInduction",
    "SectionFourZeroFactorCartan",
    "SectionFourOriginalPositiveCartanMap",
    "SectionFourZeroFactorPositive",
    "SectionFourPositiveRootTrace",
    "SectionFourZeroFactorRho",
    "SectionFourZeroFactorParameterCoordinates",
    "SectionFourPositiveFactorCharacter",
    "SectionFourZeroFactorCharacter",
    "SectionFourCorestrictCompactHighest",
    "SectionFourZeroInverseHighestType",
    "SectionFourZeroCompactHighest",
    "SectionFourZeroGradeCoordinates",
    "SectionFourZeroContentHighExponent",
    "SectionFourContentThresholdSupport",
    "SectionFourOriginalSelectedAmbientSpectrum",
    "SectionFourContentChainAxisBounds",
    "SectionFourContentChainThresholdBounds",
    "SectionFourThresholdGoodRangeContradiction",
    "SectionFourZeroFactorInclusion",
    "SectionFourZeroFactorLowest",
    "SectionFourSelectedZeroFactor",
    "SectionFourSelectedZeroPrincipalData",
    "SectionFourProposition43Theorem",
    "SectionFour",
]

DRAFT_MODULES = [
    "SectionFourCentralCompactProjection",
    "SectionFourCentralCartanDecomposition",
    "SectionFourCentralComplexSplitCentralizer",
    "SectionFourCentralJointWeights",
    "SectionFourCentralLeviCartan",
    "SectionFourCentralThetaCartan",
    "SectionFourCentralCommonCartan",
    "SectionFourCentralOrdinaryRootReality",
    "SectionFourCentralOriginalCartanGeometry",
    "SectionFourCentralOriginalSplitProjection",
    "SectionFourCentralParabolicRootSign",
    'SectionFourPlaneConstructedTransition',
    'SectionFourPlaneLowestCircle',
    'SectionFourPlaneLowestCircleTransition',
    'SectionFourPlaneOriginalReflection',
    'SectionFourPlaneOriginalSourceMultiplicity',
    'SectionFourPlaneOriginalSourceOccurrence',
    'SectionFourPlaneOriginalTargetMultiplicity',
    'SectionFourPlaneSourceMultiplicity',
    'SectionFourPlaneTargetDifferential',
    'SectionFourPlaneCircleIntegration',
    'SectionFourPlaneOriginalCircleDifferential',
    'SectionFourPlaneOriginalFibreSource',
    'SectionFourPlaneOriginalSourceCartan',
    "SectionFourPlaneCompactPlaneEquiv",
    "SectionFourPlaneCompactPlaneSection",
    "SectionFourPlaneNormalizedTransition",
    "SectionFourPlaneOriginalActions",
    "SectionFourPlaneOriginalCircle",
    "SectionFourPlaneSourceCoefficient",
    "SectionFourPlaneSourceMap",
    'SectionFourPlaneOriginalHarishChandra',
    "SectionFourPlaneOriginalCompactGroup",
    "SectionFourPlaneOriginalCompactInduction",
    "SectionFourPlaneOriginalCompactIntersection",
    "SectionFourPlaneOriginalTangentSum",



    'SectionFourContentStagesDeterminant',
    'SectionFourPlaneOriginalOpposite',

    'SectionFourContentStagesProjection',
    'SectionFourPlaneOriginalCompact',
    'SectionFourPlaneOriginalCovariance',
    'SectionFourPlaneOriginalSource',
    'SectionFourZeroLeviForm',

    'SectionFourPlaneOriginalEvaluation',
    'SectionFourPlaneOriginalInducing',
    'SectionFourPlaneOriginalNormalization',
    'SectionFourPlaneOriginalParabolic',
    'SectionFourLocalTransitions',
    'SectionFourPlaneOriginalTransition',
    "SectionFourPlaneTargetRepresentation",
    "SectionFourPlaneInducedTransition",
    'SectionFourPlaneInducedEvaluation',










    "SectionFourOriginalUnitaryReversalTransfer",




    "SectionFourPlaneCompactSource",
    "SectionFourPlaneCompactDifferential",
    "SectionFourPlaneCompactLie",
]


def lean_public_theorem_names(source):
    """Read theorem names outside nested comments and string literals."""
    cleaned = []
    i, depth = 0, 0
    quoted = line_comment = False
    while i < len(source):
        ch = source[i]
        pair = source[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                cleaned.extend("  ")
                i += 2
                continue
            if pair == "-/":
                depth -= 1
                cleaned.extend("  ")
                i += 2
                continue
            cleaned.append("\n" if ch == "\n" else " ")
        elif line_comment:
            cleaned.append("\n" if ch == "\n" else " ")
            if ch == "\n":
                line_comment = False
        elif quoted:
            cleaned.append("\n" if ch == "\n" else " ")
            if ch == "\\" and i + 1 < len(source):
                cleaned.append("\n" if source[i + 1] == "\n" else " ")
                i += 2
                continue
            if ch == '"':
                quoted = False
        elif pair in ("/-", "--"):
            depth = int(pair == "/-")
            line_comment = pair == "--"
            cleaned.extend("  ")
            i += 2
            continue
        elif ch == '"':
            quoted = True
            cleaned.append(" ")
        else:
            cleaned.append(ch)
        i += 1
    return re.findall(r"^[ \t]*(?:@\[[^\]]*\]\s*)?theorem ([\w.']+)",
                      "".join(cleaned), re.M)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("modules", nargs="*", default=MODULES)
    parser.add_argument("--upstream", type=Path, default=DEFAULT_UPSTREAM)
    parser.add_argument("--axioms", action="store_true")
    parser.add_argument("--axioms-only", action="store_true",
                        help="Check declarations after verifying all current source reports.")
    args = parser.parse_args()
    upstream = args.upstream.resolve()
    paths = [LEAN / ".lake/build/lib/lean", upstream / ".lake/build/lib/lean",
             upstream / "vendor/lie-integration/.lake/build/lib/lean"]
    for packages in (LEAN / ".lake/packages", upstream / ".lake/packages"):
        if packages.is_dir():
            paths += sorted(p / ".lake/build/lib/lean" for p in packages.iterdir()
                            if p.is_dir() and p.name != "LanglandsLean")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    report_dir = ROOT / "tmp/section-four-checks"
    report_dir.mkdir(parents=True, exist_ok=True)
    reports = []
    if args.axioms_only:
        for module in MODULES:
            source = LEAN / "ClassicalFPP" / f"{module}.lean"
            report_path = report_dir / f"{module}.json"
            if not report_path.exists():
                parser.error(f"Missing current successful source report: {module}")
            report = json.loads(report_path.read_text(encoding="utf-8"))
            if (report.get("exit_code") != 0 or not report.get("source_unchanged") or
                    report.get("source_sha256") != hashlib.sha256(source.read_bytes()).hexdigest()):
                parser.error(f"Source needs checking before --axioms-only: {module}")
    for module in ([] if args.axioms_only else args.modules):
        if module not in MODULES + DRAFT_MODULES:
            parser.error(f"Unknown Section 4 module: {module}")
        source = LEAN / "ClassicalFPP" / f"{module}.lean"
        digest = hashlib.sha256(source.read_bytes()).hexdigest()
        output = LEAN / ".lake/build/lib/lean/ClassicalFPP" / f"{module}.olean"
        log_path = report_dir / f"{module}.log"
        with log_path.open("w", encoding="utf-8") as log:
            result = subprocess.run(["lean", "-j", "2", str(source), "-o", str(output)],
                                    cwd=LEAN, env=env, stdout=log, stderr=subprocess.STDOUT)
        log_text = log_path.read_text(encoding="utf-8", errors="replace")
        sorry_declarations = "declaration uses `sorry`" in log_text
        checked_exit_code = result.returncode or int(sorry_declarations)
        entry = dict(module=f"ClassicalFPP.{module}", exit_code=checked_exit_code,
                     lean_exit_code=result.returncode, sorry_declarations=sorry_declarations,
                     source_sha256=digest,
                     source_unchanged=digest == hashlib.sha256(source.read_bytes()).hexdigest(),
                     log=str(log_path.relative_to(ROOT)))
        reports.append(entry)
        (report_dir / f"{module}.json").write_text(json.dumps(entry, indent=2) + "\n", encoding="utf-8")
        (report_dir / "sources.json").write_text(json.dumps(reports, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(entry), flush=True)
        if checked_exit_code:
            print(log_text, flush=True)
            raise SystemExit(checked_exit_code)
    if args.axioms or args.axioms_only:
        declarations = []
        source_hashes = {}
        for module in MODULES:
            source = LEAN / "ClassicalFPP" / f"{module}.lean"
            source_hashes[module] = hashlib.sha256(source.read_bytes()).hexdigest()
            namespace = "ClassicalFPP.SectionFour.RealPlane" if module.startswith("SectionFourPlane") else "ClassicalFPP.SectionFour"
            for name in lean_public_theorem_names(source.read_text(encoding="utf-8")):
                theorem_namespace = namespace
                if module == "OrdinaryCohomologicalComparison":
                    theorem_namespace = "ClassicalFPP.OrdinaryInduction.ComparisonData"
                if module == "OrdinaryComparisonGeometry":
                    theorem_namespace = "ClassicalFPP.OrdinaryInduction.SRV.CartanGeometry"
                if module == "OrdinaryInductionGeometry":
                    theorem_namespace = "ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry"
                if module == "ExternalDiscreteSeriesInduction":
                    theorem_namespace = "ClassicalFPP.OrdinaryInduction.SRV.HalfRootData"
                if module == "RealMixedCartan":
                    theorem_namespace = "ClassicalFPP.RealMixedCartan"
                if module == "RationalExteriorCharacters":
                    theorem_namespace = "ClassicalFPP.RationalComodule"
                if module in {"ExternalOrdinaryInduction", "ExternalRankOneDiscreteSeries", "SplitCompactCentralizer"}:
                    theorem_namespace = "ClassicalFPP.OrdinaryInduction"
                    if name in {"parameterWeight_coordinates", "exists_actual_split_parameter_absoluteSpectrum"}:
                        theorem_namespace += ".ZeroFinePrincipalData"
                if module == "CartanInducedRankOne":
                    theorem_namespace = "ClassicalFPP.OrdinaryInduction.RankOneCartan"
                if module == "SectionFourReductiveHermitianFactors":
                    theorem_namespace = "ClassicalFPP.GKModule"
                    if name != "pair_factor_invariantHermitianForm":
                        theorem_namespace += ".InvariantHermitianForm"
                if module in {"SectionFourActualUnitaryWitness", "SectionFourActualUnitaryPredicateTransport"}:
                    theorem_namespace = "ClassicalFPP.UnitarySignatureContext"
                if module == "SectionFourCoinductionStages":
                    theorem_namespace = "ClassicalFPP.GKModule"
                if module == "SectionFourNormalizedStagesInput":
                    theorem_namespace = "ClassicalFPP.BottomLayerInput"
                if module == "SectionFourDerivedCentralScalars":
                    theorem_namespace = "ClassicalFPP.RightDerived"
                if module == "SectionFourZuckermanCentralAction":
                    theorem_namespace = "ClassicalFPP.GKModule"
                if module == "SectionFourNestedRelativeDegree" and name != "parabolic_compactLevi_inclusion_range":
                    theorem_namespace = "ClassicalFPP.SectionFour.NestedNormalizedParabolicData"
                declarations.append(f"{theorem_namespace}.{name}")
        source = report_dir / "Axioms.lean"
        source.write_text("import ClassicalFPP.SectionFour\n\n" + "\n".join(
            f"#print axioms {name}" for name in declarations) + "\n", encoding="utf-8")
        log_path = report_dir / "axioms.log"
        with log_path.open("w", encoding="utf-8") as log:
            result = subprocess.run(["lean", "-j", "2", str(source)], cwd=LEAN, env=env,
                                    stdout=log, stderr=subprocess.STDOUT)
        text = log_path.read_text(encoding="utf-8", errors="replace")
        axioms = sorted({a.strip() for block in re.findall(
            r"depends on axioms:\s*\[([^\]]*)\]", text, re.S) for a in block.split(",") if a.strip()})
        unchanged = all(hashlib.sha256((LEAN / "ClassicalFPP" / f"{module}.lean").read_bytes()).hexdigest()
                        == digest for module, digest in source_hashes.items())
        report = dict(exit_code=result.returncode, declarations_checked=len(declarations), axioms=axioms,
                      sorryAx="sorryAx" in text, current_sources_unchanged=unchanged,
                      source_sha256=source_hashes, declaration_names=declarations)
        (report_dir / "axioms.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(json.dumps({k: v for k, v in report.items()
                          if k not in {"source_sha256", "declaration_names"}}), flush=True)
        if (result.returncode or not unchanged or report["sorryAx"] or
                set(axioms) - {"propext", "Classical.choice", "Quot.sound"}):
            print(text, flush=True)
            raise SystemExit(1)


if __name__ == "__main__":
    main()
