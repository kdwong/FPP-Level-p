---
id: classical_fpp.result_4_5
title: Proposition 4.5 — Detection on a moving sign line
kind: proposition
status: proved
primary_topic: ClassicalFPP.Section04
topics:
- ClassicalFPP.Section04
uses:
- classical_fpp.result_3_8
- classical_fpp.result_3_10
- classical_fpp.result_3_12
- classical_fpp.result_4_3
- classical_fpp.result_4_4
source:
  spans:
  - artifact: classical-fpp-revised
    locator: p. 13, Proposition 4.5
generality:
  reviewed: true
  prompt: Which hypotheses and identifications are required?
  verdict: The prescribed ordinary quotient is chosen before testing whether a sign line moves. In either orientation
    a moving sign line gives indefiniteness on the original first noncompact level. The result uses the supplied
    bottom-layer, classification and unitary inputs, and four explicit assumptions for the normalized operators
    and tempered decompositions.
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionFourProposition45Proof
  declarations:
  - ClassicalFPP.SectionFour.original_proposition45
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Detection on a moving sign line

**Statement.** Let $G=\mathrm{Sp}(2n,\mathbb R)$ and $K=U(n)$. Let $X$ be an irreducible Hermitian Harish-Chandra module with dominant real infinitesimal character $\Lambda$, admitting no realization by weakly good cohomological induction from a proper $\theta$-stable parabolic. Write $X_{\leq\mathfrak p}$ for the sum of the full isotypic spaces of the lowest $K$-types $V_\mu$ of $X$ and of the constituents of $V_\mu\otimes\mathfrak p$ occurring in $X$. Normalize the invariant form to be positive on $X_{\leq\mathfrak p}$. Choose an absolute spectral gap $(\ell,h)$ with $0\leq\ell<h-1$, $h$ an absolute spectral coordinate, and no absolute spectral coordinate strictly between $\ell$ and $h$. In the central datum of [[node:classical_fpp.result_4_4|Lemma 4.4]] the lowest weight is $\mu^0=(1^{s+j},0^b,(-1)^s)$, with $s$ discrete series planes of lowest circle degree two, $j$ sign lines and $b$ trivial lines. Move all lines with nonnegative exponent $x_i\geq h$ by the same $v\geq0$. If these include a sign line, $\tau_-=(1^{s+j-1},0^b,(-1)^{s+1})$ satisfies the multiplicity, Hermiticity, detection and injectivity hypotheses of [[node:classical_fpp.result_3_12|Theorem 3.12]] and its ambient dominance and occurrence condition (3.3).

**Proof.**

1. On the dual tensor of two exterior powers, wedge the same moving sign axis into each factor. The resulting nonzero summands have distinct axis supports.
2. Bound exchange degrees by two and check the end and parity thresholds. Restore the exterior shift and check horizontal-strip removal. $\square$

**Scope.** The prescribed ordinary quotient is chosen before testing whether a sign line moves. In either orientation a moving sign line gives indefiniteness on the original first noncompact level. The result uses the supplied bottom-layer, classification and unitary inputs, and four explicit assumptions for the normalized operators and tempered decompositions.

**Existing declarations.** `ClassicalFPP.SectionFour.centralSign_deformationDetection_of_planeInducingDatum`, `ClassicalFPP.SectionFour.zeroSign_deformationDetection_of_principalInducingDatum`, `ClassicalFPP.SectionFour.originalRealCompact_finrankHom_eq`, `ClassicalFPP.SectionFour.originalRealCompact_isotypic_eq`, `ClassicalFPP.SectionFour.originalRealCompact_tensor_isotypic_eq`, `ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry.outer_exists_compactRealization`, `ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry.outer_exists_smoothCompactHomEquiv`, `ClassicalFPP.OrdinaryInduction.NormalizedData.parameterEvaluation_eq_smoothCompactLieEvaluation`, `ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry.detectsInSmoothCompact_of_matchedTensorAction`, `ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry.outerRealParabolic_complexification`, `ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry.outerRealParabolic_tangent_sum`, `ClassicalFPP.CompactSections.compactInducedLieAction_affine`, `ClassicalFPP.SectionFour.smoothCompactDirection_detects_of_evaluatedDifference`, `ClassicalFPP.SectionFour.centralMovingLineGrading_eq_realSplit`, `ClassicalFPP.SectionFour.centralMovingLineLevi_contains_original`, `ClassicalFPP.SectionFour.centralMovingBlockTrace_zero_on_derived`, `ClassicalFPP.SectionFour.centralAmbientMovingLineDirection_zero_on_derived`, `ClassicalFPP.SectionFour.centralMovingLineParabolic_eq_nonnegativeAdjoint`, `ClassicalFPP.SectionFour.centralMovingLineLevi_eq_flagLevi`, `ClassicalFPP.SectionFour.centralMovingLineLeviProjection_retraction`, `ClassicalFPP.SectionFour.centralMovingLineLeviProjection_ker`, `ClassicalFPP.SectionFour.centralMovingLineParabolic_realMatrix`, `ClassicalFPP.SectionFour.centralRealSplitFlagParabolic_le_moving`, `ClassicalFPP.SectionFour.centralRealSplitFlagParabolic_eq_of_movingLineAddition`, `ClassicalFPP.SectionFour.centralRealSplitFlagParabolic_le_moving_of_plane_bound`, `ClassicalFPP.SectionFour.centralMovingLogAbsDet_eq_zero_of_orthogonal`, `ClassicalFPP.SectionFour.centralMovingPositiveRestriction_trace`, `ClassicalFPP.SectionFour.centralMovingLogAbsDet_hasDerivAt_curve`, `ClassicalFPP.SectionFour.exists_centralRealSplitFlagExponential`, `ClassicalFPP.SectionFour.centralMovingTwist_eq_one_of_orthogonal`, `ClassicalFPP.SectionFour.centralMovingTwist_hasDerivAt_exponential`, `ClassicalFPP.SectionFour.centralMovingTwist_matches_ordinaryDifferential`, `ClassicalFPP.SectionFour.centralOrdinaryGrading_exists_realSplit`, `ClassicalFPP.SectionFour.centralOrdinaryParabolic_eq_splitFlag`, `ClassicalFPP.SectionFour.centralOrdinaryParabolic_exists_flagExponential`, `ClassicalFPP.SectionFour.centralOrdinaryFlag_restrictedTwist_differential`, `ClassicalFPP.SectionFour.centralRealSplitFlagParabolic_le_of_signedComparisons`, `ClassicalFPP.SectionFour.centralCommonCartan_traceForm_coordinates`, `ClassicalFPP.SectionFour.centralCommonCartan_coroot_coordinates`, `ClassicalFPP.SectionFour.centralOrdinaryGrading_strict_of_parameterRow`, `ClassicalFPP.SectionFour.centralOrdinaryFlag_le_parameterFlag`, `ClassicalFPP.SectionFour.centralOrdinaryFlag_le_moving_of_parameterCutoff`, `ClassicalFPP.SectionFour.centralOrdinaryParameterRow_line`, `ClassicalFPP.SectionFour.centralOrdinaryParameterRow_plane`, `ClassicalFPP.SectionFour.centralOrdinaryParameterRow_eq_factorExponent`, `ClassicalFPP.SectionFour.centralOrdinaryFlag_le_moving_of_plane_bound`, `ClassicalFPP.SectionFour.centralOrdinaryFlag_twist_differential_of_plane_bound`, `ClassicalFPP.SectionFour.centralOrdinaryFactorExponent_add_movingLineDirection`, `ClassicalFPP.SectionFour.centralOrdinaryParameterRow_add_movingLineDirection`, `ClassicalFPP.SectionFour.exteriorPieriOperator_natural`, `ClassicalFPP.SectionFour.signPieriOperator_moving_value_ne_zero`, `ClassicalFPP.SectionFour.rankOne_integral_determines_weight`, `ClassicalFPP.SectionFour.even_low_degree_rankOne_integral_injective`, `ClassicalFPP.SectionFour.odd_low_degree_rankOne_integral_injective`, `ClassicalFPP.SectionFour.bounded_degree_two_fourier_moment_ne_zero`, `ClassicalFPP.SectionFour.signExteriorCompact_rotation_eigenbasis`, `ClassicalFPP.SectionFour.signExteriorCompact_rankOne_integral_injective`, `ClassicalFPP.SectionFour.rankOne_integral_precomp`, `ClassicalFPP.SectionFour.rankOne_integral_injective_of_quotient`, `ClassicalFPP.SectionFour.periodic_level_two_rankOne_integral_injective`, `ClassicalFPP.SectionFour.rankOne_integral_fixes_minimal_weights`, `ClassicalFPP.SectionFour.exists_signCompact_normalized_integral`, `ClassicalFPP.SectionFour.signCompactIntegral_coefficient_identity`, `ClassicalFPP.SectionFour.signCompactIntegral_multiplicity_injective`, `ClassicalFPP.SectionFour.exists_signCompact_integral_with_injective_multiplicities`, `ClassicalFPP.SectionFour.signCoordinate_half_turn_mem`, `ClassicalFPP.SectionFour.signCoordinate_signed_conjugation`, `ClassicalFPP.SectionFour.exists_signCoordinate_operator_injective_on_exterior_multiplicities`, `ClassicalFPP.SectionFour.exists_signPrincipal_normalized_compact_integral`, `ClassicalFPP.SectionFour.exists_signPrincipal_normalized_Lie_integral`, `ClassicalFPP.SectionFour.exists_twoLineBorelCoordinates`, `ClassicalFPP.SectionFour.twoLineBorel_tangent_decomposition`, `ClassicalFPP.SectionFour.twoLineBorel_log_differentials`, `ClassicalFPP.SectionFour.twoLineCentralTangent_adjoint_fixed`, `ClassicalFPP.SectionFour.twoLine_log_trivial_on_compact_intersection`, `ClassicalFPP.SectionFour.exists_twoLine_normalized_Lie_integral`, `ClassicalFPP.SectionFour.twoLinePrincipalIntegral_multiplicity_injective`, `ClassicalFPP.SectionFour.exists_twoLine_normalized_intertwiner_injective`, `ClassicalFPP.SectionFour.coefficientReflection_involutive`, `ClassicalFPP.SectionFour.evenCompactIntegral_scaled_formula`, `ClassicalFPP.SectionFour.oddCompactIntegral_formula`, `ClassicalFPP.SectionFour.evenCoefficientFamily_isNormalized`, `ClassicalFPP.SectionFour.oddCoefficientFamily_isNormalized`, `ClassicalFPP.SectionFour.evenCoefficientFamily_analytic`, `ClassicalFPP.SectionFour.evenCoefficientFamily_inverse_apply`, `ClassicalFPP.SectionFour.normalizedCoefficientFamily_ordinary_eq`, `ClassicalFPP.SectionFour.twoLineQuarter_normalizes_intersection`, `ClassicalFPP.SectionFour.twoLine_even_normalized_family`, `ClassicalFPP.SectionFour.twoLine_odd_normalized_family`, `ClassicalFPP.SectionFour.twoLine_even_regular_and_bijective`, `ClassicalFPP.SectionFour.twoLine_odd_regular_and_bijective`, `ClassicalFPP.splitSymplectic_sign_witness_ne_zero`, `ClassicalFPP.splitSymplectic_sign_monomials_unique`, `ClassicalFPP.firstOdd_rankOne_normalized_integral`, `ClassicalFPP.SectionFour.moving_line_sum_gt_one`.

**Direct dependencies.** [[node:classical_fpp.result_3_8|Remark 3.8]], [[node:classical_fpp.result_3_10|Lemma 3.10]], [[node:classical_fpp.result_3_12|Theorem 3.12]], [[node:classical_fpp.result_4_3|Proposition 4.3]], [[node:classical_fpp.result_4_4|Lemma 4.4]].

[Paper, p. 13](../../../../paper/FPP_Classical_Revised.pdf#page=13) · [TeX source, line 671](../../../../paper/FPP_Classical_Revised.tex#L671).
