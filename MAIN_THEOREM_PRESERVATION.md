# Numbered results of FPP

The [70-page manuscript](paper/FPP_Classical.pdf) has 44 numbered entries. The [paper blueprint](FPP.md) includes the six unnumbered family arguments separately. The links below give the statements, their hypotheses and the relevant Lean declarations. Each row refers to the entire printed assertion. A partial entry can have a proved special case or a conditional deduction.

The [assumptions](docs/knowledge/paper/admissions.md) and the [verification of Theorem 2.3](lean/verification/README.md) give the precise scope of the proofs. The [formal sources](docs/knowledge/paper/lean-dependencies.json) distinguish references to statements from paths through the checked declarations of Theorem 2.3.

## Section 1

| Paper entry | Lean declarations | Scope |
| --- | --- | --- |
| [Theorem 1.1](docs/knowledge/paper/01.md#L12) · Indefiniteness on the first noncompact level · [p. 2](paper/FPP_Classical.pdf#page=2) | [`theorem11_of_genuine_data`](lean/AlgebraicFPP/ClassicalReferences.lean#L77) | [Conditional on three hypotheses of §7](docs/knowledge/paper/dependence.md#the-three-hypotheses-of-section-7) |

## Section 2

| Paper entry | Lean declarations | Scope |
| --- | --- | --- |
| [Definition 2.1](docs/knowledge/paper/02.md#L12) · Lowest types and the first noncompact level · [p. 3](paper/FPP_Classical.pdf#page=3) | [`firstLevel`](lean/AlgebraicFPP/HCFirstLevel.lean#L58) | Formalized |
| [Hypothesis 2.2](docs/knowledge/paper/02.md#L25) · Positivity on the first noncompact level · [p. 3](paper/FPP_Classical.pdf#page=3) | [`PositiveOnFirstNoncompactLevel`](lean/AlgebraicFPP/Symplectic/Form.lean#L29) | Formalized |
| [Theorem 2.3](docs/knowledge/paper/02.md#L35) · Lowest-type correspondence and bottom-layer signatures · [p. 4](paper/FPP_Classical.pdf#page=4) | [`theorem23_left_multiplicities`](lean/AlgebraicFPP.lean#L198) · [`theorem23_multiplicity_signature`](lean/AlgebraicFPP.lean#L214) · [`theorem23_identity_multiplicities`](lean/SharedGK/MultiplicitySpaces/MultiplicitySpaces.lean#L161) · [`theorem23_algebraic`](lean/AlgebraicFPP.lean#L34) | Proved |
| [Theorem 2.4](docs/knowledge/paper/02.md#L67) · Hermiticity and the Cartan twist · [p. 5](paper/FPP_Classical.pdf#page=5) | [`HermitianCriterionStatement`](lean/AlgebraicFPP/HCHermitianCriterion.lean#L33) | Cited input |

## Section 3

| Paper entry | Lean declarations | Scope |
| --- | --- | --- |
| [Theorem 3.1](docs/knowledge/paper/03.md#L10) · Directional witnesses for unitary groups · [p. 7](paper/FPP_Classical.pdf#page=7) | [`standardUnitaryTheorem31`](lean/ClassicalFPP/SectionThreeUnitary.lean#L123) | Partial |
| [Theorem 3.2](docs/knowledge/paper/03.md#L26) · Parallelograms and admissible boundary changes · [p. 8](paper/FPP_Classical.pdf#page=8) | [`standardUnitaryTheorem32`](lean/ClassicalFPP/SectionThreeUnitary.lean#L130) | Partial |
| [Lemma 3.3](docs/knowledge/paper/03.md#L43) · Separation of the signed spectrum · [p. 14](paper/FPP_Classical.pdf#page=14) | [`signed_spectral_separation_of_bottom_layer_transfer`](lean/ClassicalFPP/SectionThreeSignatureTransfer.lean#L109) · [`zero_chain_absolute_bound_of_bottom_layer_transfer`](lean/ClassicalFPP/SectionThreeSignatureTransfer.lean#L128) | Partial |
| [Lemma 3.4](docs/knowledge/paper/03.md#L53) · Good range for an initial segment · [p. 15](paper/FPP_Classical.pdf#page=15) | [`separated_classical_parabolic_good_range`](lean/ClassicalFPP/SectionThreeClassicalRange.lean#L122) · [`separated_typeA_parabolic_good_range`](lean/ClassicalFPP/SectionThreeTypeARange.lean#L82) · [`separated_classical_realization_of_theorem23`](lean/ClassicalFPP/SectionThreeSelectedRealization.lean#L36) · [`separated_typeA_realization_of_theorem23`](lean/ClassicalFPP/SectionThreeSelectedRealization.lean#L48) | Partial |
| [Lemma 3.5](docs/knowledge/paper/03.md#L63) · The terminal inequalities in types B and D · [p. 15](paper/FPP_Classical.pdf#page=15) | [`terminal_typeB_positive_of_bottom_layer_transfer`](lean/ClassicalFPP/SectionThreeTerminalTransfer.lean#L44) · [`terminal_typeD_positive_of_bottom_layer_transfer`](lean/ClassicalFPP/SectionThreeTerminalTransfer.lean#L77) · [`terminal_typeB_parabolic_good_range`](lean/ClassicalFPP/SectionThreeTerminalRange.lean#L20) · [`terminal_typeD_parabolic_good_range`](lean/ClassicalFPP/SectionThreeTerminalRange.lean#L47) · [`terminal_typeB_realization_of_theorem23`](lean/ClassicalFPP/SectionThreeSelectedRealization.lean#L61) · [`terminal_typeD_realization_of_theorem23`](lean/ClassicalFPP/SectionThreeSelectedRealization.lean#L83) | Partial |
| [Lemma 3.6](docs/knowledge/paper/03.md#L73) · Projecting the compact-picture action · [p. 16](paper/FPP_Classical.pdf#page=16) | [`exists_parameterCompactLieAction_with_evaluation`](lean/ClassicalFPP/SectionThreeOriginalCompactPicture.lean#L66) · [`halfModularCharacter_differential_of_parabolic_decomposition`](lean/ClassicalFPP/SectionThreeParabolicNormalization.lean#L181) · [`normalized_inducing_apply_of_nilradical_weights`](lean/ClassicalFPP/SectionThreeParabolicNormalization.lean#L245) · [`compact_picture_evaluation_of_nilradical_weights`](lean/ClassicalFPP/SectionThreeParabolicNormalization.lean#L276) · [`compactInducedLieAction_section_formula`](lean/ClassicalFPP/CompactInducedLieAction.lean#L92) · [`hermitian_isotypic_projection_natural`](lean/ClassicalFPP/IsotypicProjection.lean#L99) · [`compact_isotypic_nonvanishing_iff`](lean/ClassicalFPP/SectionThreeCompactProjection.lean#L12) | Proved |
| [Lemma 3.7](docs/knowledge/paper/03.md#L90) · The multiplicity-one scalar · [p. 16](paper/FPP_Classical.pdf#page=16) | [`transition_of_projected_actions`](lean/ClassicalFPP/SectionThreeTransition.lean#L9) · [`compact_transition_meromorphic`](lean/ClassicalFPP/CompactTransition.lean#L67) | Proved |
| [Remark 3.8](docs/knowledge/paper/03.md#L100) · Circle degrees for two real lines · [p. 16](paper/FPP_Classical.pdf#page=16) | [`normalized_principal_series_raising_vector`](lean/ClassicalFPP/SectionThreeRankOneAction.lean#L247) · [`sl2_upperTriangular_rotation_factorization`](lean/ClassicalFPP/SectionThreeSl2Factorization.lean#L24) · [`real_line_pair_degrees`](lean/ClassicalFPP/SectionThreeCircle.lean#L54) | Proved |
| [Lemma 3.9](docs/knowledge/paper/03.md#L112) · The compact Casimir difference · [p. 17](paper/FPP_Classical.pdf#page=17) | [`connection_laplacian_product_rule`](lean/ClassicalFPP/SectionThreeCasimir.lean#L14) · [`compact_casimir_transition_constant`](lean/ClassicalFPP/CompactCasimirTransition.lean#L37) | Proved |
| [Lemma 3.10](docs/knowledge/paper/03.md#L122) · Selection at a singular parameter · [p. 17](paper/FPP_Classical.pdf#page=17) | [`selected_tempered_index_fixed`](lean/ClassicalFPP/SectionThreeSelection.lean#L13) · [`meromorphic_naturality_of_convergent_integrals`](lean/ClassicalFPP/SectionThreeIntegralNaturality.lean#L44) | Proved |
| [Lemma 3.11](docs/knowledge/paper/03.md#L132) · Changes of order at equal exponents · [p. 17](paper/FPP_Classical.pdf#page=17) | [`selected_sorting_isotypic_isometry`](lean/ClassicalFPP/SectionThreeSelectedSorting.lean#L159) · [`selected_sorting_at_equality_of_affine_compact_families`](lean/ClassicalFPP/SectionThreeSortingSpecialization.lean#L234) | Proved |
| [Theorem 3.12](docs/knowledge/paper/03.md#L142) · Deformation and transfer to the first level · [p. 19](paper/FPP_Classical.pdf#page=19) | [`standardIntertwiner_on_multiplicity_constant_of_central_integral`](lean/ClassicalFPP/SectionThreeCentralFactor.lean#L47) · [`multiplicity_injective_of_local`](lean/ClassicalFPP/SectionThreeLocalFactors.lean#L291) · [`spectator_slice`](lean/ClassicalFPP/SectionThreeLeviProductTransfer.lean#L216) · [`normalized_compact_deformation_and_transfer_of_levi_product`](lean/ClassicalFPP/SectionThreeNormalizedDeformation.lean#L394) | Partial |

## Section 4

| Paper entry | Lean declarations | Scope |
| --- | --- | --- |
| [Lemma 4.1](docs/knowledge/paper/04.md#L7) · Signed contents · [p. 21](paper/FPP_Classical.pdf#page=21) | [`compactParameter_iff_signedContent`](lean/ClassicalFPP/SectionFourContents.lean#L62) · [`existsUnique_compactParameter`](lean/ClassicalFPP/SectionFourContents.lean#L123) | Proved |
| [Lemma 4.2](docs/knowledge/paper/04.md#L22) · Transfer from the complete unitary rows · [p. 21](paper/FPP_Classical.pdf#page=21) | [`original_lemma42_all_content_levels`](lean/ClassicalFPP/SectionFourCoarseLemma42.lean#L199) | Proved |
| [Proposition 4.3](docs/knowledge/paper/04.md#L32) · A moving real line · [p. 22](paper/FPP_Classical.pdf#page=22) | [`original_proposition43`](lean/ClassicalFPP/SectionFourProposition43Theorem.lean#L256) | Partial |
| [Lemma 4.4](docs/knowledge/paper/04.md#L42) · The central datum · [p. 23](paper/FPP_Classical.pdf#page=23) | [`original_lemma44`](lean/ClassicalFPP/SectionFourLemma44Theorem.lean#L54) | Partial |
| [Proposition 4.5](docs/knowledge/paper/04.md#L58) · A moving sign character · [p. 24](paper/FPP_Classical.pdf#page=24) | [`original_proposition45`](lean/ClassicalFPP/SectionFourProposition45Proof.lean#L531) | Partial |
| [Lemma 4.6](docs/knowledge/paper/04.md#L72) · Retaining complete blocks · [p. 25](paper/FPP_Classical.pdf#page=25) | [`plateau_normal_form`](lean/ClassicalFPP/SectionFourPlateauBlocks.lean#L126) · [`exists_plateau_normal_form`](lean/ClassicalFPP/SectionFourPlateauBlocks.lean#L135) | Proved |
| [Lemma 4.7](docs/knowledge/paper/04.md#L82) · Lowest type and restriction of its neighbours · [p. 27](paper/FPP_Classical.pdf#page=27) | [`lemma47_enlarged_data`](lean/ClassicalFPP/SectionFourLemma47.lean#L246) · [`lemma47SplitStandardModule_zero_finrank`](lean/ClassicalFPP/SectionFourLemma47RankZero.lean#L69) · [`lemma47_zero_no_upper_neighbours`](lean/ClassicalFPP/SectionFourLemma47Formalization.lean#L53) · [`lemma47_positive_rank`](lean/ClassicalFPP/SectionFourLemma47Formalization.lean#L93) | Proved |
| [Lemma 4.8](docs/knowledge/paper/04.md#L101) · The symplectic end · [p. 29](paper/FPP_Classical.pdf#page=29) | [`symplectic_end_original_knappStein_transition`](lean/ClassicalFPP/SplitSymplecticEndOriginalKnappStein.lean#L28) · [`realEndRankZero_weightTwo_scalar_of_normalized_intertwiner`](lean/ClassicalFPP/SplitSymplecticEndRankZeroOriginalSeries.lean#L94) | Partial |
| [Lemma 4.9](docs/knowledge/paper/04.md#L111) · Exchange of a real plane and a line · [p. 29](paper/FPP_Classical.pdf#page=29) | [`planeKnappStein_original_transition_of_lowest_circle`](lean/ClassicalFPP/SectionFourPlaneOriginalKnappStein.lean#L32) · [`planeKnappStein_original_reflected_transition_of_lowest_circle`](lean/ClassicalFPP/SectionFourPlaneReflectedKnappStein.lean#L24) · [`exists_planeOriginalInverseTransposeEquiv`](lean/ClassicalFPP/SectionFourPlaneInverseTransposeEquiv.lean#L24) | Partial |
| [Proposition 4.10](docs/knowledge/paper/04.md#L121) · Moving trivial characters · [p. 30](paper/FPP_Classical.pdf#page=30) | [`original_proposition410`](lean/ClassicalFPP/SectionFourProposition410Proof.lean#L138) · [`proposition410_prescribed_family`](lean/ClassicalFPP/SectionFourProposition410Proof.lean#L87) · [`exists_proposition410_on_lowest`](lean/ClassicalFPP/SectionFourProposition410Proof.lean#L156) · [`proposition410_trivialLine_first_level`](lean/ClassicalFPP/SectionFourTrivialFirstLevel.lean#L74) | Partial |

## Section 5

| Paper entry | Lean declarations | Scope |
| --- | --- | --- |
| [Lemma 5.1](docs/knowledge/paper/05.md#L7) · Contents and transfer · [p. 31](paper/FPP_Classical.pdf#page=31) | [`original_lemma51_all_ranks`](lean/ClassicalFPP/SectionFiveQuaternionicLemma51.lean#L101) | Proved |
| [Proposition 5.2](docs/knowledge/paper/05.md#L21) · The residual quaternionic symplectic representation · [p. 32](paper/FPP_Classical.pdf#page=32) | [`original_proposition52`](lean/ClassicalFPP/SectionFiveQuaternionicProposition52.lean#L66) | Partial |
| [Proposition 5.3](docs/knowledge/paper/05.md#L41) · The residual deformation · [p. 34](paper/FPP_Classical.pdf#page=34) | [`quaternionic_proposition53_deformation`](lean/ClassicalFPP/SectionFiveQuaternionicProposition53.lean#L44) · [`quaternionic_proposition53_first_level`](lean/ClassicalFPP/SectionFiveQuaternionicProposition53Transfer.lean#L41) | Partial |

## Section 6

| Paper entry | Lean declarations | Scope |
| --- | --- | --- |
| [Lemma 6.1](docs/knowledge/paper/06.md#L7) · Orthogonal contents and strict boundaries · [p. 38](paper/FPP_Classical.pdf#page=38) | [`lemma61_contents`](lean/ClassicalFPP/SectionSixLemma61.lean#L35) | Partial |
| [Proposition 6.2](docs/knowledge/paper/06.md#L21) · Transfer in integral rows · [p. 39](paper/FPP_Classical.pdf#page=39) | [`proposition62`](lean/ClassicalFPP/SectionSixProposition62.lean#L54) | Partial |
| [Lemma 6.3](docs/knowledge/paper/06.md#L31) · The integral residual datum · [p. 40](paper/FPP_Classical.pdf#page=40) | [`lemma63_coordinates`](lean/ClassicalFPP/SectionSixLemma63.lean#L75) · [`lemma63_multiplicity`](lean/ClassicalFPP/SectionSixCompactReciprocity.lean#L91) · [`series_from_parameter`](lean/AlgebraicFPP/IntegralSeriesFromParameter.lean#L66) | [Integral projection](lean/verification/IntegralOrdinaryReferences.md) |
| [Proposition 6.4](docs/knowledge/paper/06.md#L46) · Moving real lines in the orthogonal residual factor · [p. 42](paper/FPP_Classical.pdf#page=42) | [`proposition64`](lean/ClassicalFPP/SectionSixProposition64.lean#L94) · [`integral_projection`](lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L40) | [Integral projection](lean/verification/IntegralOrdinaryReferences.md) |

## Section 7

| Paper entry | Lean declarations | Scope |
| --- | --- | --- |
| [Lemma 7.1](docs/knowledge/paper/07.md#L7) · A negative type in a genuine minimal principal series · [p. 46](paper/FPP_Classical.pdf#page=46) | [`lemma71`](lean/ClassicalFPP/SectionSevenDeformation.lean#L88) | Partial |
| [Proposition 7.2](docs/knowledge/paper/07.md#L20) · Reduction to mixed parity · [p. 48](paper/FPP_Classical.pdf#page=48) | [`proposition72`](lean/ClassicalFPP/SectionSevenCases.lean#L68) · [`proposition72_signature`](lean/ClassicalFPP/SectionSevenExposed.lean#L50) | Partial |
| [Lemma 7.3](docs/knowledge/paper/07.md#L35) · The retained mixed-signature factor · [p. 50](paper/FPP_Classical.pdf#page=50) | [`lemma73`](lean/ClassicalFPP/SectionSevenCases.lean#L101) · [`lemma73_ambient`](lean/ClassicalFPP/SectionSevenMovingPlane.lean#L55) | Partial |
| [Lemma 7.4](docs/knowledge/paper/07.md#L50) · Plane exchange and the isotropic two-plane end · [p. 52](paper/FPP_Classical.pdf#page=52) | [`evaluationFibreEquiv`](lean/ClassicalFPP/SpinCompactTransition.lean#L19) | Partial |
| [Lemma 7.5](docs/knowledge/paper/07.md#L64) · Orientation parity · [p. 54](paper/FPP_Classical.pdf#page=54) | [`lemma75`](lean/ClassicalFPP/SectionSevenAlgebraicOrientation.lean#L72) | Partial |

## Section 8

| Paper entry | Lean declarations | Scope |
| --- | --- | --- |
| [Lemma 8.1](docs/knowledge/paper/08.md#L11) · The residual determinant character · [p. 58](paper/FPP_Classical.pdf#page=58) | — | Open |

## Section 9

| Paper entry | Lean declarations | Scope |
| --- | --- | --- |
| [Lemma 9.1](docs/knowledge/paper/09.md#L11) · A spherical general linear quotient · [p. 63](paper/FPP_Classical.pdf#page=63) | [`lemma91_real`](lean/AlgebraicFPP/SphericalLemma91.lean#L43) · [`lemma91_quaternionic`](lean/AlgebraicFPP/SphericalLemma91.lean#L81) · [`lemma91_complex`](lean/AlgebraicFPP/GeneralLinearProposition.lean#L189) | [Proved. Only the complex case uses an external assumption.](lean/verification/dependencies.txt#L117) |
| [Proposition 9.2](docs/knowledge/paper/09.md#L21) · Transfer to real and quaternionic general linear groups · [p. 64](paper/FPP_Classical.pdf#page=64) | [`proposition92_real`](lean/AlgebraicFPP/GeneralLinearProposition.lean#L34) · [`proposition92_quaternionic`](lean/AlgebraicFPP/GeneralLinearProposition.lean#L113) | [Proved for the specified realizations](lean/verification/theorem-statements.txt#L142) |

**Connected groups in §9.3.** [Restriction to the positive component](lean/AlgebraicFPP/RealPlaneInduction.lean#L91) · [Real special linear case of rank at least two](lean/AlgebraicFPP/GeneralLinearFirstLevel.lean#L47) · [Quaternionic special linear case](lean/AlgebraicFPP/GeneralLinearFirstLevel.lean#L100) · [Assumptions and proof](docs/knowledge/paper/Justification.md#the-full-real-group)

## Section 10

| Paper entry | Lean declarations | Scope |
| --- | --- | --- |
| [Lemma 10.1](docs/knowledge/paper/10.md#L7) · Finite central coverings · [p. 67](paper/FPP_Classical.pdf#page=67) | [`centralKernel_descent`](lean/ClassicalFPP/CentralDescent.lean#L30) | Partial |
| [Corollary 10.2](docs/knowledge/paper/10.md#L23) · Finite central quotients of products · [p. 69](paper/FPP_Classical.pdf#page=69) | [`corollary102_of_genuine_data`](lean/AlgebraicFPP/ClassicalReferences.lean#L88) | [Conditional on three hypotheses of §7](docs/knowledge/paper/dependence.md#the-three-hypotheses-of-section-7) |

## Selected proofs and their hypotheses

The [printed statements](lean/verification/theorem-statements.txt) specify the hypotheses. The [dependency table](lean/verification/theorems.tsv) distinguishes them from the external axioms used in the proofs.

| Result | Proof and scope |
| --- | --- |
| [Theorem 2.3](lean/verification/README.md) | Verified independently, including both signs on multiplicity spaces. |
| [Integral orthogonal projection, §§6.2–6.3](lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L40) | Trivial common full rotation, with [four external assumptions](lean/verification/dependencies.txt#L18). |
| [Lemma 9.1](docs/knowledge/paper/09.md#L11) | The real and quaternionic cases use no external axioms. The complex case uses the spherical result of Dong–Wong. |
| [Proposition 9.2](docs/knowledge/paper/09.md#L21) | A negative vector in a neighboring type for the prescribed lowest type in the [full real group of degree two](lean/verification/theorem-statements.txt#L397), the [higher real degrees](lean/verification/theorem-statements.txt#L142) and the [quaternionic](lean/verification/theorem-statements.txt#L258) realizations. |
| [Theorem 1.1 in §9](lean/AlgebraicFPP/GeneralLinearFirstLevel.lean) | The real case of rank at least two and the quaternionic case each use [three external assumptions](lean/verification/dependencies.txt#L135). |
| [Theorem 1.1 and Corollary 10.2](lean/AlgebraicFPP/ClassicalReferences.lean#L77) | The deductions use eighteen external assumptions and retain [three hypotheses on the genuine series in §7](docs/knowledge/paper/dependence.md#the-three-hypotheses-of-section-7). |
