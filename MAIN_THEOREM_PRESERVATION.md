# Statements and proofs of the fundamental parallelepiped theorem

[Theorem 1.1](docs/knowledge/paper/01.md#L12) · [Manuscript](paper/FPP_Classical.pdf) · [Blueprint](FPP.md) · [Assumptions](docs/knowledge/paper/admissions.md) · [Dependencies](docs/knowledge/paper/dependence.md)

The [milestones](README.md#milestones) concern the proof of Theorem 1.1 and its product corollary. Both use the same **eighteen external results** and **three hypotheses on genuine representations**. The [printed statements](lean/verification/theorem-statements.txt#L358-L374) give the quantifiers. The [axiom lists](lean/verification/dependencies.txt#L197-L238) give the external results.

Each of the 44 entries links to the manuscript statement and specifies its role in the proof. The thirteen entries marked **Application** give the precise implication proved in Lean. For instance, in Propositions 4.5, 4.10 and 5.3 the formal conclusion concerns the signs on the selected quotient or on its first level. The manuscript states the intermediate deformation conditions (D1)–(D5) separately.

[Theorem 2.4](docs/knowledge/paper/02.md) is cited. The [nineteenth external assumption, 12(c)](docs/knowledge/paper/admissions.md#v-the-general-linear-groups), enters only in the separate proof of Proposition 9.2 for the full real group in dimension two.

[§1](#section-1) · [§2](#section-2) · [§3](#section-3) · [§4](#section-4) · [§5](#section-5) · [§6](#section-6) · [§7](#section-7) · [§8](#section-8) · [§9](#section-9) · [§10](#section-10)

## Section 1

**[Introduction](docs/knowledge/paper/01.md)**

**[Theorem 1.1](docs/knowledge/paper/01.md#L12)** · [p. 2](paper/FPP_Classical.pdf#page=2) · [Under the three hypotheses of §7](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/01_introduction/result_1_1.md)

Both signs on the first noncompact level. See the [common hypotheses](docs/knowledge/paper/dependence.md#the-three-hypotheses-of-section-7).

[`theorem11_of_genuine_data`](lean/AlgebraicFPP/ClassicalReferences.lean#L77) · [`LeftTheorem11`](lean/AlgebraicFPP/LeftMain.lean#L40) · [`LeftFirstLevelAssertion`](lean/AlgebraicFPP/LeftMain.lean#L25)

## Section 2

**[Preliminaries](docs/knowledge/paper/02.md)**

**[Definition 2.1](docs/knowledge/paper/02.md#L12)** · [p. 3](paper/FPP_Classical.pdf#page=3) · [Formalized](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/02_preliminaries/result_2_1.md)

The full isotypic components of the lowest types and their neighbors.

[`firstLevel`](lean/AlgebraicFPP/HCFirstLevel.lean#L58)

**[Hypothesis 2.2](docs/knowledge/paper/02.md#L25)** · [p. 3](paper/FPP_Classical.pdf#page=3) · [Formalized](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/02_preliminaries/result_2_2.md)

Positivity on the first noncompact level.

[`PositiveOnFirstNoncompactLevel`](lean/AlgebraicFPP/Symplectic/Form.lean#L29)

**[Theorem 2.3](docs/knowledge/paper/02.md#L35)** · [p. 4](paper/FPP_Classical.pdf#page=4) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/02_preliminaries/result_2_3.md)

Both signature inequalities on multiplicity spaces, including the full parabolic. See the [independent verification](lean/verification/README.md).

[`theorem23_left_multiplicities`](lean/AlgebraicFPP.lean#L198) · [`theorem23_multiplicity_signature`](lean/AlgebraicFPP.lean#L214) · [`theorem23_identity_multiplicities`](lean/SharedGK/MultiplicitySpaces/MultiplicitySpaces.lean#L161)

**[Theorem 2.4](docs/knowledge/paper/02.md#L67)** · [p. 5](paper/FPP_Classical.pdf#page=5) · [Cited theorem](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/02_preliminaries/result_2_4.md)

The Cartan-twist criterion is cited from Davis–Mason-Brown. See the [criterion in the integral orthogonal case](docs/knowledge/paper/admissions.md#5-the-cartan-involution).

[`HermitianCriterionStatement`](lean/AlgebraicFPP/HCHermitianCriterion.lean#L33) · [`cartanTwist_iff_hermitian_of_pairing`](lean/AlgebraicFPP/CartanTwistCriterion.lean#L85)

## Section 3

**[The signatures of K-types](docs/knowledge/paper/03.md)**

**[Theorem 3.1](docs/knowledge/paper/03.md#L10)** · [p. 7](paper/FPP_Classical.pdf#page=7) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/03_signatures/result_3_1.md)

Both directions for a rectangle, the fundamental gap and the prescribed semi-spherical change.

[`standardUnitaryTheorem31_direct`](lean/AlgebraicFPP/UnitaryStandardTheorems.lean#L78) · [`unitary_realizations`](lean/AlgebraicFPP/StandardExistence.lean#L23)

**[Theorem 3.2](docs/knowledge/paper/03.md#L26)** · [p. 8](paper/FPP_Classical.pdf#page=8) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/03_signatures/result_3_2.md)

The two parallelogram alternatives and the permitted changes at the boundary.

[`standardUnitaryTheorem32_direct`](lean/AlgebraicFPP/UnitaryStandardTheorems.lean#L82) · [`unitary_realizations`](lean/AlgebraicFPP/StandardExistence.lean#L23)

**[Lemma 3.3](docs/knowledge/paper/03.md#L43)** · [p. 14](paper/FPP_Classical.pdf#page=14) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/03_signatures/result_3_3.md)

Separation of the signed spectrum, including the chain through zero.

[`lemma33a`](lean/AlgebraicFPP/Lemma33.lean#L36) · [`lemma33b`](lean/AlgebraicFPP/ChainTransfer.lean#L36)

**[Lemma 3.4](docs/knowledge/paper/03.md#L53)** · [p. 15](paper/FPP_Classical.pdf#page=15) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/03_signatures/result_3_4.md)

Strict positivity on the nilradical of the initial segment.

[`separated_classical_parabolic_good_range`](lean/ClassicalFPP/SectionThreeClassicalRange.lean#L122) · [`separated_typeA_parabolic_good_range`](lean/ClassicalFPP/SectionThreeTypeARange.lean#L82)

**[Lemma 3.5](docs/knowledge/paper/03.md#L63)** · [p. 15](paper/FPP_Classical.pdf#page=15) · [With external results](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/03_signatures/result_3_5.md)

Good-range induction from the full unitary Levi in types B and D.

[`lemma35_B_of_transfer`](lean/AlgebraicFPP/LeftTerminalChains.lean#L45) · [`lemma35_D_of_transfer`](lean/AlgebraicFPP/LeftTerminalChains.lean#L93) · External results [2](docs/knowledge/paper/admissions.md#2-the-good-range)

**[Lemma 3.6](docs/knowledge/paper/03.md#L73)** · [p. 16](paper/FPP_Classical.pdf#page=16) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/03_signatures/result_3_6.md)

The projected affine action in the compact picture.

[`lemma36`](lean/AlgebraicFPP/Lemma36.lean#L51)

**[Lemma 3.7](docs/knowledge/paper/03.md#L90)** · [p. 16](paper/FPP_Classical.pdf#page=16) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/03_signatures/result_3_7.md)

The scalar relation on a multiplicity-one transition.

[`lemma37`](lean/AlgebraicFPP/Lemma37.lean#L21) · [`compact_transition_meromorphic`](lean/ClassicalFPP/CompactTransition.lean#L67)

**[Remark 3.8](docs/knowledge/paper/03.md#L100)** · [p. 16](paper/FPP_Classical.pdf#page=16) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/03_signatures/result_3_8.md)

The two real line characters and successive circle degrees.

[`normalized_principal_series_raising_vector`](lean/ClassicalFPP/SectionThreeRankOneAction.lean#L247) · [`real_line_pair_degrees`](lean/ClassicalFPP/SectionThreeCircle.lean#L54)

**[Lemma 3.9](docs/knowledge/paper/03.md#L112)** · [p. 17](paper/FPP_Classical.pdf#page=17) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/03_signatures/result_3_9.md)

The transition constant from the compact Casimir difference.

[`lemma39`](lean/AlgebraicFPP/Lemma39.lean#L14)

**[Lemma 3.10](docs/knowledge/paper/03.md#L122)** · [p. 17](paper/FPP_Classical.pdf#page=17) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/03_signatures/result_3_10.md)

The selected summand in a fixed tempered decomposition.

[`lemma310`](lean/AlgebraicFPP/Lemma310.lean#L65)

**[Lemma 3.11](docs/knowledge/paper/03.md#L132)** · [p. 17](paper/FPP_Classical.pdf#page=17) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/03_signatures/result_3_11.md)

Isometry on the selected compact types at equal exponents.

[`lemma311`](lean/AlgebraicFPP/Lemma311.lean#L41)

**[Theorem 3.12](docs/knowledge/paper/03.md#L142)** · [p. 19](paper/FPP_Classical.pdf#page=19) · [Application](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/03_signatures/result_3_12.md)

A negative direction at the initial parameter and transfer by (4).

[`theorem312`](lean/AlgebraicFPP/Theorem312.lean#L67) · [`normalized_compact_deformation_and_transfer_of_levi_product`](lean/ClassicalFPP/SectionThreeNormalizedDeformation.lean#L394)

## Section 4

**[The split symplectic group](docs/knowledge/paper/04.md)**

**[Lemma 4.1](docs/knowledge/paper/04.md#L7)** · [p. 21](paper/FPP_Classical.pdf#page=21) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/04_split_symplectic/result_4_1.md)

The chamber projection and the signed contents.

[`originalLowest_signedContent_projection`](lean/ClassicalFPP/SectionFourOriginalContentProjection.lean#L123) · [`existsUnique_compactParameter`](lean/ClassicalFPP/SectionFourContents.lean#L123)

**[Lemma 4.2](docs/knowledge/paper/04.md#L22)** · [p. 21](paper/FPP_Classical.pdf#page=21) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/04_split_symplectic/result_4_2.md)

Dominance and tensor occurrence for changes on complete rows.

[`original_lemma42_all_content_levels`](lean/ClassicalFPP/SectionFourCoarseLemma42.lean#L199) · [`original_lemma42`](lean/ClassicalFPP/SectionFourLemma42Theorem.lean#L252)

**[Proposition 4.3](docs/knowledge/paper/04.md#L32)** · [p. 22](paper/FPP_Classical.pdf#page=22) · [With external results](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/04_split_symplectic/result_4_3.md)

A moving real line in the zero block.

[`original_proposition43`](lean/ClassicalFPP/SectionFourProposition43Theorem.lean#L256) · [`split_unitary_of_realizations`](lean/AlgebraicFPP/Symplectic/SplitUniformUnitary.lean#L47) · External results [2](docs/knowledge/paper/admissions.md#2-the-good-range) · [6](docs/knowledge/paper/admissions.md#6-split-symplectic-groups)

**[Lemma 4.4](docs/knowledge/paper/04.md#L42)** · [p. 23](paper/FPP_Classical.pdf#page=23) · [With external results](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/04_split_symplectic/result_4_4.md)

The central lowest weight, its orientation and the untwisted inducing data.

[`original_lemma44`](lean/ClassicalFPP/SectionFourLemma44Theorem.lean#L54) · External results [6](docs/knowledge/paper/admissions.md#6-split-symplectic-groups)

**[Proposition 4.5](docs/knowledge/paper/04.md#L58)** · [p. 24](paper/FPP_Classical.pdf#page=24) · [Application](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/04_split_symplectic/result_4_5.md)

The moving sign character in the whole group and after the central cut.

[`original_proposition45`](lean/ClassicalFPP/SectionFourProposition45Proof.lean#L531) · External results [6](docs/knowledge/paper/admissions.md#6-split-symplectic-groups) · [8(a)](docs/knowledge/paper/admissions.md#8-normalized-standard-intertwining-operators) · [10](docs/knowledge/paper/admissions.md#10-the-positive-standard-image)

**[Lemma 4.6](docs/knowledge/paper/04.md#L72)** · [p. 25](paper/FPP_Classical.pdf#page=25) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/04_split_symplectic/result_4_6.md)

Completeness of the plateau blocks and their normal form.

[`plateau_complete_content_blocks`](lean/ClassicalFPP/SectionFourPlateauBlocks.lean#L85) · [`exists_plateau_normal_form`](lean/ClassicalFPP/SectionFourPlateauBlocks.lean#L135)

**[Lemma 4.7](docs/knowledge/paper/04.md#L82)** · [p. 27](paper/FPP_Classical.pdf#page=27) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/04_split_symplectic/result_4_7.md)

The lowest multiplicity and the neighboring compact types, including rank zero.

[`lemma47_original_multiplicity`](lean/ClassicalFPP/SectionFourLemma47OriginalMultiplicity.lean#L71) · [`lemma47_zero_no_upper_neighbours`](lean/ClassicalFPP/SectionFourLemma47Formalization.lean#L53) · [`lemma47_positive_rank`](lean/ClassicalFPP/SectionFourLemma47Formalization.lean#L93)

**[Lemma 4.8](docs/knowledge/paper/04.md#L101)** · [p. 29](paper/FPP_Classical.pdf#page=29) · [With external results](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/04_split_symplectic/result_4_8.md)

The symplectic end and its rank-zero specialization.

[`symplectic_end_original_knappStein_transition`](lean/ClassicalFPP/SplitSymplecticEndOriginalKnappStein.lean#L28) · [`realEndRankZero_weightTwo_scalar_of_normalized_intertwiner`](lean/ClassicalFPP/SplitSymplecticEndRankZeroOriginalSeries.lean#L94) · External results [8(a)](docs/knowledge/paper/admissions.md#8-normalized-standard-intertwining-operators)

**[Lemma 4.9](docs/knowledge/paper/04.md#L111)** · [p. 29](paper/FPP_Classical.pdf#page=29) · [With external results](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/04_split_symplectic/result_4_9.md)

Both orders of a real plane and a line.

[`real_plane_exchange_transition`](lean/ClassicalFPP/SectionFourPlaneInducedTransition.lean#L280) · [`planeKnappStein_original_reflected_transition_of_lowest_circle`](lean/ClassicalFPP/SectionFourPlaneReflectedKnappStein.lean#L24) · External results [8(a)](docs/knowledge/paper/admissions.md#8-normalized-standard-intertwining-operators)

**[Proposition 4.10](docs/knowledge/paper/04.md#L121)** · [p. 30](paper/FPP_Classical.pdf#page=30) · [Application](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/04_split_symplectic/result_4_10.md)

The detecting type and signs for the quotient carrying the enlarged lowest type.

[`original_proposition410`](lean/ClassicalFPP/SectionFourProposition410Proof.lean#L138) · [`exists_proposition410_on_lowest`](lean/ClassicalFPP/SectionFourProposition410Proof.lean#L156) · [`proposition410_trivialLine_first_level`](lean/ClassicalFPP/SectionFourTrivialFirstLevel.lean#L74) · External results [8(a)](docs/knowledge/paper/admissions.md#8-normalized-standard-intertwining-operators) · [9](docs/knowledge/paper/admissions.md#9-relative-lowest-degrees) · [10](docs/knowledge/paper/admissions.md#10-the-positive-standard-image)

**Theorem 1.1 in §4.** A moving sign line gives Proposition 4.5. If every moving line is trivial, Proposition 4.10 gives the other contradiction to first-level positivity.

[`theorem11_split`](lean/AlgebraicFPP/SplitSymplecticTheorem.lean#L31)

## Section 5

**[The quaternionic symplectic group](docs/knowledge/paper/05.md)**

**[Lemma 5.1](docs/knowledge/paper/05.md#L7)** · [p. 31](paper/FPP_Classical.pdf#page=31) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/05_quaternionic_symplectic/result_5_1.md)

Quaternionic contents and the permitted bottom-layer changes.

[`original_lemma51_all_ranks`](lean/ClassicalFPP/SectionFiveQuaternionicLemma51.lean#L101)

**[Proposition 5.2](docs/knowledge/paper/05.md#L21)** · [p. 32](paper/FPP_Classical.pdf#page=32) · [With external results](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/05_quaternionic_symplectic/result_5_2.md)

The retained constituent of (12) and its multiplicity-one lowest type.

[`original_proposition52`](lean/ClassicalFPP/SectionFiveQuaternionicProposition52.lean#L66) · [`proposition52_retained_constituent`](lean/AlgebraicFPP/Symplectic/QuaternionicProposition52Member.lean#L90) · [`proposition52_real_parameter`](lean/AlgebraicFPP/Symplectic/QuaternionicProposition52Real.lean#L51) · External results [7(b)](docs/knowledge/paper/admissions.md#7-orthogonal-and-quaternionic-symplectic-groups) · [8(b)](docs/knowledge/paper/admissions.md#8-normalized-standard-intertwining-operators)

**[Proposition 5.3](docs/knowledge/paper/05.md#L41)** · [p. 34](paper/FPP_Classical.pdf#page=34) · [Application](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/05_quaternionic_symplectic/result_5_3.md)

The first-level sign change for the retained quaternionic factor.

[`quaternionic_proposition53_deformation`](lean/ClassicalFPP/SectionFiveQuaternionicProposition53.lean#L44) · [`proposition53_real_parameter`](lean/AlgebraicFPP/Symplectic/QuaternionicProposition53Real.lean#L56) · External results [7(b)](docs/knowledge/paper/admissions.md#7-orthogonal-and-quaternionic-symplectic-groups) · [8(b)](docs/knowledge/paper/admissions.md#8-normalized-standard-intertwining-operators)

**Theorem 1.1 in §5.** The real-parameter theorem identifies the selected constituent of (12). The moving degree is zero or one, and the residual sign change transfers to the original symplectic group.

[`proposition52_real_parameter`](lean/AlgebraicFPP/Symplectic/QuaternionicProposition52Real.lean#L51) · [`proposition53_real_parameter`](lean/AlgebraicFPP/Symplectic/QuaternionicProposition53Real.lean#L56) · [`theorem11_quaternionic`](lean/AlgebraicFPP/QuaternionicSymplecticTheorem.lean#L35)

## Section 6

**[Real orthogonal groups](docs/knowledge/paper/06.md)**

**[Lemma 6.1](docs/knowledge/paper/06.md#L7)** · [p. 38](paper/FPP_Classical.pdf#page=38) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/06_real_orthogonal/result_6_1.md)

The compact projection, translation and strict row inequalities.

[`lemma61_contents`](lean/ClassicalFPP/SectionSixLemma61.lean#L35)

**[Proposition 6.2](docs/knowledge/paper/06.md#L21)** · [p. 39](paper/FPP_Classical.pdf#page=39) · [Application](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/06_real_orthogonal/result_6_2.md)

Choice of a permitted direction and transfer on the covering pair.

[`interior`](lean/ClassicalFPP/SectionSixPermittedDirections.lean#L74) · [`lower`](lean/ClassicalFPP/SectionSixPermittedDirections.lean#L84) · [`proposition62_on_cover`](lean/AlgebraicFPP/IntegralCoveredTransfer.lean#L51)

**[Lemma 6.3](docs/knowledge/paper/06.md#L31)** · [p. 40](paper/FPP_Classical.pdf#page=40) · [Application](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/06_real_orthogonal/result_6_3.md)

The retained coordinates have zero shift. When there is a real line, compact reciprocity gives multiplicity one. The initial quotient and the four inputs below give the ordinary series.

[`lemma63_coordinates`](lean/ClassicalFPP/SectionSixLemma63.lean#L75) · [`lemma63_multiplicity`](lean/ClassicalFPP/SectionSixCompactReciprocity.lean#L91) · [`series_from_parameter`](lean/AlgebraicFPP/IntegralSeriesFromParameter.lean#L66) · External results [5](docs/knowledge/paper/admissions.md#5-the-cartan-involution) · [7(a)](docs/knowledge/paper/admissions.md#7-orthogonal-and-quaternionic-symplectic-groups) · [8(c)](docs/knowledge/paper/admissions.md#8-normalized-standard-intertwining-operators) · [11](docs/knowledge/paper/admissions.md#11-unitary-induction-on-a-face)

**[Proposition 6.4](docs/knowledge/paper/06.md#L46)** · [p. 42](paper/FPP_Classical.pdf#page=42) · [Application](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/06_real_orthogonal/result_6_4.md)

Deformation on the integral quotient and transfer to the ambient representation.

[`integral_projection`](lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L40) · [`proposition64`](lean/ClassicalFPP/SectionSixProposition64.lean#L94) · [`firstLevel_by_descent`](lean/AlgebraicFPP/OrthogonalDescent.lean#L51) · External results [5](docs/knowledge/paper/admissions.md#5-the-cartan-involution) · [7(a)](docs/knowledge/paper/admissions.md#7-orthogonal-and-quaternionic-symplectic-groups) · [8(c)](docs/knowledge/paper/admissions.md#8-normalized-standard-intertwining-operators) · [11](docs/knowledge/paper/admissions.md#11-unitary-induction-on-a-face)

**Theorem 1.1 in §6.** For integral rows the common full rotation acts trivially after passage to the quotient. The projection uses entries 5, 7(a), 8(c) and 11. It is independent of the three hypotheses for genuine representations.

[`integral_projection`](lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L40) · [`firstLevel_by_descent`](lean/AlgebraicFPP/OrthogonalDescent.lean#L51)

## Section 7

**[Genuine spin representations](docs/knowledge/paper/07.md)**

The [split correspondence and normalized operators on fine lines](lean/AlgebraicFPP/PrincipalGenuineLines.lean#L51) give the genuine line images. The [plane induction hypothesis](lean/AlgebraicFPP/PlaneSignatureFromProjection.lean#L41) is used in the remaining mixed signature. These are [three hypotheses](docs/knowledge/paper/admissions.md#the-three-hypotheses-of-section-7) of the final deduction.

**[Lemma 7.1](docs/knowledge/paper/07.md#L7)** · [p. 46](paper/FPP_Classical.pdf#page=46) · [Application](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/07_genuine_spin/result_7_1.md)

A negative type in the genuine minimal series.

[`lemma71`](lean/ClassicalFPP/SectionSevenDeformation.lean#L88) · [`principal_genuine_lines`](lean/AlgebraicFPP/PrincipalGenuineLines.lean#L51)

**[Proposition 7.2](docs/knowledge/paper/07.md#L20)** · [p. 48](paper/FPP_Classical.pdf#page=48) · [Application](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/07_genuine_spin/result_7_2.md)

The exceptional mixed signature and the terminal gap.

[`proposition72`](lean/ClassicalFPP/SectionSevenCases.lean#L68) · [`proposition72_signature`](lean/ClassicalFPP/SectionSevenExposed.lean#L50)

**[Lemma 7.3](docs/knowledge/paper/07.md#L35)** · [p. 50](paper/FPP_Classical.pdf#page=50) · [Application](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/07_genuine_spin/result_7_3.md)

Nonemptiness of the moving set, compact dominance and tensor occurrence.

[`lemma73`](lean/ClassicalFPP/SectionSevenCases.lean#L101) · [`lemma73_ambient`](lean/ClassicalFPP/SectionSevenMovingPlane.lean#L55) · [`signature_from_projection`](lean/AlgebraicFPP/PlaneSignatureFromProjection.lean#L76)

**[Lemma 7.4](docs/knowledge/paper/07.md#L50)** · [p. 52](paper/FPP_Classical.pdf#page=52) · [Application](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/07_genuine_spin/result_7_4.md)

The exchange and end constants and inversion on the lowest type.

[`Exchange.transition`](lean/ClassicalFPP/SectionSevenExchangeMap.lean#L86) · [`PlaneEnd.transition`](lean/ClassicalFPP/SectionSevenComparison.lean#L105) · [`inverse`](lean/ClassicalFPP/SectionSevenLowest.lean#L42) · [`regular`](lean/ClassicalFPP/SectionSevenLowest.lean#L36)

**[Lemma 7.5](docs/knowledge/paper/07.md#L64)** · [p. 54](paper/FPP_Classical.pdf#page=54) · [Application](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/07_genuine_spin/result_7_5.md)

The two orientation summands and their preservation under regular plane exchange.

[`lemma75_induced`](lean/AlgebraicFPP/PlaneTemperedOrientation.lean#L81) · [`lemma75_product`](lean/AlgebraicFPP/PlaneTemperedOrientation.lean#L52) · [`lemma75_selected`](lean/AlgebraicFPP/SelectedPlaneOrientation.lean#L27) · [`preserves_plane_exchange`](lean/AlgebraicFPP/PlaneParityIntegral.lean#L77)

**Theorem 1.1 in §7.** The split correspondence and the normalized operators on fine lines supply the genuine line images. The plane induction hypothesis supplies the mixed-signature series. Together with the integral result they give the full orthogonal deduction.

[`principal_genuine_lines`](lean/AlgebraicFPP/PrincipalGenuineLines.lean#L51) · [`signature_from_projection`](lean/AlgebraicFPP/PlaneSignatureFromProjection.lean#L76) · [`descent_of_genuine_data`](lean/AlgebraicFPP/ClassicalSignatureTransfer.lean#L32) · [`theorem11_signature_by_descent`](lean/AlgebraicFPP/OrthogonalDescent.lean#L131)

## Section 8

**[Quaternionic orthogonal groups](docs/knowledge/paper/08.md)**

**[Lemma 8.1](docs/knowledge/paper/08.md#L11)** · [p. 58](paper/FPP_Classical.pdf#page=58) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/08_quaternionic_orthogonal/result_8_1.md)

The determinant constituent and every permitted exterior-square direction.

[`lemma81_matrix`](lean/AlgebraicFPP/StarLemma81Matrix.lean#L35) · [`determinant_spectrum_of_character`](lean/AlgebraicFPP/StarDeterminantSpectrum.lean#L28) · [`lemma81`](lean/AlgebraicFPP/StarLemma81.lean#L36)

**Theorem 1.1 in §8.** The determinant exponent determines the permitted direction. In the trivial case both signs are available, so one can choose the change compatible with the ambient boundary.

[`lemma81_matrix`](lean/AlgebraicFPP/StarLemma81Matrix.lean#L35) · [`theorem11_star`](lean/AlgebraicFPP/StarOriginalTheorem.lean#L38)

## Section 9

**[The remaining real forms of Type A](docs/knowledge/paper/09.md)**

Entry [12(c)](docs/knowledge/paper/admissions.md#12-the-full-levi-correspondence) is used only for the separate full real group in dimension two. The connected real rank-one case belongs to the unitary argument.

**[Lemma 9.1](docs/knowledge/paper/09.md#L11)** · [p. 63](paper/FPP_Classical.pdf#page=63) · [With external results](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/09_type_a/result_9_1.md)

Spherical quotients over the real, quaternionic and complex fields.

[`lemma91_real`](lean/AlgebraicFPP/SphericalLemma91.lean#L43) · [`lemma91_quaternionic`](lean/AlgebraicFPP/SphericalLemma91.lean#L81) · [`lemma91_complex`](lean/AlgebraicFPP/GeneralLinearProposition.lean#L189) · External results [3(b)](docs/knowledge/paper/admissions.md#3-the-complex-classical-case-and-its-spherical-specialization)

**[Proposition 9.2](docs/knowledge/paper/09.md#L21)** · [p. 64](paper/FPP_Classical.pdf#page=64) · [Application](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/09_type_a/result_9_2.md)

A negative neighbor of the prescribed lowest type in the real and quaternionic realizations.

[`proposition92_real_prescribed`](lean/AlgebraicFPP/RealPrescribedProposition.lean#L31) · [`proposition92_real_two`](lean/AlgebraicFPP/RealTwoProposition.lean#L55) · [`proposition92_quaternionic`](lean/AlgebraicFPP/GeneralLinearProposition.lean#L113) · [`transfer`](lean/AlgebraicFPP/VoganSphericalBlock.lean#L71) · External results [2](docs/knowledge/paper/admissions.md#2-the-good-range) · [3(b)](docs/knowledge/paper/admissions.md#3-the-complex-classical-case-and-its-spherical-specialization) · [12(a)](docs/knowledge/paper/admissions.md#12-the-full-levi-correspondence) · [12(b)](docs/knowledge/paper/admissions.md#12-the-full-levi-correspondence) · [12(c)](docs/knowledge/paper/admissions.md#12-the-full-levi-correspondence)

**Theorem 1.1 in §9.** The restriction to the positive component and the first-level conclusions for real special linear groups of rank at least two and quaternionic special linear groups use no hypothesis of §7. The separate result for the full real group in dimension two uses entry 12(c).

[`restriction_iso`](lean/AlgebraicFPP/RealPlaneInduction.lean#L91) · [`theorem11_real_linear_case`](lean/AlgebraicFPP/GeneralLinearFirstLevel.lean#L47) · [`theorem11_quaternionic_linear_case`](lean/AlgebraicFPP/GeneralLinearFirstLevel.lean#L100)

## Section 10

**[Central coverings and the main theorem](docs/knowledge/paper/10.md)**

**[Lemma 10.1](docs/knowledge/paper/10.md#L7)** · [p. 67](paper/FPP_Classical.pdf#page=67) · [Proved](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/10_central_coverings/result_10_1.md)

The first level, its form and proper weakly good induction in both directions.

[`lemma101_left_connected`](lean/AlgebraicFPP/FiniteProductDescent.lean#L34) · [`lemma101_left`](lean/AlgebraicFPP/LeftCentralCover.lean#L34)

**[Corollary 10.2](docs/knowledge/paper/10.md#L23)** · [p. 69](paper/FPP_Classical.pdf#page=69) · [Under the three hypotheses of §7](docs/knowledge/nodes/RepresentationTheory.ClassicalFPP/10_central_coverings/result_10_2.md)

A nonempty finite product followed by a finite central quotient. See the [common hypotheses](docs/knowledge/paper/dependence.md#the-three-hypotheses-of-section-7).

[`corollary102_of_genuine_data`](lean/AlgebraicFPP/ClassicalReferences.lean#L88) · [`corollary102_of_theorem11`](lean/AlgebraicFPP/ClassicalProductQuotient.lean#L23)

## Selected proofs and their hypotheses

The [printed statements](lean/verification/theorem-statements.txt) specify the hypotheses. The [dependency table](lean/verification/theorems.tsv) distinguishes them from the external axioms used in the proofs.

| Result | Proof and scope |
| --- | --- |
| [Theorem 2.3](lean/verification/README.md) | Verified independently, including both signs on multiplicity spaces. |
| [Integral orthogonal projection, §§6.2–6.3](lean/AlgebraicFPP/IntegralOrdinaryReferences.lean#L40) | Trivial common full rotation, with [four external assumptions](lean/verification/dependencies.txt#L18). |
| [Lemma 9.1](docs/knowledge/paper/09.md#L11) | The real and quaternionic cases use no external axioms. The complex case uses the spherical result of Dong–Wong. |
| [Proposition 9.2](docs/knowledge/paper/09.md#L21) | A negative vector in a neighboring type for the prescribed lowest type in the [full real group of degree two](lean/verification/theorem-statements.txt#L397), the [higher real degrees](lean/verification/theorem-statements.txt#L142) and the [quaternionic](lean/verification/theorem-statements.txt#L258) realizations. |
| [Theorem 1.1 in §9](lean/AlgebraicFPP/GeneralLinearFirstLevel.lean) | The real case of rank at least two and the quaternionic case each use [three external assumptions](lean/verification/dependencies.txt#L135). |
| [Theorem 1.1 and Corollary 10.2](lean/AlgebraicFPP/ClassicalReferences.lean#L77) | Proved assuming eighteen external results and the [three hypotheses on the genuine series in §7](docs/knowledge/paper/dependence.md#the-three-hypotheses-of-section-7). |
