---
id: classical_fpp.section_three_proofs
title: General spectral, compact-action, and deformation results of Section 3
kind: theorem
status: formalized
primary_topic: ClassicalFPP.Foundations
topics:
- ClassicalFPP.Foundations
uses:
- classical_fpp.external_unitary_statements
- classical_fpp.rational_level_def
- classical_fpp.parameter_affine
- classical_fpp.deformation_negative_witness
source:
  spans:
  - artifact: classical-fpp-revised
    locator: Section 3, Lemmas 3.3–3.11 and Theorem 3.12
lean:
  repository: fpp
  modules:
  - ClassicalFPP.SectionThree
  - ClassicalFPP.SectionThreeSpectral
  - ClassicalFPP.SectionThreeGapTransfer
  - ClassicalFPP.SectionThreeBoundary
  - ClassicalFPP.SectionThreeRange
  - ClassicalFPP.SectionThreeCompactPicture
  - ClassicalFPP.SectionThreeOriginalCompactPicture
  - ClassicalFPP.SectionThreeModularNormalization
  - ClassicalFPP.SectionThreeModularDirections
  - ClassicalFPP.SectionThreeNilradicalNormalization
  - ClassicalFPP.SectionThreeParabolicNormalization
  - ClassicalFPP.ParabolicParameterDifferential
  - ClassicalFPP.OriginalParameterAffine
  - ClassicalFPP.SectionThreeTransition
  - ClassicalFPP.SectionThreeCircle
  - ClassicalFPP.SectionThreeCasimir
  - ClassicalFPP.SectionThreeSelection
  - ClassicalFPP.SectionThreeReordering
  - ClassicalFPP.SectionThreeFormUniqueness
  - ClassicalFPP.SectionThreeMultiplicityReordering
  - ClassicalFPP.SectionThreeGramSpecialization
  - ClassicalFPP.SectionThreeCompactSorting
  - ClassicalFPP.SectionThreeCompactGram
  - ClassicalFPP.SectionThreeSelectedSorting
  - ClassicalFPP.SectionThreeSortingSpecialization
  - ClassicalFPP.SectionThreeCompactDirection
  - ClassicalFPP.SectionThreeNormalizedDirection
  - ClassicalFPP.SectionThreeSelectedConstituent
  - ClassicalFPP.SectionThreeSelectedImage
  - ClassicalFPP.SectionThreeNormalizedDeformation
  - ClassicalFPP.SectionThreeTensorTransfer
  - ClassicalFPP.SectionThreeDeformation
  - ClassicalFPP.SectionThreeDeformationTransfer
  - ClassicalFPP.SectionThreeClassicalCoroots
  - ClassicalFPP.SectionThreeClassicalRange
  - ClassicalFPP.SectionThreeTypeARange
  - ClassicalFPP.SectionThreeTerminalCoordinates
  - ClassicalFPP.SectionThreeTerminalRange
  - ClassicalFPP.SectionThreeTerminalTransfer
  - ClassicalFPP.SectionThreeRealization
  - ClassicalFPP.SectionThreeGoodRangeRealization
  - ClassicalFPP.SectionThreeStandardUnitary
  - ClassicalFPP.SectionThreeSignatureTransfer
  - ClassicalFPP.SectionThreeCompactProjection
  - ClassicalFPP.SectionThreeRankOneFourier
  - ClassicalFPP.SectionThreeRankOneAction
  - ClassicalFPP.SectionThreeSl2Factorization
  - ClassicalFPP.SectionThreeIntegralNaturality
  - ClassicalFPP.SectionThreeCentralFactor
  - ClassicalFPP.SectionThreeLocalFactors
  declarations:
  - ClassicalFPP.UnitarySignatureContext.signed_spectral_separation_of_unitary_signatures
  - ClassicalFPP.UnitarySignatureContext.zero_chain_absolute_spectrum_bound
  - ClassicalFPP.SectionThree.separated_initial_segment_good_range
  - ClassicalFPP.SectionThree.terminal_full_unitary_good_range
  - ClassicalFPP.CompactSections.normalized_compact_picture_evaluation
  - ClassicalFPP.NormalizedParabolic.exists_parameterCompactLieAction_with_evaluation
  - ClassicalFPP.NormalizedParabolic.normalizedParameterDifferential_apply
  - ClassicalFPP.NormalizedParabolic.halfModularCharacter_differential_eq_half_sum_of_weights
  - ClassicalFPP.NormalizedParabolic.halfModularCharacter_differential_of_parabolic_decomposition
  - ClassicalFPP.NormalizedParabolic.normalized_inducing_apply_of_nilradical_weights
  - ClassicalFPP.NormalizedParabolic.compact_picture_evaluation_of_nilradical_weights
  - ClassicalFPP.NormalizedParabolic.exists_affine_parameterCompactLieActions
  - ClassicalFPP.SectionThree.transition_of_projected_actions
  - ClassicalFPP.SectionThree.circle_raising_weight
  - ClassicalFPP.SectionThree.real_line_pair_degrees
  - ClassicalFPP.SectionThree.connection_laplacian_product_rule
  - ClassicalFPP.SectionThree.selected_tempered_index_fixed
  - ClassicalFPP.SectionThree.meromorphic_naturality_at_regular
  - ClassicalFPP.SectionThree.selected_quotient_indices_at_limit
  - ClassicalFPP.SectionThree.form_eq_of_enveloping_generation
  - ClassicalFPP.SectionThree.normalized_form_congruence_of_enveloping_generation
  - ClassicalFPP.SectionThree.compact_normalized_congruence_on_enveloping_span
  - ClassicalFPP.SectionThree.exists_selected_compact_polynomial_generators
  - ClassicalFPP.SectionThree.selected_sorting_isotypic_isometry
  - ClassicalFPP.SectionThree.NormalizedSelectedCompactFamily.polynomial_generators
  - ClassicalFPP.SectionThree.selected_sorting_at_equality_of_affine_compact_families
  - ClassicalFPP.SectionThree.selected_quotient_indices_of_generated_sorting
  - ClassicalFPP.SectionThree.NormalizedSortingComparison.selected_quotient_indices_of_generating_sections
  - ClassicalFPP.SectionThree.selected_quotient_indices_at_regular_limit
  - ClassicalFPP.SectionThree.normalized_parabolic_real_moving_evaluation
  - ClassicalFPP.SectionThree.exists_real_detecting_coefficient_of_compact_evaluation
  - ClassicalFPP.SectionThree.selected_quotient_equiv_of_multiplicity_one
  - ClassicalFPP.SectionThree.selected_long_image_equiv_of_normalized_forms
  - ClassicalFPP.SectionThree.normalized_compact_deformation_and_transfer
  - ClassicalFPP.SectionThree.normalized_compact_deformation_witnesses
  - ClassicalFPP.SectionThree.normalized_compact_deformation_and_subspace_transfer
  - ClassicalFPP.SectionThree.normalized_compact_deformation_and_firstLevel_transfer
  - ClassicalFPP.SectionThree.normalized_compact_deformation_and_tensor_transfer
  - ClassicalFPP.SectionThree.exists_tensor_bottom_layer_slice
  - ClassicalFPP.SectionThree.LocalCompactFactor.multiplicity_injective
  - ClassicalFPP.SectionThree.LocalBranchingFactorization.injective
  - ClassicalFPP.SectionThree.deformation_and_bottom_layer_transfer
  - ClassicalFPP.SectionThree.invariant_coroot_pairing
  - ClassicalFPP.SectionThree.classical_radical_coroot_expression
  - ClassicalFPP.SectionThree.separated_classical_parabolic_good_range
  - ClassicalFPP.SectionThree.separated_typeA_parabolic_good_range
  - ClassicalFPP.SectionThree.terminal_typeB_parabolic_good_range
  - ClassicalFPP.SectionThree.terminal_typeD_parabolic_good_range
  - ClassicalFPP.UnitaryMatrixCoordinates.spectral_steps_le_one_of_bottom_layer_transfer
  - ClassicalFPP.UnitaryMatrixCoordinates.terminal_typeB_positive_of_bottom_layer_transfer
  - ClassicalFPP.UnitaryMatrixCoordinates.terminal_typeD_positive_of_bottom_layer_transfer
  - ClassicalFPP.SectionThree.proper_good_range_realization_of_irreducible_comparison
  - ClassicalFPP.CompactSections.compactInducedLieAction_section_formula
  - ClassicalFPP.hermitian_isotypic_projection_natural
  - ClassicalFPP.SectionThree.compact_isotypic_nonvanishing_iff
  - ClassicalFPP.SectionThree.normalized_principal_series_raising_vector
  - ClassicalFPP.SectionThree.sl2_upperTriangular_rotation_factorization
  - ClassicalFPP.SectionThree.meromorphic_naturality_of_convergent_integrals
  - ClassicalFPP.SectionThree.central_twist_intertwining_integral_constant
  - ClassicalFPP.SectionThree.meromorphic_central_twist_operator_constant
  - ClassicalFPP.SectionThree.selected_detecting_dimension_of_central_integral_factorization
  - ClassicalFPP.UnitaryMatrixCoordinates.signed_spectral_separation_of_bottom_layer_transfer
  - ClassicalFPP.UnitaryMatrixCoordinates.zero_chain_absolute_bound_of_bottom_layer_transfer
  - ClassicalFPP.SectionThree.nonempty_iso_of_irreducible_subquotient
  - ClassicalFPP.SectionThree.proper_good_range_realization_of_selected_subquotient
  - ClassicalFPP.SectionThree.SelectedCohomologicalDatum.separated_classical_realization
  - ClassicalFPP.SectionThree.SelectedCohomologicalDatum.separated_typeA_realization
  - ClassicalFPP.SectionThree.SelectedCohomologicalDatum.terminal_typeB_realization
  - ClassicalFPP.SectionThree.SelectedCohomologicalDatum.terminal_typeD_realization
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

**Statement.** The following conditional assertions express the arguments of Section 3 for specified representations, parameters, and comparison maps.

For a fundamental unitary chain, assume the standard external signature proposition, Hypothesis 2.2 and the specified bottom-layer form comparisons. The form comparisons imply absence of transferred negative witnesses; their common nonzero scale may have either sign. The signed spectrum lies in the positive or central component of an absolute gap. For the chain attached to zero, the two external boundary propositions imply that all signed coordinates have absolute value at most the lower endpoint. Only witnesses on blocks reaching the upper endpoint are used in the exterior argument.

For a specified classical parabolic, suppose the coordinate roots and grading have their standard forms. Reflection invariance determines the coroot functionals from the root vectors. The nilradical grading then gives the displayed differences, sums, and terminal expressions, and spectral separation gives strict positivity for the actual shifted parameter. In type $A$, the coordinate vectors may satisfy a central relation; their common off-diagonal inner product cancels on root differences. For the full unitary Levi in types $B,D$, Hypothesis 2.2 and the transferred fundamental-gap assertion imply that successive signed spectral coordinates differ by at most one. Positive block contents supply a positive signed coordinate. The terminal bounds then give positivity separately on each fundamental chain. No bound on gaps between distinct chains is assumed. The lowest-type correspondence selects the designated module as a subquotient of actual middle-degree induction. Under the cited good-range irreducibility assertion, that subquotient is the entire induction; this gives an actual proper good-range realization without assuming a comparison map from the entire induced module.

The original normalized compact action has the evaluation formula for an arbitrary Levi Harish–Chandra module, without a finite-dimensionality assumption on its vector space. More precisely, let $\kappa=\Delta_P^{1/2}$ be the modular half-character and let $\ell:P\to\mathfrak a$ be the logarithmic split homomorphism. Differentiation of $\kappa\exp(\nu\ell)$ gives $d\kappa(Y)+\nu(d\ell(Y))$. The same compact space carries all parameters, and its Lie action is affine on every complex parameter line. Positivity makes $d\kappa$ real. In the specified Levi--unipotent product, the actual conjugation maps give the modular Haar factor. The differential of conjugation scales a nilradical weight basis by exponentials of the weights, so its determinant gives the root sum with multiplicities. The compact and derived Levi directions and the nontrivially graded nilradical contribute zero to the scalar differential. This proves the full parabolic normalization and its substitution in the compact action formula, without a split Cartan hypothesis on the ambient real Lie algebra or a separately assumed modular determinant identity. Compact covariance recovers the entire section, isotypic projections commute with intertwiners, and evaluation at the identity detects nonvanishing on the full isotypic space. The two projected actions and normalized intertwining imply the transition scalar. In the independently defined normalized principal series, differentiation of actual right translation gives $R_uv_j=(u+j+1)v_{j+2}/2$. This is an equality of induced vectors when the parabolic and rotation subgroup generate the ambient group. The actual upper-triangular–rotation factorization for $SL(2,\mathbb R)$ is proved. Restriction to the common compact element $-1$ gives the parity alternatives. The connection-Laplacian product rule gives the Casimir commutator used to determine the transition constant.

Multiplicity one selects a fixed summand under the supplied compact multiplicity equivalences. Naturality follows from convergent intertwining integral expressions and extends meromorphically to regular values. A displacement vanishing on the derived Levi leaves the compact integral unchanged when its split components lie in that derived Levi. Invariance determines a form from its rows on a subspace whose enveloping translates span the module. A sorting map preserving the normalized lowest type, its orthogonal compact projection and the enveloping action therefore preserves the forms on the generated module; invertibility is unnecessary for this congruence. On specified compact spaces, continuity of matrix coefficients at a limit and invertibility of the compact map there suffice for the quotient isometry. More generally, continuity only of Gram coefficients on spanning generating sections suffices. The latter continuity follows from the polynomial Gram identity and does not require regularity of the form on the whole ambient isotypic space.

Finally, suppose the selected compact deformation has affine Lie action, independently specified irreducible quotients, invariant forms positive on the lowest type, a nonzero moving projection, and specified compact long operators with their image comparison. Multiplicity one gives a real normalization of each selected form; positivity proves that the normalizing scalar is positive. A real split parameter displacement gives real scalar evaluation of the moving action: the actual normalized inducing differential has the same Levi action and fixed modular term at both parameters. Compact covariance and the integrated compact pairing then give symmetry. The tensor map of this moving action is an actual compact intertwiner, and nonzero evaluation on its detecting isotypic space gives a real Lie element and a nonzero matrix coefficient between the lowest and detecting isotypic spaces. For an intermediate factor specified by compact integrals and meromorphic continuation, a central displacement fixes the continued operator at every common regular value. The complementary factor is specified as a finite composition on the detecting multiplicities. Its local coefficient maps are defined only on subrepresentations containing the contributing local isotypic spaces. The complete branching and Frobenius identities prove injectivity of each multiplicity map, hence injectivity of the complementary factor and constant detecting dimension. The polynomial Gram and leading-coefficient arguments give a negative vector at zero for the original positive-on-lowest-type form. The positive lowest-type vector and the negative detecting vector are obtained without an ambient Lie algebra. A common nonzero real bottom-layer factor transfers the two signs to any specified ambient subspace. The general first-level formulation uses the given compact types, tangent representation and costs, and requires no semisimplicity of the ambient Lie algebra. For a tensor bottom layer, nondegeneracy on the specified nonzero spectator lowest-type space supplies a nonisotropic vector; its Hermitian value gives the common nonzero real comparison factor. The Cartan-pair version follows as a corollary. These implications are assembled in verified theorems.

**Proof plan.**

1. A step of length at most one cannot cross an omitted interval of width greater than one. Apply the external signature propositions to exclude larger spectral steps and the two boundary witnesses to bound the chain attached to zero.
2. Reflection invariance gives $B(\beta,\beta)\langle x,\beta^\vee\rangle=2B(x,\beta)$. Evaluate this identity in the stated coordinates and use the grading to determine the nilradical root shapes. For terminal separation, a change of sign would have distance equal to the sum of the two absolute coordinates, contradicting the terminal lower bound.
3. Evaluate the normalized inducing differential and subtract the compact differential. Substitute the two projected actions in the intertwining identity and apply the established meromorphic continuation result. For the actual principal series, compute the Cartan, upper-root and compact-generator differentials along the integrated rank-one rotation, then differentiate its Fourier modes. Apply the Leibniz identity twice to obtain the connection-Laplacian product rule.
4. Use multiplicity one and the compact multiplicity equivalences to fix the selected summand. Commute a continuous fiber map with the convergent integral and extend naturality meromorphically. Evaluate the central displacement on the split components to prove constancy of the compact integral. Extend the congruence by continuity and pass to quotients by the radicals.
5. The long-operator image equivalence identifies the detecting multiplicity with its rank. The fixed factor and complementary injectivity make that rank constant. Apply the existing selected-deformation negativity theorem and transfer the two signs by the supplied bottom-layer comparison.

**Scope.** All representation and comparison hypotheses are explicit. The unitary propositions require their standard matrix, highest-weight, tangent and central-character interpretation, together with the selected subquotient of the prescribed principal-series and middle-degree cohomological inductions; each split exponent remains attached to its block. Lemma 3.3 uses Hypothesis 2.2 and actual bottom-layer comparisons to exclude negative witnesses. Lemmas 3.4 and 3.5 use the selected subquotient supplied by the lowest-type correspondence and the cited good-range irreducibility assertion; the realization isomorphism is proved. Theorem 2.3 is unchanged. Each classical application must supply its coordinate description and selected datum. The regular sorting isometry is proved from an actual compact and enveloping intertwiner between the prescribed presentations of the independently selected quotients. Compact orthogonality and polynomial Gram coefficients on spanning projected enveloping families are derived; the selected submodules may vary. The equality-parameter assembly derives the regular Gram identity from actual sorting maps on the selected stable submodules and a fixed unitary lowest-type identification. The generating families and their polynomial coefficients are constructed from the affine compact actions, and specialization gives the selected isometry. The parabolic application supplies its regular sorting maps and normalized lowest-type identification. The assembled deformation theorem now uses actual compact long operators and forms merely positive on the lowest type. Separate comparison theorems identify a selected simple quotient by multiplicity one, or identify the long image through normalized forms. The chosen parabolic family must still supply the required image and local factorization data. The general Section 3 results do not establish the later family-specific hypotheses.
