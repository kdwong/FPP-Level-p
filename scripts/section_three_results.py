"""Declarations corresponding to the numbered general results of Section 3."""


CONDITIONAL_PROOFS = {"3.1", "3.2", "3.3", "3.4", "3.5", "3.12"}


PROOFS = {
    "3.1": {
        "modules": ["ClassicalFPP.SectionThreeUnitary"],
        "declarations": ["ClassicalFPP.standardUnitaryTheorem31"],
    },
    "3.2": {
        "modules": ["ClassicalFPP.SectionThreeUnitary"],
        "declarations": ["ClassicalFPP.standardUnitaryTheorem32"],
    },
    "3.3": {
        "modules": ["ClassicalFPP.SectionThreeSignatureTransfer"],
        "declarations": [
            "ClassicalFPP.UnitaryMatrixCoordinates.signed_spectral_separation_of_bottom_layer_transfer",
            "ClassicalFPP.UnitaryMatrixCoordinates.zero_chain_absolute_bound_of_bottom_layer_transfer",
        ],
    },
    "3.4": {
        "modules": ["ClassicalFPP.SectionThreeClassicalRange", "ClassicalFPP.SectionThreeTypeARange",
                    "ClassicalFPP.BottomLayerApplications", "ClassicalFPP.SectionThreeSelectedRealization"],
        "declarations": [
            "ClassicalFPP.SectionThree.separated_classical_parabolic_good_range",
            "ClassicalFPP.SectionThree.separated_typeA_parabolic_good_range",
            "ClassicalFPP.SectionThree.separated_classical_realization_of_theorem23",
            "ClassicalFPP.SectionThree.separated_typeA_realization_of_theorem23",
        ],
    },
    "3.5": {
        "modules": ["ClassicalFPP.SectionThreeTerminalTransfer", "ClassicalFPP.SectionThreeTerminalRange",
                    "ClassicalFPP.BottomLayerApplications", "ClassicalFPP.SectionThreeSelectedRealization"],
        "declarations": [
            "ClassicalFPP.UnitaryMatrixCoordinates.terminal_typeB_positive_of_bottom_layer_transfer",
            "ClassicalFPP.UnitaryMatrixCoordinates.terminal_typeD_positive_of_bottom_layer_transfer",
            "ClassicalFPP.SectionThree.terminal_typeB_parabolic_good_range",
            "ClassicalFPP.SectionThree.terminal_typeD_parabolic_good_range",
            "ClassicalFPP.UnitarySignatureContext.spectral_steps_le_one_of_theorem23",
            "ClassicalFPP.SectionThree.terminal_typeB_realization_of_theorem23",
            "ClassicalFPP.SectionThree.terminal_typeD_realization_of_theorem23",
        ],
    },
    "3.6": {
        "modules": ["ClassicalFPP.SectionThreeOriginalCompactPicture",
                    "ClassicalFPP.SectionThreeParabolicNormalization",
                    "ClassicalFPP.SectionThreeCompactProjection"],
        "declarations": [
            "ClassicalFPP.NormalizedParabolic.exists_parameterCompactLieAction_with_evaluation",
            "ClassicalFPP.NormalizedParabolic.halfModularCharacter_differential_of_parabolic_decomposition",
            "ClassicalFPP.NormalizedParabolic.normalized_inducing_apply_of_nilradical_weights",
            "ClassicalFPP.NormalizedParabolic.compact_picture_evaluation_of_nilradical_weights",
            "ClassicalFPP.CompactSections.compactInducedLieAction_section_formula",
            "ClassicalFPP.hermitian_isotypic_projection_natural",
            "ClassicalFPP.SectionThree.compact_isotypic_nonvanishing_iff",
        ],
    },
    "3.7": {
        "modules": ["ClassicalFPP.SectionThreeTransition", "ClassicalFPP.CompactTransition"],
        "declarations": [
            "ClassicalFPP.SectionThree.transition_of_projected_actions",
            "ClassicalFPP.compact_transition_meromorphic",
        ],
    },
    "3.8": {
        "modules": ["ClassicalFPP.SectionThreeRankOneAction", "ClassicalFPP.SectionThreeSl2Factorization",
                    "ClassicalFPP.SectionThreeCircle"],
        "declarations": [
            "ClassicalFPP.SectionThree.normalized_principal_series_raising_vector",
            "ClassicalFPP.SectionThree.sl2_upperTriangular_rotation_factorization",
            "ClassicalFPP.SectionThree.real_line_pair_degrees",
        ],
    },
    "3.9": {
        "modules": ["ClassicalFPP.SectionThreeCasimir", "ClassicalFPP.CompactCasimirTransition"],
        "declarations": [
            "ClassicalFPP.SectionThree.connection_laplacian_product_rule",
            "ClassicalFPP.compact_casimir_transition_constant",
        ],
    },
    "3.10": {
        "modules": ["ClassicalFPP.SectionThreeSelection", "ClassicalFPP.SectionThreeIntegralNaturality"],
        "declarations": [
            "ClassicalFPP.SectionThree.selected_tempered_index_fixed",
            "ClassicalFPP.SectionThree.meromorphic_naturality_of_convergent_integrals",
        ],
    },
    "3.11": {
        "modules": ["ClassicalFPP.SectionThreeSelectedSorting",
                    "ClassicalFPP.SectionThreeSortingSpecialization"],
        "declarations": [
            "ClassicalFPP.SectionThree.selected_sorting_isotypic_isometry",
            "ClassicalFPP.SectionThree.selected_sorting_at_equality_of_affine_compact_families",
        ],
    },
    "3.12": {
        "modules": ["ClassicalFPP.SectionThreeNormalizedDeformation", "ClassicalFPP.SectionThreeLocalFactors",
                    "ClassicalFPP.SectionThreeLeviProductTransfer", "ClassicalFPP.SectionThreeCentralFactor",
                    "ClassicalFPP.BottomLayerApplications"],
        "declarations": [
            "ClassicalFPP.SectionThree.standardIntertwiner_on_multiplicity_constant_of_central_integral",
            "ClassicalFPP.SectionThree.StandardIntertwinerFactorization.multiplicity_injective_of_local",
            "ClassicalFPP.SectionThree.LeviProductPresentation.spectator_slice",
            "ClassicalFPP.SectionThree.normalized_compact_deformation_and_transfer_of_levi_product",
        ],
    },
}
