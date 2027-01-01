import ClassicalFPP
import AlgebraicFPP.IntegralImageInStages
import AlgebraicFPP.TemperedCommutantOrientation
import AlgebraicFPP.PlaneExchangeOrientation
import AlgebraicFPP.SpinTemperedRestriction
import AlgebraicFPP.SpinPrincipalProjection
import AlgebraicFPP.IntegralSpectrumOrder
import AlgebraicFPP.PlaneParitySpaces
import AlgebraicFPP.SpinOppositionSelection
import AlgebraicFPP.VoganLeviComparison
import AlgebraicFPP.VoganSmallTypes

/-! Dependencies of the principal results in Sections 1–10, including the auxiliary
lemmas for each family. The hypotheses of the conditional results remain explicit. -/

-- 1.1
#print axioms ClassicalFPP.ABPTV.theorem11_of_classical_cases
#print axioms ClassicalFPP.ABPTV.LeftTheorem11
#print axioms ClassicalFPP.ABPTV.LeftFirstLevelAssertion

-- 2.1
#print axioms ClassicalFPP.ABPTV.firstLevel

-- 2.2
#print axioms ClassicalFPP.ABPTV.InvariantHermitianForm.PositiveOnFirstNoncompactLevel

-- 2.4
#print axioms ClassicalFPP.ABPTV.hermitianCriterion_of_compactRealForm
#print axioms ClassicalFPP.ABPTV.cartanTwist_iff_hermitian_of_pairing

-- 3.1
#print axioms ClassicalFPP.standardUnitaryTheorem31_direct

-- 3.2
#print axioms ClassicalFPP.standardUnitaryTheorem32_direct

-- 3.3
#print axioms ClassicalFPP.ABPTV.UnitarySignatureContext.lemma33a
#print axioms ClassicalFPP.ABPTV.UnitarySignatureContext.lemma33b

-- 3.4
#print axioms ClassicalFPP.ABPTV.ClassicalSelection.lemma34

-- 3.5
#print axioms ClassicalFPP.ABPTV.ClassicalSelection.lemma35_B
#print axioms ClassicalFPP.ABPTV.ClassicalSelection.lemma35_D

-- 3.6
#print axioms ClassicalFPP.SectionThree.lemma36

-- 3.7
#print axioms ClassicalFPP.SectionThree.lemma37

-- 3.8
#print axioms ClassicalFPP.SectionThree.normalized_principal_series_raising_vector

-- 3.9
#print axioms ClassicalFPP.SectionThree.lemma39

-- 3.10
#print axioms ClassicalFPP.SectionThree.lemma310

-- 3.11
#print axioms ClassicalFPP.SectionThree.lemma311

-- 3.12
#print axioms ClassicalFPP.SectionThree.theorem312

-- 4.1
#print axioms ClassicalFPP.SectionFour.originalLowest_signedContent_projection

-- 4.2
#print axioms ClassicalFPP.SectionFour.original_lemma42_all_content_levels
#print axioms ClassicalFPP.SectionFour.original_lemma42

-- 4.3
#print axioms ClassicalFPP.SectionFour.original_proposition43

-- 4.4
#print axioms ClassicalFPP.SectionFour.original_lemma44

-- 4.5
#print axioms ClassicalFPP.SectionFour.original_proposition45

-- 4.6
#print axioms ClassicalFPP.SectionFour.plateau_complete_content_blocks
#print axioms ClassicalFPP.SectionFour.exists_plateau_normal_form

-- 4.7
#print axioms ClassicalFPP.SectionFour.lemma47_original_multiplicity
#print axioms ClassicalFPP.SectionFour.lemma47_enlarged_data

-- 4.8
#print axioms ClassicalFPP.SplitSymplecticEnd.symplectic_end_original_knappStein_transition
#print axioms ClassicalFPP.SplitSymplecticEnd.endComponent_transition_constant

-- 4.9
#print axioms ClassicalFPP.SectionFour.RealPlane.real_plane_exchange_transition

-- 4.10
#print axioms ClassicalFPP.SectionFour.original_proposition410
#print axioms ClassicalFPP.SectionFour.theorem11_split

-- 5.1
#print axioms ClassicalFPP.SectionFive.original_lemma51_all_ranks

-- 5.2
#print axioms ClassicalFPP.SectionFive.original_proposition52
#print axioms ClassicalFPP.SectionFive.proposition52_retained_constituent

-- 5.3
#print axioms ClassicalFPP.SectionFive.quaternionic_proposition53_first_level
#print axioms ClassicalFPP.SectionFive.theorem11_quaternionic

-- 6.1
#print axioms ClassicalFPP.SectionSix.lemma61_contents

-- 6.2
#print axioms ClassicalFPP.SectionSix.proposition62
#print axioms ClassicalFPP.SectionSix.proposition62_on_cover

-- 6.3
#print axioms ClassicalFPP.SectionSix.lemma63_coordinates
#print axioms ClassicalFPP.SectionSix.lemma63_multiplicity

-- 6.4
#print axioms ClassicalFPP.SectionSix.RetainedSpectrum.relabel
#print axioms ClassicalFPP.SectionSix.OrdinarySigns.of_relabelling
#print axioms ClassicalFPP.SectionSix.IntegralDatum.sorted_of_induction_in_stages
#print axioms ClassicalFPP.SectionSix.proposition64

-- 7.1
#print axioms ClassicalFPP.SectionSeven.SelectedSpinImage.of_tempered_restrictions
#print axioms ClassicalFPP.SectionSeven.twisted_standard_image
#print axioms ClassicalFPP.SectionSeven.oddOpposition_of_standard_modules
#print axioms ClassicalFPP.SectionSix.projected_spin_images_of_stages
#print axioms ClassicalFPP.SectionSeven.lemma71

-- 7.2
#print axioms ClassicalFPP.SectionSeven.proposition72
#print axioms ClassicalFPP.SectionSeven.proposition72_signature

-- 7.3
#print axioms ClassicalFPP.SectionSeven.lemma73
#print axioms ClassicalFPP.SectionSeven.lemma73_ambient

-- 7.4
#print axioms ClassicalFPP.SectionSeven.exchange_transition
#print axioms ClassicalFPP.SectionSeven.endAction_ne
#print axioms ClassicalFPP.SectionSeven.exchange_weights
#print axioms ClassicalFPP.SectionSeven.end_lowest

-- 7.5
#print axioms ClassicalFPP.SectionSeven.lemma75_of_commutant
#print axioms ClassicalFPP.SectionSeven.induced_orientation_selected
#print axioms ClassicalFPP.SectionSeven.Orientation.exchange_parts
#print axioms ClassicalFPP.SectionSeven.Orientation.ofPlaneBasis
#print axioms ClassicalFPP.SectionSeven.Orientation.parityOp_eigenspace
#print axioms ClassicalFPP.SectionSeven.Orientation.preserves_plane_exchange
#print axioms ClassicalFPP.SectionSeven.lemma75

-- Descent from the spin cover
#print axioms ClassicalFPP.SectionSix.rotation_quotient
#print axioms ClassicalFPP.SectionSix.firstLevel_by_descent
#print axioms ClassicalFPP.SectionSix.theorem11_signature_by_descent

-- 8.1
#print axioms ClassicalFPP.ABPTV.lemma81
#print axioms ClassicalFPP.ABPTV.lemma81_determinant_series
#print axioms ClassicalFPP.ABPTV.lemma81_subquotient
#print axioms ClassicalFPP.ABPTV.InvariantDifferentials.theorem11_star

-- 9.1
#print axioms ClassicalFPP.SectionNine.lemma91_real
#print axioms ClassicalFPP.SectionNine.lemma91_quaternionic

-- 9.2
#print axioms ClassicalFPP.SectionNine.Rows.RealChange.vogan_row
#print axioms ClassicalFPP.SectionNine.TypeC.Change.vogan_row
#print axioms ClassicalFPP.SectionNine.negativeIndexAtLeast_of_vogan
#print axioms ClassicalFPP.SectionNine.VoganFactorTransfer.of_levi
#print axioms ClassicalFPP.SectionNine.TypeBD.Matrices.proposition92_real_of_inducing_spectrum
#print axioms ClassicalFPP.SectionNine.TypeC.Matrices.proposition92_quaternionic_of_inducing_spectrum
#print axioms ClassicalFPP.ABPTV.InvariantDifferentials.theorem11_real
#print axioms ClassicalFPP.ABPTV.InvariantDifferentials.theorem11_quaternionic

-- 10.1
#print axioms ClassicalFPP.ABPTV.Inflation.lemma101
#print axioms ClassicalFPP.ABPTV.Inflation.lemma101_left
#print axioms ClassicalFPP.ABPTV.Inflation.lemma101_left_connected

-- 10.2
#print axioms ClassicalFPP.ABPTV.corollary102_of_classical_cases
#print axioms ClassicalFPP.ABPTV.corollary102_of_theorem11
