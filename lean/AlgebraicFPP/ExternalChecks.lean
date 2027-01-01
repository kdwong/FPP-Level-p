import SharedGK.Modules.Basic
import AlgebraicFPP.ClassicalReferences
import AlgebraicFPP.GeneralLinearProposition

/-! Printed statements and dependencies for the classical cases.
The explicit hypotheses and the external axioms are recorded separately. -/

set_option Elab.async false
set_option pp.fullNames true
set_option pp.proofs true
set_option maxHeartbeats 800000

#print ClassicalFPP.SectionSix.External.hermitian_involution
#print ClassicalFPP.SectionSix.External.ordinary_quotient
#print ClassicalFPP.SectionSix.External.unitary_induction
#print ClassicalFPP.SectionSix.External.normalized_integrals
#print ClassicalFPP.SectionNine.External.complex_spherical
#print ClassicalFPP.SectionNine.External.real_correspondence
#print ClassicalFPP.SectionNine.External.quaternionic_correspondence
#print ClassicalFPP.ABPTV.External.good_range
#print ClassicalFPP.ABPTV.External.real_forms
#print ClassicalFPP.ABPTV.External.complex_classical
#print ClassicalFPP.ABPTV.External.unitary_degrees
#print ClassicalFPP.ABPTV.External.relative_scalar
#print ClassicalFPP.ABPTV.External.split_integrals
#print ClassicalFPP.ABPTV.External.split_image
#print ClassicalFPP.ABPTV.External.symplectic_classification
#print ClassicalFPP.ABPTV.External.split_correspondence
#print ClassicalFPP.ABPTV.External.quaternionic_integrals
#print ClassicalFPP.ABPTV.External.symplectic_correspondence

#check ClassicalFPP.SectionSix.integral_projection
#check ClassicalFPP.ABPTV.real_orthogonal_labels
#check ClassicalFPP.ABPTV.quaternionic_angular_characters
#check ClassicalFPP.ABPTV.descent_of_genuine_data
#check ClassicalFPP.ABPTV.theorem11_of_genuine_and_classical_data
#check ClassicalFPP.ABPTV.corollary102_of_genuine_and_classical_data
#check ClassicalFPP.SectionNine.lemma91_real
#check ClassicalFPP.SectionNine.lemma91_quaternionic
#check ClassicalFPP.SectionNine.lemma91_complex
#check ClassicalFPP.ABPTV.proposition92_real
#check ClassicalFPP.ABPTV.proposition92_quaternionic
#check ClassicalFPP.ABPTV.InvariantDifferentials.theorem11_real_linear_case
#check ClassicalFPP.ABPTV.InvariantDifferentials.theorem11_quaternionic_linear_case
#check ClassicalFPP.ABPTV.theorem11_of_genuine_data
#check ClassicalFPP.ABPTV.corollary102_of_genuine_data

#print axioms ClassicalFPP.OrdinaryGrading.BlockAxes.IntegralFormula.factors
#print axioms ClassicalFPP.OrdinaryGrading.OrthogonalAxes.LineAxes.AssociatedIntegrals.operators
#print axioms ClassicalFPP.SectionSix.InvolutiveCriterion.twist
#print axioms ClassicalFPP.SectionSix.integral_analytic_laws
#print axioms ClassicalFPP.SectionSix.integral_projection_of_standard
#print axioms ClassicalFPP.SectionSix.UnitaryInduction.commutant
#print axioms ClassicalFPP.OrdinaryGrading.BlockAxes.NormalizedOnFlags.integral
#print axioms ClassicalFPP.SectionSix.standard_intertwiners_of_discrete_flags
#print axioms ClassicalFPP.SectionSix.integral_projection_of_induction
#print axioms ClassicalFPP.SectionSix.integral_projection
#print axioms ClassicalFPP.SectionNine.Rows.RealChange.selected
#print axioms ClassicalFPP.SectionNine.TypeC.Change.selected
#print axioms ClassicalFPP.SectionNine.SphericalAdjointStatement.exponents
#print axioms ClassicalFPP.SectionNine.FullLevi.Block.transfer
#print axioms ClassicalFPP.SectionNine.FullLevi.Factors.real
#print axioms ClassicalFPP.SectionNine.FullLevi.Factors.quaternionic
#print axioms ClassicalFPP.SectionNine.TypeBD.Matrices.RealLeviSpectrum.standard
#print axioms ClassicalFPP.ABPTV.QuaternionicLeviTheorem.angular_characters
#print axioms ClassicalFPP.ABPTV.ReflectionPair.exists_restriction
#print axioms ClassicalFPP.ABPTV.ReflectionCosets.section_extension
#print axioms ClassicalFPP.ABPTV.ReflectionCosets.separates_on_component
#print axioms ClassicalFPP.SectionNine.TypeBD.PlaneProduct.negative
#print axioms ClassicalFPP.SectionNine.TypeBD.PlaneProduct.determinant_one
#print axioms ClassicalFPP.OrdinaryInduction.NormalizedData.embedding_of_evaluation
#print axioms ClassicalFPP.ABPTV.ReflectionPair.finite_extension
#print axioms ClassicalFPP.ABPTV.ReflectionPair.onto_restriction
#print axioms ClassicalFPP.OrdinaryInduction.NormalizedData.ordinary_restriction_iso
#print axioms ClassicalFPP.OrdinaryInduction.NormalizedData.halfTrace_inverseRadical
#print axioms ClassicalFPP.OrdinaryInduction.NormalizedData.restricted_evaluation_law
#print axioms ClassicalFPP.OrdinaryInduction.NormalizedData.trivial_scalar_action
#print axioms ClassicalFPP.SectionNine.TypeBD.PlaneProduct.OnPlanes.at_point
#print axioms ClassicalFPP.SectionNine.TypeBD.PlaneProduct.IsBlockInclusion.determinant
#print axioms ClassicalFPP.SectionNine.TypeBD.PlaneFrame.determinant_product
#print axioms ClassicalFPP.SectionNine.TypeBD.PlaneFrame.scalar_central
#print axioms ClassicalFPP.SectionNine.TypeBD.Matrices.FullPlaneFlag.restriction_iso
#print axioms ClassicalFPP.SectionNine.TypeBD.Matrices.FullPlaneInduction.restriction
#print axioms ClassicalFPP.ABPTV.RealLeviTheorem.labels
#print axioms ClassicalFPP.ABPTV.real_orthogonal_labels
#print axioms ClassicalFPP.ABPTV.quaternionic_angular_characters
#print axioms ClassicalFPP.ABPTV.descent_of_genuine_data
#print axioms ClassicalFPP.ABPTV.theorem11_of_genuine_and_classical_data
#print axioms ClassicalFPP.ABPTV.corollary102_of_genuine_and_classical_data
#print axioms ClassicalFPP.SectionNine.lemma91_real
#print axioms ClassicalFPP.SectionNine.lemma91_quaternionic
#print axioms ClassicalFPP.SectionNine.lemma91_complex
#print axioms ClassicalFPP.ABPTV.proposition92_real
#print axioms ClassicalFPP.ABPTV.proposition92_quaternionic
#print axioms ClassicalFPP.ABPTV.InvariantDifferentials.theorem11_real_linear_case
#print axioms ClassicalFPP.ABPTV.InvariantDifferentials.theorem11_quaternionic_linear_case
#print axioms ClassicalFPP.ABPTV.theorem11_of_genuine_data
#print axioms ClassicalFPP.ABPTV.corollary102_of_genuine_data
