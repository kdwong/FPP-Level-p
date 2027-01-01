import SharedGK.Modules.Basic
import AlgebraicFPP.ClassicalSignatureTransfer
import AlgebraicFPP.GeneralLinearFirstLevel

/-! Scope of the classical comparison. The external assumptions are
stated individually, in the coordinates of the original groups.
The three genuine hypotheses of §7 are arguments of the two results. -/

noncomputable section
open LieAlgebra Matrix WithConv Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 680000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSix SectionNine

open ClassicalLinearRealGroup Complexification
open SectionFour

open SectionSeven
variable {G : Type} [CommRing G] [HopfAlgebra ℝ G]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]

namespace External

/-- Cartan's classification, for a real simple Lie algebra with simple
classical complexification. Isomorphism of real Lie algebras suffices. -/
axiom real_forms : ClassicalLieClassification

/-- Dong–Wong, Conjecture 2.7, proved in §4, for complex groups. -/
axiom complex_classical (H : ClassicalLinearRealGroup G) : ComplexClassicalFirstLevel H

/-- Wong, §§6–7, Lemma 7.2 and proof of Conjecture 2.15,
with a fixed character on the scalar circle. -/
axiom unitary_degrees : ScalarCircle.UnitaryDegrees

/-- Rank-one normalization on the least degrees, before Weyl translation.
See Knapp–Stein II, Proposition 7.5, and Adams–van Leeuwen–Trapa–Vogan,
pp. 62–63 and Proposition 14.2. -/
axiom relative_scalar : RelativeLowestScalarStatement

/-- Knapp–Stein II, §§6–8 and Arthur, Theorem 2.1, in the compact
realization with compatible normalizations on associated flags. -/
axiom split_integrals : SplitFlagSeries.NormalizedStandardIntegralsStatement

/-- Adams–van Leeuwen–Trapa–Vogan, Theorem 6.1 and Propositions 6.6(2)
and 14.2, on an irreducible tempered summand in the zero Levi. -/
axiom split_image : PositiveSplitIntertwinerStatement

/-- Salamanca-Riba–Vogan, Propositions 4.1–4.2 and Theorem 4.3,
with the real discrete-series parametrization. -/
axiom symplectic_classification : OrdinaryInduction.SRV.SymplecticClassificationStatements

/-- Salamanca-Riba–Vogan, Proposition 4.2 and Theorem 4.3, in standard
order as in Adams–van Leeuwen–Trapa–Vogan, (6.4). -/
axiom split_correspondence :
  SectionFour.OrdinaryCorrespondenceStatement HasSplitParameter scalarDiscreteParameter

/-- Normalized associated operators for quaternionic symplectic flags.
The strictly positive assertion is on the chosen tempered summand. -/
axiom quaternionic_integrals : SectionFive.QuaternionicStandardIntertwinersStatement.{0}

/-- Li–Paul–Tan–Zhu, (2.9)–(2.11), with enlarged discrete data
and the submodule realization after Definition 2.10. -/
axiom symplectic_correspondence : SectionFive.OrdinaryCorrespondenceStatement

end External

/-- Theorem 1.1 relative to the three genuine hypotheses of §7. -/
theorem theorem11_of_genuine_data (H : ClassicalLinearRealGroup G)
    (planes : PlaneInductionTheorems) (lines : SplitOrdinaryCorrespondence)
    (integrals : FinePrincipalIntegrals) :
    LeftTheorem11 G H :=
  theorem11_of_genuine_and_classical_data H External.real_forms
    (External.complex_classical H) External.good_range External.unitary_degrees
    External.relative_scalar External.split_integrals External.split_image
    External.symplectic_classification External.split_correspondence
    External.quaternionic_integrals External.symplectic_correspondence planes lines integrals

/-- Corollary 10.2 for the finite product, with the same three hypotheses. -/
theorem corollary102_of_genuine_data (F : ClassicalFactor) (L : List ClassicalFactor)
    (planes : PlaneInductionTheorems) (lines : SplitOrdinaryCorrespondence)
    (integrals : FinePrincipalIntegrals)
    {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] :
    let M := ProductFactor.finiteProduct F.factor (L.map ClassicalFactor.factor)
    ∀ (P : CartanPair A M.g) (K : CompactRealization A)
      (f : A →ₐc[ℝ] M.A),
      (∀ k : A →ₐ[ℝ] ℝ, ∃ t : M.A →ₐ[ℝ] ℝ, t.comp f.toAlgHom = k) →
      M.P.theta = P.theta → Inflation.PreservesAdjoint P M.P f →
      ∀ D : CompactWeightData P, D.HasKillingNorm →
      ∀ C : PositiveCartan (ℂ ⊗[ℝ] M.g),
        LeftFirstLevelAssertion K.linearlyReductive D C := by
  apply corollary102_of_real_cover F L
  exact fun N _ ↦ theorem11_of_genuine_data N.G planes lines integrals

#print axioms theorem11_of_genuine_data
#print axioms corollary102_of_genuine_data
end ClassicalFPP.ABPTV
