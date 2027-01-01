import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralOrdinaryReferences
import AlgebraicFPP.GeneralLinearReferences
import AlgebraicFPP.ClassicalCasesCorollary102

/-! In the reduction of Theorem 1.1 we now use the integral projection of
§6 and the two angular comparisons of §9. The three premises for the
genuine case of §7 are displayed separately. -/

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

theorem descent_of_genuine_data (planes : PlaneInductionTheorems)
    (lines : SplitOrdinaryCorrespondence) (integrals : FinePrincipalIntegrals) :
    OrthogonalImagesByDescent :=
  orthogonal_descent_of_integral planes lines integrals integral_projection

/-- The first-level assertion with the genuine hypotheses separated. -/
theorem theorem11_of_genuine_and_classical_data (H : ClassicalLinearRealGroup G)
    (hc : ClassicalLieClassification) (hdw : ComplexClassicalFirstLevel H)
    (hkv : LeftGoodRangeTheorem)
    (hw : ScalarCircle.UnitaryDegrees)
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements)
    (hord : SectionFour.OrdinaryCorrespondenceStatement HasSplitParameter scalarDiscreteParameter)
    (hQuaternionicKS : SectionFive.QuaternionicStandardIntertwinersStatement.{0})
    (hord₅ : SectionFive.OrdinaryCorrespondenceStatement)
    (planes : PlaneInductionTheorems) (lines : SplitOrdinaryCorrespondence)
    (integrals : FinePrincipalIntegrals) :
    LeftTheorem11 G H :=
  theorem11_of_classical_cases H hc hdw hkv hw hRelScalar hIntegrals hSplitImage
    hSRV hord hQuaternionicKS hord₅ (descent_of_genuine_data planes lines integrals)
    real_orthogonal_labels quaternionic_angular_characters

/-- Corollary 10.2 for the nonempty product of classical linear factors.
The complex case is needed only on the given list of factors. -/
theorem corollary102_of_genuine_and_classical_data (F : ClassicalFactor) (L : List ClassicalFactor)
    (hc : ClassicalLieClassification) (hdw : ∀ N ∈ F :: L, ComplexClassicalFirstLevel N.G)
    (hkv : LeftGoodRangeTheorem)
    (hw : ScalarCircle.UnitaryDegrees)
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements)
    (hord : SectionFour.OrdinaryCorrespondenceStatement HasSplitParameter scalarDiscreteParameter)
    (hQuaternionicKS : SectionFive.QuaternionicStandardIntertwinersStatement.{0})
    (hord₅ : SectionFive.OrdinaryCorrespondenceStatement)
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
  intro N hN
  exact theorem11_of_genuine_and_classical_data N.G hc (hdw N hN) hkv hw hRelScalar
    hIntegrals hSplitImage hSRV hord hQuaternionicKS hord₅ planes lines integrals

#print axioms descent_of_genuine_data
#print axioms theorem11_of_genuine_and_classical_data
#print axioms corollary102_of_genuine_and_classical_data
end ClassicalFPP.ABPTV
