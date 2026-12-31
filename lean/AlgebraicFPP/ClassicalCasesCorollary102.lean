import SharedGK.Modules.Basic
import AlgebraicFPP.Paper
import AlgebraicFPP.ProductCoverCorollary

noncomputable section
open LieAlgebra Matrix WithConv Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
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

/-- Corollary 10.2 for the nonempty product of classical linear factors.
The complex case is needed only on the given list of factors. -/
theorem corollary102_of_classical_cases (F : ClassicalFactor) (L : List ClassicalFactor)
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
    (hproj : OrthogonalImagesByDescent)
    (hR : OrthogonalLabelCharacters) (hQ : QuaternionicAngularCharacters)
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
  exact theorem11_of_classical_cases N.G hc (hdw N hN) hkv hw hRelScalar hIntegrals
    hSplitImage hSRV hord hQuaternionicKS hord₅ hproj hR hQ

end ClassicalFPP.ABPTV
