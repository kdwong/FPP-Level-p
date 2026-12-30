import AlgebraicFPP.RealFormCoordinates
import AlgebraicFPP.OrthogonalLabelCharacters
import AlgebraicFPP.StandardExistence
import AlgebraicFPP.UnitaryRealizationSigns
import AlgebraicFPP.OrthogonalAngularCharacters
import AlgebraicFPP.QuaternionicAngularCharacter
import AlgebraicFPP.GoodRangeLeftToAll
import SharedGK.Modules.Basic
import AlgebraicFPP.ClassicalCases
import AlgebraicFPP.GoodRangeAllPairs
import AlgebraicFPP.SymplecticGoodRange
import AlgebraicFPP.CompactGoodRange
import AlgebraicFPP.OrthogonalResidualImages
import AlgebraicFPP.SplitSymplecticTheorem
import AlgebraicFPP.QuaternionicSymplecticTheorem
import AlgebraicFPP.StarOriginalTheorem
import AlgebraicFPP.SpecialUnitaryLinearForm
import AlgebraicFPP.UnitaryDegrees
import AlgebraicFPP.QuaternionicOriginalTheorem
import AlgebraicFPP.RealOriginalTheorem
import AlgebraicFPP.LeftMain

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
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
variable {G : Type} [CommRing G] [HopfAlgebra ℝ G]
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)

open SectionFour

/-- The implication on p. 68 of the paper. The conclusion uses left
derived induction in degree S. The hypotheses on residual series,
ordinary correspondences and intertwining operators record the precise
family results needed for this reduction. -/
theorem theorem11_of_classical_cases (H : ClassicalLinearRealGroup G)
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
    (hproj : OrthogonalResidualImages)
    (hR : OrthogonalLabelCharacters) (hQ : QuaternionicAngularCharacters) :
    LeftTheorem11 G H := by
  have hu : UnitaryRealizations := unitary_realizations
  apply (leftTheorem11_iff H).mpr
  apply theorem11_of_real_forms H hc.cartan hdw
  letI := H.simple
  intro A a b P h
  letI := P.complex_isKilling
  intro m
  cases m with
  | compact ht =>
      exact ClassicalGoodRange.compact hkv.right H P ht
  | symplectic e =>
      exact SectionFour.theorem11_split H hRelScalar hIntegrals hSplitImage e hSRV
        hu hord (ClassicalGoodRange.split hkv.right _)
  | symplecticSignature hn e =>
      exact SectionFive.theorem11_quaternionic H hQuaternionicKS hn e
        hu hord₅ (ClassicalGoodRange.quaternionic hkv.right _ _)
  | orthogonal order hδ e =>
      exact theorem11_signature_of_images order hδ e hu.summands hkv.all_pairs hproj
  | orthogonalStar M =>
      refine InvariantDifferentials.theorem11_star (H := H) LieEquiv.refl P M ?_ hu.summands
      intro _ B _ _ _ Q K hr hk
      exact hkv.right Q K hr hk
  | unitarySignature M ht hr =>
      exact ScalarCircle.theorem11_special_unitary_of_lie_coordinates H LieEquiv.refl
        P.theta P.isCartan M ht hr (hw P.theta P.isCartan M ht hr)
  | realLinear hn M ht hr =>
      exact InvariantDifferentials.theorem11_real (H := H) LieEquiv.refl
        P.theta P.isCartan M ht hr hn hkv.right (OrthogonalAngularCharacters.angular hR.characters)
  | quaternionicLinear M ht hr =>
      exact InvariantDifferentials.theorem11_quaternionic H LieEquiv.refl
        P.theta P.isCartan M ht hr hkv.right hQ.angular

end ClassicalFPP.ABPTV
