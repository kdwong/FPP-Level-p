import AlgebraicFPP.ParabolicInductionStage
import AlgebraicFPP.RelativeNormalizedKernel
import AlgebraicFPP.SubquotientTransport

/-! Lifting a relative subquotient through normalized parabolic quotients. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SectionFour.RelativeNormalizedInductionData
open RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g l : Type}
  [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : RelativeNormalizedInductionData P L)

/-- Membership in the middle induction persists when the parabolic
coefficient is replaced by a normalized module mapping onto it. -/
def LiftsFromQuotients (Z : Representations.{0} P) (U : Representations.{0} L) : Prop :=
  ∀ (V : Representations.{0} N.parabolicPair), N.NormalizedKernel V →
    ∀ q : V ⟶ N.normalizedInflationFunctor.obj U, Function.Surjective (linearMap q) →
      Representations.IsSubquotient Z (N.stage.induced N.degree V)

end SectionFour.RelativeNormalizedInductionData

end ClassicalFPP
