import AlgebraicFPP.InductionStageCompact
import ClassicalFPP.LieRestrictionProjectivity
import ClassicalFPP.SphericalMomentsIntegral

/-! Exactness before applying the derived Zuckerman functor. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]
namespace InductionStage
variable (I : InductionStage P B)

/-- Reductivity of the common compact group gives exactness
of coinduction in the Lie algebra variable. -/
theorem coinduction_epi : I.coinduction.PreservesEpimorphisms := by
  let T := I.ambientPresentation
  obtain ⟨l,h₁,hl,_⟩ := SphericalMoments.exists_integral T.separates T.linearReductivity
  let J := I.ambientPair.tangentImagePair T.separates T.conjugate_inclusion
  exact RationalCoinduction.lieCoinduction_preservesEpimorphisms
    I.parabolic I.ambientPair I.parabolicPair T.preservesBracket
    I.parabolic_adjoint I.parabolic_inclusion T.adjoint_differential
    I.ambientPair.inclusion.range J
    (I.ambientPair.tangentImagePair_adjoint T.separates T.conjugate_inclusion)
    (I.ambientPair.tangentImagePair_inclusion T.separates T.conjugate_inclusion)
    I.ambientPair.inclusion.surjective_rangeRestrict T.separates (toConv l) hl h₁

end InductionStage

end ClassicalFPP
