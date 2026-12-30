import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryNormalizedData

noncomputable section

open scoped TensorProduct
open Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open SectionFour RationalComodule

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]

variable {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L) (χ : PairCharacter N.parabolicData.parabolicPair)
  (Z : Representations.{0} L)

/-- Neither the half density nor an ordinary parameter trivial on the
inducing compact group contributes to the compact differential. -/
theorem inducing_compact_differential (hχ : (χ.value : B) = 1)
    (t : AlgebraicGroupLieAlgebra ℂ B) (v : Z.V) :
    (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action
      (N.parabolicData.parabolicPair.inclusion t) v = Z.action (L.inclusion t) v := by
  have ht : tangentFunctional B t 1 = 0 := by
    simpa using tangentFunctional_groupLike_pow χ.value t 0
  rw [pairCharacterTwist_action,χ.tangent,hχ,ht,zero_smul,add_zero]
  let W := (Representations.restrictLieFunctor N.parabolicData.projection
    N.parabolicData.projection_inclusion N.parabolicData.projection_adjoint).obj Z
  change (pairCharacterTwist N.halfDensity W).action
    (N.parabolicData.parabolicPair.inclusion t) v = _
  rw [pairCharacterTwist_action,N.halfDensity.tangent,N.compact_trivial,ht,zero_smul,add_zero]
  change Z.action ((N.parabolicData.projection.comp N.parabolicData.parabolicPair.inclusion) t) v = _
  rw [N.parabolicData.projection_inclusion]

end ClassicalFPP.OrdinaryInduction.NormalizedData
