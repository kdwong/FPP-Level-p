import ClassicalFPP.ZuckermanProductUniversal

noncomputable section

open CategoryTheory LieAlgebra WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct RingTheory.LinearMap

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 265000

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local implicit_reducible] inflate restrictCompact restrictLieFunctor
attribute [local implicit_reducible] zuckermanFunctor productPairTensorRight

universe u

variable {A B C g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing C] [HopfAlgebra ℝ C] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {Q : GKCoordinates (ℂ ⊗[ℝ] B) g} [Q.Presentation]
  (T : GKCoordinates (ℂ ⊗[ℝ] C) h) [T.Presentation] (r : GKCoordinates.CompactRestriction P Q)

local notation "PP" => productPairCoordinates P T
local notation "QQ" => productPairCoordinates Q T
local notation "rr" => productPairCoordinates_restrictFirst P T r

open ProductZuckerman
attribute [local instance] ProductZuckerman.productCoordinatePointGroup


/-- Naturality of the counits survives exterior tensor product. -/
theorem productPairMapRight_naturality
    (hAc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] C)))
    (hBc : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (B ⊗[ℝ] C)))
    {G G' : Representations.{u} P} {Y Y' : Representations.{u} Q}
    (N : Representations.{u} T) (e : G.V →ₗ[ℂ] Y.V) (e' : G'.V →ₗ[ℂ] Y'.V)
    (a : G ⟶ G') (b : Y ⟶ Y')
    (he : e'.comp (linearMap a) = (linearMap b).comp e) :
    (productPairMapRight T P Q hAc hBc G' Y' N e').comp
        (linearMap ((productPairTensorRight P T hAc N).map a)) =
      (linearMap ((productPairTensorRight Q T hBc N).map b)).comp
        (productPairMapRight T P Q hAc hBc G Y N e) := by
  change (e'.rTensor N.V).comp ((linearMap a).rTensor N.V) =
    ((linearMap b).rTensor N.V).comp (e.rTensor N.V)
  simpa only [LinearMap.rTensor_comp] using congrArg (fun u ↦ u.rTensor N.V) he

end ClassicalFPP.Representations
