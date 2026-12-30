import AlgebraicFPP.OrdinaryCompactIdentification
import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryCompactEquivalences
import ClassicalFPP.OrdinaryOuterCompactTangent

/-! The parameter-independent compact representation in ordinary induction. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 225000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "N" => J.data.outer
local notation "p" => J.data.outer.parabolicData.parabolic
local notation "νSpace" => Module.Dual ℂ G.splitSpace

/-- Every member of the ordinary family has the same compact representation.
The identification is characterized by preserving evaluation at the identity. -/
theorem outer_exists_compactRealization
    (hA : ClassicalFPP.RationalComodule.AlgebraicPointsSeparate A)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (Z : Representations.{u} J.leviPair) (ν₀ : νSpace) :
    P.CompactIdentification J.leviPair J.data.outer Z J.data.outerSplit.character ν₀ :=
  P.compact_equivalences J.leviPair J.data.outer hA hspan J.outer_tangent_intersection Z
    J.data.outerSplit.character J.data.outerSplit.compact_trivial ν₀

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
