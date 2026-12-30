import AlgebraicFPP.SplitAffineAction
import AlgebraicFPP.RealSplitDifferential

/-! Ordinary induction on a line through an arbitrary split parameter. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

open Langlands.HarishChandra ClassicalFPP.ABPTV ClassicalFPP.RationalComodule
set_option maxRecDepth 5000
variable {A₀ B O T g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

variable (Z : Representations.{0} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)
  (K : CompactRealization A₀)

local notation "N" => J.data.outer
local notation "S" => J.data.outerSplit

include K in
/-- Varying the split parameter along a complex affine line gives an
affine infinitesimal action on the original compact module. -/
theorem ordinaryFrom_affine_motion (z : Module.Dual ℂ G.splitSpace) :
    (J.data.ordinaryFrom Z ν).HasAffineMotion (fun t ↦ J.data.ordinaryFrom Z (ν + t • z)) :=
  (N).split_affine_motion Z K (S) ν J.outerParabolic_sup_compact J.outer_tangent_intersection z

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
