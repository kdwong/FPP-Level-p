import SharedGK.Modules.Basic
import AlgebraicFPP.OrdinaryAffineCompactFamily
import ClassicalFPP.OrdinaryOuterCompactRealization
import ClassicalFPP.OrdinaryInductionAffineAction

/-! The affine infinitesimal action on a prescribed ordinary family. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

universe u

variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {α : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C α} (J : InductionGeometry G O T)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "N" => J.data.outer
local notation "p" => J.data.outer.parabolicData.parabolic
local notation "S" => J.data.outerSplit

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual ordinary modules along any affine ray have a common
compact realization and an affine Lie action there. On the inducing fibre,
its linear term is the split differential extended by zero on the compact
Lie algebra. -/
theorem outer_exists_affineAction
    (hA : AlgebraicPointsSeparate A) (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    {K : Type*} [Group K] (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (Z : Representations.{u} J.leviPair) (ν z : Module.Dual ℂ G.splitSpace) :
    P.HasAffineCompactFamily J.leviPair J.data.outer J.data.outerSplit Z ν z :=
  P.affine_compact_family J.leviPair J.data.outer J.data.outerSplit hspan
    J.outer_tangent_intersection κ hκ Z ν z
    (P.compact_equivalences J.leviPair J.data.outer hA hspan J.outer_tangent_intersection
      Z (fun t : ℂ ↦ J.data.outerSplit.character (ν + t • z))
      (fun t ↦ J.data.outerSplit.compact_trivial _) 0)

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
