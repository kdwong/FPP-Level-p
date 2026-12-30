import AlgebraicFPP.Symplectic.ComparisonCompactLift
import ClassicalFPP.OrdinaryOuterCompactTangent
import ClassicalFPP.OrdinaryInductionEvaluation

/-! Evaluated actions at matched outer ordinary parameters. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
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
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "N" => J.data.outer
local notation "p" => J.data.outer.parabolicData.parabolic
local notation "νSpace" => Module.Dual ℂ G.splitSpace

/-- An inducing map lifts to the same compact evaluation at every
parameter. Along a split direction annihilating the compact Lie algebra,
the difference of the two evaluated actions is the split differential
times this common evaluation. -/
theorem outer_exists_matched_compactAction
    (hA : AlgebraicPointsSeparate A) (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (Z : Representations.{u} J.leviPair) {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ A U) (F : U →ₗ[ℂ] Z.V)
    (hF : F.rTensor O ∘ₗ (corestrictRationalComodule (N).parabolicData.compact.coordinate.toCoalgHom c).coact =
      Z.coact ∘ₗ F)
    (z : νSpace) (hz : ∀ Y : P.k, z (J.splitProjection Y.val) = 0) :
    J.data.MatchedCompact Z c F J.splitProjection z :=
  J.data.matched_compact J.splitProjection J.outer_split hspan Z c F
    (fun ν ↦ J.outer_exists_compactLift hA hspan Z ν c F hF) z hz

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
