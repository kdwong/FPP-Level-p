import AlgebraicFPP.NestedCharacter

/-! The character of relative normalized coinduction on a fixed Cartan. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

universe u

variable {A₀ B₁ B₂ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {Q₁ : ProperThetaStableParabolic P B₁} [Q₁.ambientPair.Presentation]
  {Q₂ : ProperThetaStableParabolic P B₂} [Q₂.ambientPair.Presentation] (N : NestedNormalizedParabolicData Q₁ Q₂)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "R" => N.relative

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "E" => nestedRelativeCartanEquiv N

/-- Composition with the central projection takes the character
of the determinant twist to that of normalized coinduction. -/
theorem normalized_cartan_character
    (Z : Representations.{u} Q₁.leviPair)
    (lam : Module.Dual ℂ Q₁.C.h)
    (p : Subalgebra.center ℂ (U Q₁.l) →ₐ[ℂ] U Q₁.C.h)
    (hχ : HasInfinitesimalCharacter (characterTwistAt Z.V Z.action
      ((R).determinant.differential.comp N.relativeLeviInParabolic) 1)
      ((cartanEnvelopingEvaluation lam).comp p)) :
    HasInfinitesimalCharacter (((R).normalizedCoinductionFunctor).obj Z).action
      ((cartanEnvelopingEvaluation lam).comp (p.comp (nestedRelativeCentralProjection N))) := by
  rw [← AlgHom.comp_assoc]
  exact N.normalizedCoinduction_of_twist Z _ hχ

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
