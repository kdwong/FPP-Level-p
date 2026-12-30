import ClassicalFPP.NestedRelativeGrading
import ClassicalFPP.InvariantEnvelopingProjection
import ClassicalFPP.RightCohomologicalSubquotientCharacter
import ClassicalFPP.SectionFourZuckermanCentralAction

/-! Infinitesimal characters for any nested pair of normalized parabolics. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 275000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour.NestedNormalizedParabolicData

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

open private outerEnvelopingCenter_fixed
  from ClassicalFPP.NestedRelativeGrading

include C in
theorem _root_.ClassicalFPP.BottomLayerCartan.relative_zuckerman {B₁ : Type u} [CommRing B₁] [HopfAlgebra ℂ B₁]
    {Q₁' : ProperThetaStableParabolic P B₁} [Q₁'.ambientPair.Presentation]
    (L : NestedNormalizedParabolicData Q₁' Q)
    (Y : Representations.{u} Q₁'.leviPair) (k : ℕ)
    (χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Q.l) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter
      ((L.relative.normalizedCoinductionFunctor).obj Y).action χ) :
    HasInfinitesimalCharacter ((L.relative.rightInductionFunctor Q.levi_preservesBracket k).obj Y).action χ := by
  let : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B) := Q.compactLeviTangent_finiteDimensional
  exact Representations.zuckermanDerived_hasInfinitesimalCharacter
    L.relative.compact Q.levi_preservesBracket L.relative.ambient_bracket
    (outerEnvelopingCenter_fixed C)
    ((L.relative.normalizedCoinductionFunctor).obj Y) χ hχ k

end ClassicalFPP.SectionFour.NestedNormalizedParabolicData
