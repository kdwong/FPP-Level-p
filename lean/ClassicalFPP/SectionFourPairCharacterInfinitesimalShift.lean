import ClassicalFPP.DeterminantTwistInfinitesimalCharacter
import ClassicalFPP.SectionFourParabolicCharacterHighest

/-! The full actual Levi infinitesimal parameter under an arbitrary pair-character twist. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

universe a g v
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

/-- The full Cartan restriction of the actual pair-character differential. -/
def pairCharacterCartanShift (χ : PairCharacter Q.leviPair) : Module.Dual ℂ Q.C.h :=
  χ.differential.toLinearMap.comp (LieSubalgebra.inclusion Q.cartan_le_levi).toLinearMap

/-- A pair-character twist shifts the full normalized Levi parameter by
its actual differential on the original full Cartan. The assertion
retains the Harish--Chandra projection witness, including the center. -/
theorem pairCharacterTwist_hasLeviInfinitesimalCharacter
    (χ : PairCharacter Q.leviPair) (Z : Representations.{v} Q.leviPair)
    (lam : Module.Dual ℂ Q.C.h) (hZ : Q.HasLeviInfinitesimalCharacter Z lam) :
    Q.HasLeviInfinitesimalCharacter (pairCharacterTwist χ Z)
      (lam + pairCharacterCartanShift Q χ) := by
  obtain ⟨p, hp, hs⟩ := Q.exists_characterTwist_cartanCharacter Z lam hZ χ.differential 1
  refine ⟨p, hp, ?_⟩
  change HasInfinitesimalCharacter (characterTwistAt Z.V Z.action χ.differential 1)
    ((cartanEnvelopingEvaluation (lam + pairCharacterCartanShift Q χ + Q.rhoL)).comp p)
  change HasInfinitesimalCharacter (characterTwistAt Z.V Z.action χ.differential 1)
    ((cartanEnvelopingEvaluation
      (lam + (1 : ℂ) • (χ.differential.toLinearMap.comp
        (LieSubalgebra.inclusion Q.cartan_le_levi).toLinearMap) + Q.rhoL)).comp p) at hs
  simpa only [one_smul, pairCharacterCartanShift] using hs

end ClassicalFPP.SectionFour

namespace ClassicalFPP.SectionFour

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]

/-- The same full Cartan shift restricts to the already constructed
compact highest-weight shift, through the actual Cartan and tangent maps. -/
theorem pairCharacterCartanShift_compact (C : BottomLayerCartan D Q)
    (χ : PairCharacter Q.leviPair) :
    (pairCharacterCartanShift Q χ).comp C.includeCompact = parabolicCharacterWeight C χ := by
  ext T
  change χ.differential ((LieSubalgebra.inclusion Q.cartan_le_levi) (C.includeCompact T)) =
    χ.differential (Q.leviPair.inclusion (C.tangent T))
  have he : (LieSubalgebra.inclusion Q.cartan_le_levi) (C.includeCompact T) =
      Q.leviPair.inclusion (C.tangent T) :=
    Subtype.ext ((C.include_eq T).trans (C.tangent_eq T).symm)
  exact congrArg χ.differential he

end ClassicalFPP.SectionFour
