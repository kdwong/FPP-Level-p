import ClassicalFPP.SectionFourCharacterTwistTypes
import SharedGK.CharacterTwists.Characters

/-! Compact multiplicities and isotypic subspaces of an algebraic pair after twisting. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace ClassicalFPP.SectionFour
universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]

theorem pairTwistLeviType_occurs_iff (χ : PairCharacter P) (τ : LeviCompactType B)
    (Z : Representations.{u} P) :
    (characterTwistLeviType χ.value τ).Occurs (pairCharacterTwist χ Z).coaction ↔
      τ.Occurs Z.coaction := by
  rw [pairCharacterTwist_coaction]
  exact characterTwistLeviType_occurs_iff χ.value τ Z.coaction

theorem pairTwistLeviType_isotypic (χ : PairCharacter P) (τ : LeviCompactType B)
    (Z : Representations.{u} P) :
    (characterTwistLeviType χ.value τ).isotypic (pairCharacterTwist χ Z).coaction =
      τ.isotypic Z.coaction := by
  rw [pairCharacterTwist_coaction]
  exact characterTwistLeviType_isotypic χ.value τ Z.coaction

end ClassicalFPP.SectionFour
