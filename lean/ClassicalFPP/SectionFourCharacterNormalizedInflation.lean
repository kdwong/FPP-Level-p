import ClassicalFPP.SectionFourCharacterDerivedInduction
import ClassicalFPP.SectionFourUnitaryInductionTranslation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct

namespace ClassicalFPP.SectionFour

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

/-- Character twisting commutes with the actual normalized inflation,
including the original determinant of the nilradical. The original
identification of the two inducing vector spaces is retained. -/
theorem unitaryNormalizedInflation_characterTwist
    (Q : C.BlockInductionCoordinates d B D)
    (χ : PairCharacter Q.leviPair) (ψ : PairCharacter Q.parabolicPair)
    (hvalue : (χ.value : B) = (ψ.value : B))
    (hdifferential : ∀ X : Q.parabolic, χ.differential (Q.projection X) = ψ.differential X)
    (Z : Representations.{u} Q.leviPair) (W : Representations.{u} Q.parabolicPair)
    (hW : Q.IsNormalizedInflation Z W) :
    Q.IsNormalizedInflation (pairCharacterTwist χ Z) (pairCharacterTwist ψ W) := by
  obtain ⟨e, ha, he⟩ := hW
  refine ⟨e, ?_, ?_⟩
  · intro X v
    change (pairCharacterTwist ψ W).action X (e v) =
      e ((pairCharacterTwist χ Z).action (Q.projection X) v +
        LinearMap.trace ℂ Q.radical (Q.radicalAction X) • v)
    rw [pairCharacterTwist_action, pairCharacterTwist_action, ha, hdifferential]
    simp only [map_add, map_smul]
    abel
  · let T := TensorProduct.map e.toLinearMap ((LinearMap.mul ℂ B).flip Q.determinantCharacter)
    have hn : (RationalComodule.shift W.V (ψ.value : B)).comp T =
        T.comp (RationalComodule.shift Z.V (χ.value : B)) := by
      apply TensorProduct.ext'
      intro v b
      change e v ⊗ₜ[ℂ] ((b * Q.determinantCharacter) * (ψ.value : B)) =
        e v ⊗ₜ[ℂ] ((b * (χ.value : B)) * Q.determinantCharacter)
      rw [← hvalue]
      congr 1
      ring
    rw [pairCharacterTwist_coact, pairCharacterTwist_coact]
    change (RationalComodule.shift W.V (ψ.value : B)).comp (W.coact.comp e.toLinearMap) =
      T.comp ((RationalComodule.shift Z.V (χ.value : B)).comp Z.coact)
    rw [he, ← LinearMap.comp_assoc, hn, LinearMap.comp_assoc]

end ClassicalFPP.SectionFour
