import ClassicalFPP.SectionFiveQuaternionicSiegelPair
import ClassicalFPP.SectionFiveInducingComparison
import ClassicalFPP.SectionSixCanonicalInducingCoefficient
import ClassicalFPP.SectionSixUnitaryDefiningPair
import ClassicalFPP.SectionFourUnitaryAmbientUnitarity

/-! Full inducing coefficients on the original Siegel pair and determinant transport.
The translated datum is the folded datum by `quaternionic_unitary_datum_translation`. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open CategoryTheory ClassicalFPP.SectionFour ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "N" => p + q
local notation "n" => p + q + 1

variable {F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q}
  (C : UnitaryMatrixCoordinates F)
  {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

/-- Both complete normalized coefficients are constructed independently;
their isomorphism and selected-constituent transport use the established
determinant theorem, retaining every assigned split parameter. -/
theorem exists_quaternionicSiegel_full_coefficients (d : UnitaryBlockDatum p q)
    (Q : C.BlockInductionCoordinates (quaternionicUnitaryLeviDatum N d) B D)
    (hd : (quaternionicUnitaryLeviDatum N d).IsValid) (hD : AlgebraicPointsSeparate D) :
    let χ := unitaryCoordinateDeterminantCharacter C n
    let ψ := unitaryInductionCharactersOfTrace Q χ n
      (by
        intro x
        simpa only [χ, Nat.cast_add, Nat.cast_one] using
          unitaryCoordinateDeterminantCharacter_differential C n x)
    ∃ W What : Representations.{0} Q.borelPair,
      Q.HasInducingCharacter W ∧
      (translateUnitaryInductionCoordinates Q (n : ℤ)).HasInducingCharacter What ∧
      Nonempty (What ≅ pairCharacterTwist ψ.borel W) ∧
      χ.IsUnitary F.conjugation ∧
      ∀ X : Representations.{0} (originalQuaternionicSiegelPair p q), Q.Selects X →
        (translateUnitaryInductionCoordinates Q (n : ℤ)).Selects (pairCharacterTwist χ X) := by
  intro χ ψ
  have hWexists : ∃ W : Representations.{0} Q.borelPair, Q.HasInducingCharacter W :=
    exists_unitary_full_inducing_coefficient (C := C) Q hD hd
  obtain ⟨W, hW⟩ := hWexists
  have hdhat := (translateUnitaryDatum_valid_iff (quaternionicUnitaryLeviDatum N d) (n : ℤ)).mpr hd
  have hWhatexists : ∃ What : Representations.{0} Q.borelPair,
      (translateUnitaryInductionCoordinates Q (n : ℤ)).HasInducingCharacter What :=
    exists_unitary_full_inducing_coefficient (C := C)
      (translateUnitaryInductionCoordinates Q (n : ℤ)) hD hdhat
  obtain ⟨What, hWhat⟩ := hWhatexists
  refine ⟨W, What, hW, hWhat, ?_, ?_, ?_⟩
  · exact quaternionic_unitary_inducing_equiv (C := C) N d Q hd hD χ
      (unitaryCoordinateDeterminantCharacter_differential C n)
      (unitaryCoordinateDeterminantCharacter_point C n) W What hW hWhat
  · exact unitaryAmbientDeterminantCharacter_unitary C χ n
      (unitaryCoordinateDeterminantCharacter_differential C n)
      (unitaryCoordinateDeterminantCharacter_point C n)
  · intro X hX
    exact unitaryAmbientDeterminant_selectedConstituent (C := C) Q hd χ n
      (unitaryCoordinateDeterminantCharacter_differential C n)
      (unitaryCoordinateDeterminantCharacter_point C n) X hX

end ClassicalFPP.SectionFive
