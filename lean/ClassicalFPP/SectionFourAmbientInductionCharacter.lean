import ClassicalFPP.SectionFourRestrictedPairCharacter
import ClassicalFPP.SectionFourCharacterSuccessiveInduction
import ClassicalFPP.SectionFourUnitaryCartanDeterminant

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

/-- Every character on the original ambient pair with scalar trace differential
constructs all the compatible characters on the actual induction pairs.
The projection identity is proved from its original diagonal matrix entries. -/
def unitaryInductionCharactersOfTrace (Q : C.BlockInductionCoordinates d B D)
    (χ : PairCharacter P) (s : ℂ)
    (htrace : ∀ x, χ.differential x = s * (C.lie x).trace) : UnitaryInductionCharacters Q := by
  let χr := restrictPairCharacterCompact χ Q.restriction Q.ambient_restriction
  let χp := restrictPairCharacterLie χr Q.parabolic.incl Q.parabolic_inclusion
  let χl := restrictPairCharacterLie χr Q.levi.incl Q.levi_inclusion
  let χs := restrictPairCharacterCompact χl Q.cartanRestriction Q.split_restriction
  let χb := restrictPairCharacterLie χs (LieSubalgebra.inclusion Q.borel_le) Q.borel_inclusion
  refine
    { ambient := χ
      restrictedAmbient := χr
      parabolic := χp
      levi := χl
      splitLevi := χs
      borel := χb
      ambient_compatible := restrictPairCharacterCompact_compatible χ Q.restriction Q.ambient_restriction
      parabolic_compatible := restrictPairCharacterLie_compatible χr Q.parabolic.incl Q.parabolic_inclusion
      levi_compatible := restrictPairCharacterLie_compatible χr Q.levi.incl Q.levi_inclusion
      split_compatible := restrictPairCharacterCompact_compatible χl Q.cartanRestriction Q.split_restriction
      borel_compatible := restrictPairCharacterLie_compatible χs
        (LieSubalgebra.inclusion Q.borel_le) Q.borel_inclusion
      inflation_value := rfl
      inflation_differential := ?_ }
  intro X
  change χ.differential (Q.projection X : g) = χ.differential (X : g)
  rw [htrace, htrace]
  congr 1
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  change C.lie (Q.projection X : g) i i = C.lie (X : g) i i
  rw [Q.projection_entries, if_pos rfl]

theorem unitaryInductionCharactersOfTrace_borel_value (Q : C.BlockInductionCoordinates d B D)
    (χ : PairCharacter P) (s : ℂ) (htrace : ∀ x, χ.differential x = s * (C.lie x).trace) :
    ((unitaryInductionCharactersOfTrace Q χ s htrace).borel.value : D) =
      (Q.cartanRestriction.comp Q.restriction) (χ.value : ℂ ⊗[ℝ] A₀) := rfl

/-- The original determinant is unchanged by passage to the split basis. -/
theorem unitarySplitCompactMatrix_det (s : Matrix.GeneralLinearGroup (Fin (p + q)) ℂ)
    (f : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ) :
    ((C.splitCompactMatrix s).map f).det = (C.compactCoordinateMatrix.map f).det := by
  rw [unitarySplitCompactMatrix_eval, Matrix.det_mul, Matrix.det_mul]
  have hs : ((s : UnitaryMatrixLie p q)⁻¹).det * (s : UnitaryMatrixLie p q).det = 1 := by
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp s.isUnit),
      Matrix.det_one]
  calc
    _ = (((s : UnitaryMatrixLie p q)⁻¹).det * (s : UnitaryMatrixLie p q).det) *
      (C.compactCoordinateMatrix.map f).det := by ring
    _ = _ := by rw [hs, one_mul]

/-- The original ambient determinant character constructs the complete
translated Borel coefficient, with every restriction character constructed. -/
theorem unitaryAmbientDeterminant_hasInducingCharacter
    (Q : C.BlockInductionCoordinates d B D) (hd : d.IsValid)
    (χ : PairCharacter P) (n : ℕ)
    (htrace : ∀ x, χ.differential x = (n : ℂ) * (C.lie x).trace)
    (hpoint : ∀ f : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ,
      f (χ.value : ℂ ⊗[ℝ] A₀) = (C.compactCoordinateMatrix.map f).det ^ n)
    (W : Representations.{u} Q.borelPair) (hW : Q.HasInducingCharacter W) :
    (translateUnitaryInductionCoordinates Q (n : ℤ)).HasInducingCharacter
      (pairCharacterTwist (unitaryInductionCharactersOfTrace Q χ n htrace).borel W) := by
  apply translateUnitaryInduction_hasInducingCharacter Q (n : ℤ) W hW
    (unitaryInductionCharactersOfTrace Q χ n htrace).borel
  · intro X
    change χ.differential (X : g) = ((n : ℤ) : ℂ) * (C.lie (X : g)).trace
    simpa only [Int.cast_natCast] using htrace (X : g)
  · intro k
    rw [unitaryInductionCharactersOfTrace_borel_value]
    let f := k.comp (Q.cartanRestriction.comp Q.restriction).toAlgHom
    change f (χ.value : ℂ ⊗[ℝ] A₀) = unitaryCompactTranslationCharacter Q (n : ℤ) k
    rw [hpoint, unitaryCompactTranslationCharacter_eq_det Q hd, unitarySplitCompactMatrix_det,
      zpow_natCast]
  · exact fun k i ↦ unitaryInducingCartanCoordinate_ne_zero C Q k i

/-- A determinant character on the original ambient pair transports the
actual designated constituent through both inductions with its full datum. -/
theorem unitaryAmbientDeterminant_selectedConstituent
    (Q : C.BlockInductionCoordinates d B D) (hd : d.IsValid)
    (χ : PairCharacter P) (n : ℕ)
    (htrace : ∀ x, χ.differential x = (n : ℂ) * (C.lie x).trace)
    (hpoint : ∀ f : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ,
      f (χ.value : ℂ ⊗[ℝ] A₀) = (C.compactCoordinateMatrix.map f).det ^ n)
    (X : Representations.{u} P) (hX : Q.Selects X) :
    (translateUnitaryInductionCoordinates Q (n : ℤ)).Selects (pairCharacterTwist χ X) :=
  unitarySelectedConstituent_characterTwist Q (unitaryInductionCharactersOfTrace Q χ n htrace) n
    (fun W hW ↦ unitaryAmbientDeterminant_hasInducingCharacter Q hd χ n htrace hpoint W hW) X hX

end ClassicalFPP.SectionFour
