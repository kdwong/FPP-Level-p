import ClassicalFPP.SectionFourCharacterNormalizedInflation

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

/-- Compatible characters on the actual pairs occurring in the two
successive inductions. The last identity says that the parabolic character
is inflated from the Levi along the original projection. -/
structure UnitaryInductionCharacters (Q : C.BlockInductionCoordinates d B D) where
  ambient : PairCharacter P
  restrictedAmbient : PairCharacter Q.ambientPair
  parabolic : PairCharacter Q.parabolicPair
  levi : PairCharacter Q.leviPair
  splitLevi : PairCharacter Q.splitLeviPair
  borel : PairCharacter Q.borelPair
  ambient_compatible : PairCharactersCompatible ambient restrictedAmbient LieHom.id Q.restriction.toAlgHom
  parabolic_compatible : PairCharactersCompatible restrictedAmbient parabolic Q.parabolic.incl (AlgHom.id ℂ B)
  levi_compatible : PairCharactersCompatible restrictedAmbient levi Q.levi.incl (AlgHom.id ℂ B)
  split_compatible : PairCharactersCompatible levi splitLevi LieHom.id Q.cartanRestriction.toAlgHom
  borel_compatible : PairCharactersCompatible splitLevi borel
    (LieSubalgebra.inclusion Q.borel_le) (AlgHom.id ℂ D)
  inflation_value : (levi.value : B) = (parabolic.value : B)
  inflation_differential : ∀ X : Q.parabolic,
    levi.differential (Q.projection X) = parabolic.differential X

/-- The actual principal series acquires exactly the translated Borel
coefficient under compatible twists. Its coinduction and compact evaluation
maps are retained. -/
theorem unitaryPrincipalSeries_characterTwist (Q : C.BlockInductionCoordinates d B D)
    (χ : UnitaryInductionCharacters Q) (a : ℤ)
    (hBorel : ∀ W : Representations.{u} Q.borelPair, Q.HasInducingCharacter W →
      (translateUnitaryInductionCoordinates Q a).HasInducingCharacter (pairCharacterTwist χ.borel W))
    (Z : Representations.{u} Q.leviPair) (hZ : Q.IsPrincipalSeries Z) :
    (translateUnitaryInductionCoordinates Q a).IsPrincipalSeries (pairCharacterTwist χ.levi Z) := by
  obtain ⟨W, M, e, hW, hM, he⟩ := hZ
  refine ⟨pairCharacterTwist χ.borel W, pairCharacterTwist χ.splitLevi M, e,
    hBorel W hW, ?_, ?_⟩
  · exact pairCharacterTwist_coinduced χ.splitLevi χ.borel (LieSubalgebra.inclusion Q.borel_le)
      χ.borel_compatible W M hM
  · exact pairCharacterTwist_zuckerman χ.levi χ.splitLevi Q.cartanRestriction.toAlgHom
      χ.split_compatible M Z e he

/-- Compatible characters commute with the complete actual normalized
cohomological induction, including its nilradical determinant and derived degree. -/
theorem unitaryCohomologicalInduction_characterTwist (Q : C.BlockInductionCoordinates d B D)
    (χ : UnitaryInductionCharacters Q) (Z : Representations.{u} Q.leviPair)
    (Y : Representations.{u} P) (hY : Q.IsCohomologicallyInduced Z Y) :
    Q.IsCohomologicallyInduced (pairCharacterTwist χ.levi Z) (pairCharacterTwist χ.ambient Y) := by
  obtain ⟨W, M, hW, hM, hY⟩ := hY
  refine ⟨pairCharacterTwist χ.parabolic W, pairCharacterTwist χ.restrictedAmbient M,
    unitaryNormalizedInflation_characterTwist Q χ.levi χ.parabolic χ.inflation_value
      χ.inflation_differential Z W hW,
    pairCharacterTwist_coinduced χ.restrictedAmbient χ.parabolic Q.parabolic.incl
      χ.parabolic_compatible W M hM, ?_⟩
  exact pairCharacterTwist_derivedZuckerman χ.ambient χ.restrictedAmbient Q.restriction.toAlgHom
    χ.ambient_compatible d.inductionDegree M Y hY

/-- The same injection and quotient map retain the original designated
constituent through both actual inductions after a character translation.
No regularity or nonzero split-exponent hypothesis is imposed. -/
theorem unitarySelectedConstituent_characterTwist (Q : C.BlockInductionCoordinates d B D)
    (χ : UnitaryInductionCharacters Q) (a : ℤ)
    (hBorel : ∀ W : Representations.{u} Q.borelPair, Q.HasInducingCharacter W →
      (translateUnitaryInductionCoordinates Q a).HasInducingCharacter (pairCharacterTwist χ.borel W))
    (X : Representations.{u} P) (hX : Q.Selects X) :
    (translateUnitaryInductionCoordinates Q a).Selects (pairCharacterTwist χ.ambient X) := by
  obtain ⟨Z, Y, N, i, q, hZ, hY, hi, hq, hii, hqs⟩ := hX
  refine ⟨pairCharacterTwist χ.levi Z, pairCharacterTwist χ.ambient Y,
    pairCharacterTwist χ.ambient N, i, q,
    unitaryPrincipalSeries_characterTwist Q χ a hBorel Z hZ, ?_,
    (pairCharacterTwist_intertwines_iff χ.ambient N Y i).mpr hi,
    (pairCharacterTwist_intertwines_iff χ.ambient N X q).mpr hq, hii, hqs⟩
  change Q.IsCohomologicallyInduced (pairCharacterTwist χ.levi Z) (pairCharacterTwist χ.ambient Y)
  exact unitaryCohomologicalInduction_characterTwist Q χ Z Y hY

end ClassicalFPP.SectionFour
