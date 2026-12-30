import AlgebraicFPP.Symplectic.TwistedOccurrence
import ClassicalFPP.SectionFourInducingCoefficientComparison
import ClassicalFPP.SectionThreeRealization
import ClassicalFPP.SectionFourCharacterTwistTypes

noncomputable section
open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

private theorem normalizedInflation_of_iso (Q : C.BlockInductionCoordinates d B D)
    {Z Z' : Representations.{u} Q.leviPair} {W : Representations.{u} Q.parabolicPair}
    (E : Z ≅ Z') (hW : Q.IsNormalizedInflation Z' W) : Q.IsNormalizedInflation Z W := by
  obtain ⟨e, ha, hc⟩ := hW
  let f : Z.V ≃ₗ[ℂ] Z'.V := (Representations.forgetLinear.mapIso E).toLinearEquiv
  have hf : Z.Intertwines Z' f.toLinearMap := Representations.morphism_intertwines E.hom
  refine ⟨f.trans e, ?_, ?_⟩
  · intro X v
    change W.action X (e (f v)) = e (f (Z.action (Q.projection X) v +
      LinearMap.trace ℂ Q.radical (Q.radicalAction X) • v))
    have hZv := hf.1 (Q.projection X) v
    change f (Z.action (Q.projection X) v) = Z'.action (Q.projection X) (f v) at hZv
    rw [ha, ← hZv]
    simp only [map_add, map_smul]
  · change W.coact.comp (e.toLinearMap.comp f.toLinearMap) =
      (TensorProduct.map (e.toLinearMap.comp f.toLinearMap)
        ((LinearMap.mul ℂ B).flip Q.determinantCharacter)).comp Z.coact
    rw [← LinearMap.comp_assoc, hc, LinearMap.comp_assoc, hf.2,
      ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id]

private theorem normalizedInflation_same_iso (Q : C.BlockInductionCoordinates d B D)
    {Z : Representations.{u} Q.leviPair} {W W' : Representations.{u} Q.parabolicPair}
    (hW : Q.IsNormalizedInflation Z W) (hW' : Q.IsNormalizedInflation Z W') :
    Nonempty (W ≅ W') := by
  obtain ⟨e, he, ce⟩ := hW
  obtain ⟨e', he', ce'⟩ := hW'
  let E := e.symm.trans e'
  have hE (v : Z.V) : E (e v) = e' v := by simp [E]
  have hEL : E.toLinearMap.comp e.toLinearMap = e'.toLinearMap := LinearMap.ext hE
  refine ⟨Representations.isoOfLinearEquiv E ⟨?_, ?_⟩⟩
  · intro Y w
    obtain ⟨v, rfl⟩ := e.surjective w
    change E (W.action Y (e v)) = W'.action Y (E (e v))
    rw [he, hE, hE, he']
  · apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    have hc := LinearMap.congr_fun ce v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
    change W'.coact (E (e v)) = TensorProduct.map E.toLinearMap LinearMap.id (W.coact (e v))
    rw [hE, hc, TensorProduct.map_map, hEL, LinearMap.id_comp]
    exact LinearMap.congr_fun ce' v

/-- The actual normalized cohomological induction depends only on the
isomorphism class of its full inducing module. -/
theorem unitaryCohomologicalInduction_nonempty_iso
    (Q : C.BlockInductionCoordinates d B D) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    {Z Z' : Representations.{u} Q.leviPair} {Y Y' : Representations.{u} P}
    (E : Z ≅ Z') (hY : Q.IsCohomologicallyInduced Z Y)
    (hY' : Q.IsCohomologicallyInduced Z' Y') : Nonempty (Y ≅ Y') := by
  obtain ⟨W, M, hW, hM, hy⟩ := hY
  obtain ⟨W', M', hW', hM', hy'⟩ := hY'
  obtain ⟨H⟩ := normalizedInflation_same_iso Q hW (normalizedInflation_of_iso Q E hW')
  obtain ⟨K⟩ := Representations.IsCoinduced.nonempty_iso hM hM' H
  obtain ⟨e, he⟩ := Representations.equiv_of_isDerivedZuckerman_of_iso.{u, 0}
    hP Q.restriction.toCoalgHom.toLinearMap K hy hy'
  exact ⟨Representations.isoOfLinearEquiv e he⟩

/-- The independently specified complete translated induction is the
determinant twist of the original normalized induction. The proof uses
the established character tensor identity and independence of induction. -/
theorem unitaryTranslatedCohomologicalInduction_nonempty_iso
    (Q : C.BlockInductionCoordinates d B D) (hd : d.IsValid)
    (hD : AlgebraicPointsSeparate D) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter P) (n : ℕ)
    (htrace : ∀ x, χ.differential x = (n : ℂ) * (C.lie x).trace)
    (hpoint : ∀ k : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ,
      k (χ.value : ℂ ⊗[ℝ] A₀) = (C.compactCoordinateMatrix.map k).det ^ n)
    (Z Z' : Representations.{u} Q.leviPair) (Y Y' : Representations.{u} P)
    (hZ : Q.IsPrincipalSeries Z)
    (hZ' : (translateUnitaryInductionCoordinates Q (n : ℤ)).IsPrincipalSeries Z')
    (hY : Q.IsCohomologicallyInduced Z Y)
    (hY' : (translateUnitaryInductionCoordinates Q (n : ℤ)).IsCohomologicallyInduced Z' Y') :
    Nonempty (Y' ≅ pairCharacterTwist χ Y) := by
  obtain ⟨E⟩ := unitaryTranslatedPrincipalSeries_nonempty_iso Q hd hD χ n htrace hpoint Z Z' hZ hZ'
  exact unitaryCohomologicalInduction_nonempty_iso (translateUnitaryInductionCoordinates Q (n : ℤ))
    hP E hY'
      (unitaryCohomologicalInduction_characterTwist Q
        (unitaryInductionCharactersOfTrace Q χ n htrace) Z Y hY)

/-- A separate uniqueness hypothesis identifies the prescribed constituent
of the full translated induction. Theorem 2.3 does not supply this
hypothesis for an unreduced principal series. Lemma 4.2 instead uses
the character twist of the actual selected Levi representation. -/
theorem unitaryTranslatedConstituent_nonempty_iso
    (Q : C.BlockInductionCoordinates d B D) (hd : d.IsValid)
    (hD : AlgebraicPointsSeparate D) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter P) (n : ℕ)
    (htrace : ∀ x, χ.differential x = (n : ℂ) * (C.lie x).trace)
    (hpoint : ∀ k : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ,
      k (χ.value : ℂ ⊗[ℝ] A₀) = (C.compactCoordinateMatrix.map k).det ^ n)
    (Z Z' : Representations.{u} Q.leviPair) (Y Y' X X' : Representations.{u} P)
    (hZ : Q.IsPrincipalSeries Z)
    (hZ' : (translateUnitaryInductionCoordinates Q (n : ℤ)).IsPrincipalSeries Z')
    (hY : Q.IsCohomologicallyInduced Z Y)
    (hY' : (translateUnitaryInductionCoordinates Q (n : ℤ)).IsCohomologicallyInduced Z' Y')
    (τ : LeviCompactType (ℂ ⊗[ℝ] A₀))
    (hX : X.IsIrreducible) (hsub : Representations.IsSubquotient X Y)
    (hτ : τ.Occurs X.coaction)
    (hunique : ∀ T : Representations.{u} P, T.IsIrreducible →
      Representations.IsSubquotient T Y' →
      (characterTwistLeviType χ.value τ).Occurs T.coaction → Nonempty (X' ≅ T)) :
    Nonempty (X' ≅ pairCharacterTwist χ X) := by
  obtain ⟨E⟩ := unitaryTranslatedCohomologicalInduction_nonempty_iso Q hd hD hP
    χ n htrace hpoint Z Z' Y Y' hZ hZ' hY hY'
  obtain ⟨N, i, q, hi, hq⟩ := hsub
  let Nχ := pairCharacterTwist χ N
  let Xχ := pairCharacterTwist χ X
  let il : N.V →ₗ[ℂ] Y.V := Representations.linearMap i
  let ql : N.V →ₗ[ℂ] X.V := Representations.linearMap q
  let iχ : Nχ ⟶ pairCharacterTwist χ Y :=
    Representations.ofMap (X := Nχ) (Y := pairCharacterTwist χ Y) il
      ((pairCharacterTwist_intertwines_iff χ N Y il).mpr
        (Representations.morphism_intertwines i))
  let qχ : Nχ ⟶ Xχ :=
    Representations.ofMap (X := Nχ) (Y := Xχ) ql
      ((pairCharacterTwist_intertwines_iff χ N X ql).mpr
        (Representations.morphism_intertwines q))
  have hE : Function.Injective (Representations.linearMap E.inv) :=
    (Representations.forgetLinear.mapIso E.symm).toLinearEquiv.injective
  have hsubχ : Representations.IsSubquotient Xχ Y' :=
    ⟨Nχ, iχ ≫ E.inv, qχ, hE.comp hi, hq⟩
  have hτχ : (characterTwistLeviType χ.value τ).Occurs Xχ.coaction :=
    (pairTwistLeviType_occurs_iff χ τ X).mpr hτ
  exact hunique Xχ (pairCharacterTwist_irreducible χ X hX) hsubχ hτχ

end ClassicalFPP.SectionFour
