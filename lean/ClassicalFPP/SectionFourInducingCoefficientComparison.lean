import ClassicalFPP.SectionFourAmbientInductionCharacter
import ClassicalFPP.NormalizedInductionUnique
import ClassicalFPP.RationalPointSeparation

noncomputable section
open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private def zuckermanIso {A B g : Type*} [CommRing A] [Bialgebra ℂ A]
    [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    {P : AlgebraicPair A g} {Q : AlgebraicPair B g} {r : A →ₗ[ℂ] B}
    {M M' : PairModule Q} {N N' : PairModule P}
    {e : N.V →ₗ[ℂ] M.V} {e' : N'.V →ₗ[ℂ] M'.V}
    (h : PairModule.IsZuckerman r M N e) (h' : PairModule.IsZuckerman r M' N' e')
    (E : M ≅ M') : N ≅ N' where
  hom := h.map h' E.hom
  inv := h'.map h E.inv
  hom_inv_id := by
    rw [← PairModule.IsZuckerman.map_comp h h' h, E.hom_inv_id]
    apply h.hom_ext
    simp
  inv_hom_id := by
    rw [← PairModule.IsZuckerman.map_comp h' h h', E.inv_hom_id]
    apply h'.hom_ext
    simp

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : AlgebraicPair (ℂ ⊗[ℝ] A₀) g} {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

theorem unitaryCompactExponents_unique (e : Fin (p + q) ≃ d.SplitSlot)
    {w w' : Fin (p + q) → ℤ}
    (hw : HasUnitaryCompactExponents e w) (hw' : HasUnitaryCompactExponents e w') : w = w' := by
  funext i
  have h := hw i
  have h' := hw' i
  dsimp only [HasUnitaryCompactExponents] at h h'
  split_ifs at h h' with hp hu
  · exact_mod_cast h.trans h'.symm
  · exact_mod_cast h.trans h'.symm
  · exact h.trans h'.symm

/-- The full compact character and Lie differential identify the actual
one-dimensional inducing module, independently of its carrier. -/
theorem unitaryInducingCharacter_nonempty_iso (Q : C.BlockInductionCoordinates d B D)
    (hD : AlgebraicPointsSeparate D) {W W' : PairModule.{u} Q.borelPair}
    (hW : Q.HasInducingCharacter W) (hW' : Q.HasInducingCharacter W') : Nonempty (W ≅ W') := by
  letI : FiniteDimensional ℂ W.V := Module.finite_of_finrank_pos (by rw [hW.1]; norm_num)
  letI : FiniteDimensional ℂ W'.V := Module.finite_of_finrank_pos (by rw [hW'.1]; norm_num)
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (hW.1.trans hW'.1.symm)
  refine ⟨PairModule.isoOfLinearEquiv e ⟨?_, ?_⟩⟩
  · intro X v
    rw [hW.2.1, hW'.2.1]
    exact e.map_smul _ _
  · obtain ⟨w, hw, hk⟩ := hW.2.2
    obtain ⟨w', hw', hk'⟩ := hW'.2.2
    have he : w = w' := unitaryCompactExponents_unique Q.order hw hw'
    subst w'
    exact (colinear_of_algebraicPoints hD e.toLinearMap (fun k v ↦ by
      rw [hk, hk']
      exact e.map_smul _ _)).symm

/-- An independently specified translated Borel coefficient is the
determinant twist of the original coefficient as an actual pair module. -/
theorem unitaryTranslatedInducingCoefficient_nonempty_iso
    (Q : C.BlockInductionCoordinates d B D) (hd : d.IsValid)
    (hD : AlgebraicPointsSeparate D) (χ : PairCharacter P) (n : ℕ)
    (htrace : ∀ x, χ.differential x = (n : ℂ) * (C.lie x).trace)
    (hpoint : ∀ k : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ,
      k (χ.value : ℂ ⊗[ℝ] A₀) = (C.compactCoordinateMatrix.map k).det ^ n)
    (W W' : PairModule.{u} Q.borelPair) (hW : Q.HasInducingCharacter W)
    (hW' : (translateUnitaryInductionCoordinates Q (n : ℤ)).HasInducingCharacter W') :
    Nonempty (W' ≅ pairCharacterTwist (unitaryInductionCharactersOfTrace Q χ n htrace).borel W) :=
  unitaryInducingCharacter_nonempty_iso (translateUnitaryInductionCoordinates Q (n : ℤ)) hD hW'
    (unitaryAmbientDeterminant_hasInducingCharacter Q hd χ n htrace hpoint W hW)

/-- Equality of full inducing coefficients gives the same actual
principal series by the existing coinduction and compact adjunctions. -/
theorem unitaryPrincipalSeries_nonempty_iso (Q : C.BlockInductionCoordinates d B D)
    (hD : AlgebraicPointsSeparate D) {Z Z' : PairModule.{u} Q.leviPair}
    (hZ : Q.IsPrincipalSeries Z) (hZ' : Q.IsPrincipalSeries Z') : Nonempty (Z ≅ Z') := by
  obtain ⟨W, M, e, hW, hM, he⟩ := hZ
  obtain ⟨W', M', e', hW', hM', he'⟩ := hZ'
  obtain ⟨E⟩ := unitaryInducingCharacter_nonempty_iso Q hD hW hW'
  obtain ⟨H⟩ := PairModule.IsCoinduced.nonempty_iso hM hM' E
  exact ⟨zuckermanIso he he' H⟩

/-- The independent principal series with the full translated datum is
the twist of the original principal series, including zero exponents. -/
theorem unitaryTranslatedPrincipalSeries_nonempty_iso
    (Q : C.BlockInductionCoordinates d B D) (hd : d.IsValid)
    (hD : AlgebraicPointsSeparate D) (χ : PairCharacter P) (n : ℕ)
    (htrace : ∀ x, χ.differential x = (n : ℂ) * (C.lie x).trace)
    (hpoint : ∀ k : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ,
      k (χ.value : ℂ ⊗[ℝ] A₀) = (C.compactCoordinateMatrix.map k).det ^ n)
    (Z Z' : PairModule.{u} Q.leviPair) (hZ : Q.IsPrincipalSeries Z)
    (hZ' : (translateUnitaryInductionCoordinates Q (n : ℤ)).IsPrincipalSeries Z') :
    Nonempty (Z' ≅ pairCharacterTwist (unitaryInductionCharactersOfTrace Q χ n htrace).levi Z) :=
  unitaryPrincipalSeries_nonempty_iso (translateUnitaryInductionCoordinates Q (n : ℤ)) hD hZ'
    (unitaryPrincipalSeries_characterTwist Q (unitaryInductionCharactersOfTrace Q χ n htrace) n
      (fun W hW ↦ unitaryAmbientDeterminant_hasInducingCharacter Q hd χ n htrace hpoint W hW) Z hZ)

end ClassicalFPP.SectionFour
