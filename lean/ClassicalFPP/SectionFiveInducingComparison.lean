import ClassicalFPP.SectionFiveUnitaryCoefficients
import ClassicalFPP.SectionFourAmbientInductionCharacter

/-! Isomorphism of the full inducing representations in Lemma 5.1. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory ClassicalFPP.SectionFour ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℂ g]
  {r s : ℕ} {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P r s}
  {C : UnitaryMatrixCoordinates F} {B D : Type u}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

private theorem inducing_exponents_unique {d : UnitaryBlockDatum r s}
    (e : Fin (r + s) ≃ d.SplitSlot) {a b : Fin (r + s) → ℤ}
    (ha : HasUnitaryCompactExponents e a) (hb : HasUnitaryCompactExponents e b) : a = b := by
  funext i
  have h := ha i
  have h' := hb i
  dsimp only at h h'
  split_ifs at h h' <;> exact_mod_cast h.trans h'.symm

private theorem inducing_coefficients_iso {d : UnitaryBlockDatum r s}
    (Q : C.BlockInductionCoordinates d B D) (hD : AlgebraicPointsSeparate D)
    (W W' : Representations.{u} Q.borelPair) (hW : Q.HasInducingCharacter W)
    (hW' : Q.HasInducingCharacter W') : Nonempty (W ≅ W') := by
  letI : FiniteDimensional ℂ W.V := FiniteDimensional.of_finrank_pos (by rw [hW.1]; norm_num)
  letI : FiniteDimensional ℂ W'.V := FiniteDimensional.of_finrank_pos (by rw [hW'.1]; norm_num)
  let e := LinearEquiv.ofFinrankEq W.V W'.V (hW.1.trans hW'.1.symm)
  refine ⟨Representations.isoOfLinearEquiv e ⟨?_, ?_⟩⟩
  · intro X v
    rw [hW.2.1, hW'.2.1, map_smul]
    rfl
  · symm
    apply colinear_of_algebraicPoints hD
    intro k v
    obtain ⟨a, ha, hk⟩ := hW.2.2
    obtain ⟨b, hb, hk'⟩ := hW'.2.2
    have hab := inducing_exponents_unique Q.order ha hb
    rw [hab] at hk
    rw [hk, hk', map_smul]

/-- Full normalized inducing coefficients, not merely infinitesimal
characters, determine the determinant-twist comparison. -/
theorem quaternionic_unitary_inducing_equiv (N : ℕ) (d : UnitaryBlockDatum r s)
    (Q : C.BlockInductionCoordinates (quaternionicUnitaryLeviDatum N d) B D)
    (hd : (quaternionicUnitaryLeviDatum N d).IsValid) (hD : AlgebraicPointsSeparate D)
    (χ : PairCharacter P)
    (htrace : ∀ x, χ.differential x = ((N + 1 : ℕ) : ℂ) * (C.lie x).trace)
    (hpoint : ∀ f : (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ,
      f (χ.value : ℂ ⊗[ℝ] A₀) = (C.compactCoordinateMatrix.map f).det ^ (N + 1))
    (W W' : Representations.{u} Q.borelPair) (hW : Q.HasInducingCharacter W)
    (hW' : (translateUnitaryInductionCoordinates Q ((N + 1 : ℕ) : ℤ)).HasInducingCharacter W') :
    Nonempty (W' ≅ pairCharacterTwist
      (unitaryInductionCharactersOfTrace Q χ ((N + 1 : ℕ) : ℂ) htrace).borel W) :=
  inducing_coefficients_iso (translateUnitaryInductionCoordinates Q ((N + 1 : ℕ) : ℤ)) hD _ _ hW'
    (unitaryAmbientDeterminant_hasInducingCharacter Q hd χ (N + 1) htrace hpoint W hW)

end ClassicalFPP.SectionFive
