import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionSixOriginalCoefficientCharacters
import ClassicalFPP.SectionSixCanonicalInducingCoefficient
import ClassicalFPP.SectionSixUnitaryDefiningPair

/-! Substitution of the original prescribed Levi coordinates into the full
coefficient comparison. The angular exponents include both paired and
unmatched coordinates, and the original assigned split parameters are retained. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory Matrix Module LieAlgebra ClassicalFPP.SectionFour ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option maxRecDepth 2048
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix

universe u

def unitaryBlockLowestCoordinate {p q : ℕ} (d : UnitaryBlockDatum p q)
    (i : Fin (p + q)) : ℝ :=
  Sum.elim d.lowestWeight.top d.lowestWeight.bottom (finSumFinEquiv.symm i)

section OriginalCoefficients
open Langlands.RealCoveringGroups
attribute [local instance 100] LieRing.ofAssociativeRing

variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A₀ B₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B₀] [HopfAlgebra ℂ B₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  (P₀ : CartanPair A₀ (SignatureRealLieAlgebra E I F K)) [ρP₀ : P₀.pairCoordinates.Presentation]
  (hθ : P₀.theta = signatureRealCartan E I F K) (D₀ : CompactWeightData P₀)
  (hD₀ : D₀.h = signatureStandardCompactCartan E I F K P₀)
  (Q₀ : ProperThetaStableParabolic P₀ B₀) [Q₀.ambientPair.Presentation] (C₀ : BottomLayerCartan D₀ Q₀)
  {X₀ : HC.{u} ρP₀.pair} {μ lambdaA : C₀.Weight}
  (Z₀ : ABPTV.CorrespondingLeviDatum C₀ X₀ μ lambdaA)
  (a : I → ℝ) (b : K → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
  (hgrading : (Q₀.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
    Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
  (v : RotationPositiveLevel (Sum.elim a b))
  {A g : Type u} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {p q : ℕ} {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {U : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates U} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)
  (e : Fin (p + q) ≃ RotationLevelIndex (Sum.elim a b) v)

local notation "plane" => signatureChosenCompactPlane E I F K P₀ hθ D₀ hD₀
local notation "N" => orthogonalUnitaryTranslation (Fintype.card I) (Fintype.card K) (Fintype.card E) (Fintype.card F)
local notation "α" => fun i : Fin (p + q) ↦ signatureUnitaryInducingCoordinate E I F K P₀ hθ D₀ hD₀ μ a b (e i).val

include ha hb hgrading

/-- The original compact lowest type determines the translated block
datum. Both full normalized coefficients are constructed independently;
all internal unitary shifts and orientation offsets are retained.
The supplied constituent correspondence transports every actual selected
module through both inductions for this original translation. -/
theorem signaturePositiveLevel_full_coefficient_comparison
    (hD : AlgebraicPointsSeparate D) (hd : d.IsValid)
    (hlowest : ∀ i, (unitaryBlockLowestCoordinate d i : ℂ) = Z₀.lowestWeight (plane (e i).val)) :
    ∃ W What : Representations.{u} Q.borelPair,
      Q.HasInducingCharacter W ∧
      (translateUnitaryInductionCoordinates Q (N : ℤ)).HasInducingCharacter What ∧
      (∀ i, (unitaryBlockLowestCoordinate (translateUnitaryDatum d (N : ℤ)) i : ℂ) = α i) ∧
      Nonempty (What ≅ pairCharacterTwist
        (unitaryInductionCharactersOfTrace Q (unitaryCoordinateDeterminantCharacter C N) N
          (unitaryCoordinateDeterminantCharacter_differential C N)).borel W) ∧
      ∀ X : Representations.{u} P, Q.Selects X →
        (translateUnitaryInductionCoordinates Q (N : ℤ)).Selects
          (pairCharacterTwist (unitaryCoordinateDeterminantCharacter C N) X) := by
  obtain ⟨W, hW⟩ := exists_unitary_full_inducing_coefficient Q hD hd
  have hdhat : (translateUnitaryDatum d (N : ℤ)).IsValid :=
    (translateUnitaryDatum_valid_iff d (N : ℤ)).mpr hd
  obtain ⟨What, hWhat⟩ := exists_unitary_full_inducing_coefficient
    (translateUnitaryInductionCoordinates Q (N : ℤ)) hD hdhat
  refine ⟨W, What, hW, hWhat, ?_, ?_, ?_⟩
  · intro i
    have hw : unitaryBlockLowestCoordinate (translateUnitaryDatum d (N : ℤ)) i =
        unitaryBlockLowestCoordinate d i + (N : ℝ) := by
      unfold unitaryBlockLowestCoordinate
      rw [translateUnitaryDatum_lowestWeight]
      cases h : finSumFinEquiv.symm i <;> simp [translateUnitaryWeight]
    rw [hw, Complex.ofReal_add, hlowest]
    have hN := orthogonalUnitaryTranslation_cast (Fintype.card I) (Fintype.card K)
      (Fintype.card E) (Fintype.card F) (signaturePositiveLevel_compact_rank_pos I K a b v)
    have h := signaturePositiveLevel_inducing_coordinate_translation E I F K P₀ hθ D₀ hD₀ Q₀ C₀ Z₀
      a b ha hb hgrading v (e i)
    rw [← hN] at h
    linear_combination -h
  · exact unitaryTranslatedInducingCoefficient_nonempty_iso Q hd hD
      (unitaryCoordinateDeterminantCharacter C N) N
      (unitaryCoordinateDeterminantCharacter_differential C N)
      (unitaryCoordinateDeterminantCharacter_point C N) W What hW hWhat
  · intro X hX
    exact unitaryAmbientDeterminant_selectedConstituent Q hd
      (unitaryCoordinateDeterminantCharacter C N) N
      (unitaryCoordinateDeterminantCharacter_differential C N)
      (unitaryCoordinateDeterminantCharacter_point C N) X hX

end OriginalCoefficients

end ClassicalFPP.SectionSix
