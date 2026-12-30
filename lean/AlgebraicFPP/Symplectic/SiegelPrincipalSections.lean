import AlgebraicFPP.Symplectic.SiegelAngularLine
import AlgebraicFPP.Symplectic.SiegelLabelledCharacter
import AlgebraicFPP.Symplectic.BlockAngularSubquotient
import AlgebraicFPP.Symplectic.BlockPrincipalSection
import AlgebraicFPP.Symplectic.RelativeBlockInduction
import AlgebraicFPP.Symplectic.RelativeBlockDegree

/-! The labelled fine inducing coefficient is a subquotient of the
minimal principal series of the block Levi. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxHeartbeats 1550000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

local notation "K[" r "," t "]" => quaternionicCompactProductCoordinateAlgebra r t
local notation "D[" r "," t "]" => originalQuaternionicCompactWeightData r t
local notation "P[" r "," t "]" => originalQuaternionicSymplecticCartanPair r t
open CategoryTheory

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal


variable {p q : ℕ} (α : Weight p) (β : Weight q)
    (ha : Antitone α) (hb : Antitone β) (i : Fin p ⊕ Fin q)
    (F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q)
    (hγ : F.conjugation = quaternionicSiegelUnitaryConjugation p q α β ha hb i)
local notation "Cu" => siegelMatrixCoordinates p q α β ha hb i F hγ
local notation "R" => quaternionicContentProperParabolic α β ha hb i
local notation "C₀" => quaternionicContentBottomLayerCartan α β ha hb i
local notation "C" => quaternionicSiegelBottomLayerCartan α β ha hb i
local notation "Q" => quaternionicSiegelProperParabolic p q α β ha hb i
local notation "n" => (p + q + 1 : ℕ)
local notation "χ" => quaternionicSiegelDeterminantCharacter p q (n)
local notation "Y" => quaternionicSiegelUnitaryModule p q α β ha hb i

local notation "N" => siegelNestedData α β ha hb i
local notation "I" => (N).relative.rightInductionFunctor (Q).levi_preservesBracket (N).relative.degree


theorem siegel_principal_section
    (hs : (Cu).RealizesBlockData)
    {d : UnitaryBlockDatum p q} (hd : d.IsValid)
    (hw : d.lowestWeight = translateUnitaryWeight (quaternionicUnitaryWeight α β) (-(n : ℤ)))
    (W : Representations.{0} (R).leviPair) (hi : W.IsIrreducible)
    (hW : SiegelFineType α β ha hb i W)
    (hχ : ∃ lam, (R).HasLeviInfinitesimalCharacter W lam ∧
      SiegelBlocks.BlockCharacter d 0 (fun j ↦ (originalQuaternionicFullWeightBasis p q).repr lam j)) :
    ∃ V : Representations.{0} (R).leviPair,
      Representations.IsSubquotient W V ∧ (Cu).FullSeries d ((Y) ((I).obj V)) := by
  obtain ⟨B,D,hB,hD,hBH,hDH,U,_⟩ := (hs d hd).2.2
  letI := hB
  letI := hD
  letI := hBH
  letI := hDH
  obtain ⟨r⟩ := siegel_relative_coordinates α β ha hb i hd hw («C» := Cu) rfl rfl U
  have hirr := r.on_levi.irreducible U.leviPairPresentation.separates hi
  obtain ⟨Z,hZ,hsub⟩ := U.angular_subquotient hd _ hirr
    (siegel_angular_line α β ha hb i F hγ U r hd hw W hW)
    (siegel_labelled_character α β ha hb i F hγ U r W hχ)
  obtain ⟨V,hWV,hV⟩ := r.lift_principal_subquotient U.leviPairPresentation.separates W Z hZ hsub
  exact ⟨V,hWV,r.full_series (compactUnitaryFactor_pointsSeparate p q)
    U.leviPairPresentation.separates (Q).levi_preservesBracket V (r.degree hd) hV⟩

end ClassicalFPP.SectionFive
