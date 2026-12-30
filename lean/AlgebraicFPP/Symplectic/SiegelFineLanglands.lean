import AlgebraicFPP.Symplectic.SiegelLanglandsQuotient
import AlgebraicFPP.Symplectic.PrincipalFromLie
import AlgebraicFPP.Symplectic.SiegelAngularLine
import AlgebraicFPP.Symplectic.SiegelLabelledCharacter

/-! The unitary Langlands map implies the prescribed quotient on every fine Siegel Levi. -/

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

theorem FineLanglandsQuotients.of_block_maps (h : (Cu).BlockLanglandsMaps) :
    FineLanglandsQuotients α β ha hb i F hγ := by
  intro d hd hw W hW hχ B D _ _ _ _ U r
  have hi := r.on_levi.irreducible U.leviPairPresentation.separates hW.1.2.1
  exact U.principal_of_langlands_map h hd _ hi
    (siegel_angular_line α β ha hb i F hγ U r hd hw W hW.2)
    (siegel_labelled_character α β ha hb i F hγ U r W hχ)

end ClassicalFPP.SectionFive
