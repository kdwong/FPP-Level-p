import AlgebraicFPP.UnitarySelectionUnique
import AlgebraicFPP.Symplectic.SiegelAlignedSeries
import AlgebraicFPP.Symplectic.SiegelLowestBeforeTwist
import AlgebraicFPP.Symplectic.SiegelSeries

/-! Prescribed-lowest-type selection for the Siegel factor of
the quaternionic group, using the angular subquotient of the actual
principal series. -/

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
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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


set_option allowUnsafeReducibility true in
attribute [local irreducible] RelativeNormalizedInductionData.rightInductionFunctor
  quaternionicSiegelUnitaryModule siegelNestedData

set_option maxHeartbeats 650000 in
theorem siegel_selection_of_subquotients
    (std : (Cu).IsStandard) :
    SiegelSelection α β ha hb i F := by
  refine fun d hd hw W Z T hW hχ hrel hZ e hi _ hlow ↦ ?_
  have hl := siegel_lowest_before_twist α β ha hb i (Z := Z) (T := T) hZ e
    ((congrArg (fun μ ↦ ∃ τ, (C).IsLeviLowest T τ (quaternionicUnitaryCoordinateWeight p q μ)) hw).mp hlow)
  have hs : (Cu).InInducedSeries (translateUnitaryDatum d (-(n : ℤ))) ((Y) Z) := by
    refine siegel_series_of_aligned_types α β ha hb i F hγ std.2.2
      ((translateUnitaryDatum_valid_iff d _).mpr hd) ?_ W Z hW.1.2.1 hW.2 ?_ hrel.1 hZ hl
    · rw [translateUnitaryDatum_lowestWeight,hw]
    exact hχ.elim fun lam hlam ↦ ⟨lam, hlam.1, hlam.2.untwisted⟩
  have hmem := (siegel_twist_series α β ha hb i F hγ hd (Z := Z) hs).of_iso e
  have hμ := (std.2.2 d hd).1.1
  exact UnitaryMatrixCoordinates.selected_of_standard (X := (Y) T) std hd hi hmem
    (siegel_lowest_unitary α β ha hb i F std.1.1 T d.lowestWeight hμ hlow)

end ClassicalFPP.SectionFive
