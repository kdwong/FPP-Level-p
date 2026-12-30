import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SiegelClassification
import AlgebraicFPP.Symplectic.SiegelLowestTransport
import AlgebraicFPP.Symplectic.SelectedUnitaryFamily
import AlgebraicFPP.Symplectic.TranslatedSeries
import AlgebraicFPP.Symplectic.SiegelBlockTranslation

/-! Standard induction from the content Levi of the quaternionic Siegel parabolic. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option Elab.async false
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

/-- The unitary standard series, with the split character on each
content factor before tensoring with the Siegel determinant. -/
def SiegelRelativeSeries : Prop :=
  let w : Module.Dual ℂ (D[p,q]).h := originalQuaternionicContentWeight p q α β
  let b := originalQuaternionicFullWeightBasis p q
  ∀ d : UnitaryBlockDatum p q, d.IsValid →
    d.lowestWeight = translateUnitaryWeight (quaternionicUnitaryWeight α β) (-(n : ℤ)) →
    ∀ (W : Representations.{0} (R).leviPair) (Z : Representations.{0} (Q).leviPair),
    (InLeviAdmissiblePacket (C₀) (w - (R).rhoU.comp (C₀).includeCompact) W ∧
      SiegelFineType α β ha hb i W) →
    (∃ lam, (R).HasLeviInfinitesimalCharacter W lam ∧
      SiegelBlocks.BlockCharacter d 0 (fun j ↦ b.repr lam j)) →
    RelativePacketSubquotient (siegelNestedData α β ha hb i) (C)
      (w - (Q).rhoU.comp (C).includeCompact) W Z →
    Z.IsIrreducible → (Cu).InInducedSeries d ((Y) Z)

theorem siegel_twist_series {d : UnitaryBlockDatum p q} (hd : d.IsValid)
    {Z : Representations.{0} (Q).leviPair}
    (h : (Cu).InInducedSeries (translateUnitaryDatum d (-(n : ℤ))) ((Y) Z)) :
    (Cu).InInducedSeries d (pairCharacterTwist (χ) ((Y) Z)) := by
  refine UnitaryMatrixCoordinates.InInducedSeries.twist (n) (χ) ?_ ?_ hd h
  · exact quaternionicSiegelDeterminantCharacter_differential p q (n)
  intro k
  rw [quaternionicSiegelDeterminantCharacter_point,
    compactUnitaryFactorUniversal_coordinate_entries]
  rfl

include hγ in
theorem SiegelRelativeSeries.selection
    (h : SiegelRelativeSeries α β ha hb i F hγ)
    (std : (Cu).IsStandard)
    (packet : ∀ d : UnitaryBlockDatum p q, d.IsValid → Nonempty ((Cu).TemperedPacket d)) :
    SiegelSelection α β ha hb i F := by
  dsimp only [SiegelSelection]
  intro d hd hw W Z T hW hχ hrel hZ
  intro e hi _ hlow
  let M := siegelMatrixCoordinates p q α β ha hb i F hγ
  let Z₀ := quaternionicSiegelUnitaryModule p q α β ha hb i Z
  have hs : M.InInducedSeries (translateUnitaryDatum d (-((p + q + 1 : ℕ) : ℤ))) Z₀ := by
    refine h _ ((translateUnitaryDatum_valid_iff d _).mpr hd) ?_ W Z hW ?_ hrel hZ
    · rw [translateUnitaryDatum_lowestWeight,hw]
    obtain ⟨lam,hc,hh⟩ := hχ
    exact ⟨lam,hc,hh.untwisted⟩
  have hmem := (siegel_twist_series α β ha hb i F hγ hd hs).of_iso e
  obtain ⟨hμ,_,_⟩ := (std.2.2 d hd).1
  exact UnitaryMatrixCoordinates.selected_iso std packet hd hi hmem
    (siegel_lowest_unitary α β ha hb i F std.1.1 T d.lowestWeight hμ hlow)

end ClassicalFPP.SectionFive
