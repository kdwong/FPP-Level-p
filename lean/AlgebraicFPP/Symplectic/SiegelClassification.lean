import ClassicalFPP.SectionFiveQuaternionicUnitaryWeight
import AlgebraicFPP.Symplectic.SiegelMatrixCoordinates
import AlgebraicFPP.Symplectic.QuaternionicNestedSiegel
import AlgebraicFPP.Symplectic.SiegelBlockLabels
import ClassicalFPP.SectionFourRelativeLowestTypeCorrespondence
import ClassicalFPP.SectionFiveUnitaryIntervals
import ClassicalFPP.SectionFiveQuaternionicSiegelDeterminantComparison

/-! Prescribed lowest types on the unitary Siegel Levi. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 5100000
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


/-- The lowest type of the fine Levi selected by the original bottom
layer, with the full noncompact shift retained. -/
def SiegelFineType {p q : ℕ} (α : Weight p) (β : Weight q)
    (ha : Antitone α) (hb : Antitone β) (i : Fin p ⊕ Fin q)
    (W : Representations.{0} (quaternionicContentProperParabolic α β ha hb i).leviPair) : Prop :=
  let C := quaternionicContentBottomLayerCartan α β ha hb i
  ∃ τ ξ, C.IsLeviLowest W τ ξ ∧ originalQuaternionicRowWeight p q α β = ξ + C.noncompactShift

/-- Prescribed-lowest-type uniqueness for the unitary Levi. The parameter
of each inducing factor and the compact row are given in advance. The
conclusion identifies the irreducible constituent, without prescribing
a sign or asserting the existence of any system of block labels.
See Wong, Theorem 2.1, Proposition 4.5 and Definition 4.7. -/
def SiegelSelection {p q : ℕ} (α : Weight p) (β : Weight q)
    (ha : Antitone α) (hb : Antitone β) (i : Fin p ⊕ Fin q)
    (F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q) : Prop :=
  let R := quaternionicContentProperParabolic α β ha hb i
  let C₀ := quaternionicContentBottomLayerCartan α β ha hb i
  let C := quaternionicSiegelBottomLayerCartan α β ha hb i
  let Q := quaternionicSiegelProperParabolic p q α β ha hb i
  let w : Module.Dual ℂ (D[p,q]).h := originalQuaternionicContentWeight p q α β
  let b := originalQuaternionicFullWeightBasis p q
  let n := p+q+1
  ∀ (d : UnitaryBlockDatum p q), d.IsValid → d.lowestWeight = quaternionicUnitaryWeight α β →
    ∀ (W : Representations.{0} R.leviPair) (Z T : Representations.{0} Q.leviPair),
    (InLeviAdmissiblePacket C₀ (w - R.rhoU.comp C₀.includeCompact) W ∧
      SiegelFineType α β ha hb i W) →
    (∃ lam, R.HasLeviInfinitesimalCharacter W lam ∧
      SiegelBlocks.BlockCharacter d n (fun j ↦ b.repr lam j)) →
    RelativePacketSubquotient (siegelNestedData α β ha hb i) C
      (w - Q.rhoU.comp C.includeCompact) W Z →
    Z.IsIrreducible →
    let Y := quaternionicSiegelUnitaryModule p q α β ha hb i T
    let γ := quaternionicSiegelUnitaryConjugation p q α β ha hb i
    (Y ≅ pairCharacterTwist (quaternionicSiegelDeterminantCharacter p q n)
      (quaternionicSiegelUnitaryModule p q α β ha hb i Z)) →
    Y.IsIrreducible → (∃ H : Y.InvariantHermitianForm γ, H.toForm.Nondegenerate) →
    (∃ τ, C.IsLeviLowest T τ (quaternionicUnitaryCoordinateWeight p q d.lowestWeight)) →
      Nonempty (F.representation d ≅ Y)

/-- The standard unitary realization, the prescribed constituent,
contragredient forms, and the interval calculations of Section 3.
The same unitary realization is used for every inducing character. -/
def SiegelUnitaryInputs (p q : ℕ) : Prop :=
  ∀ (α : Weight p) (β : Weight q) (ha : Antitone α) (hb : Antitone β)
    (i : Fin p ⊕ Fin q),
    ∃ (F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q)
      (hγ : F.conjugation = quaternionicSiegelUnitaryConjugation p q α β ha hb i),
      (siegelMatrixCoordinates p q α β ha hb i F hγ).IsStandard ∧
      SiegelSelection α β ha hb i F ∧ F.DualIsotypicForms ∧ F.ChainIntervals

end ClassicalFPP.SectionFive
