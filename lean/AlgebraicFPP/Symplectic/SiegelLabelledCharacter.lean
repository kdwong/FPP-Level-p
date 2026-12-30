import AlgebraicFPP.Symplectic.SiegelContentAxes
import AlgebraicFPP.Symplectic.SiegelMatchedBlocks
import AlgebraicFPP.Symplectic.SiegelMatrixCoordinates
import AlgebraicFPP.Symplectic.NestedBlockAxes
import AlgebraicFPP.Symplectic.SiegelBlockLabels
import AlgebraicFPP.Symplectic.LabelledLeviCharacter

/-! Joint identification of all block infinitesimal characters on the fine Levi. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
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
attribute [local instance 100] LieRing.ofAssociativeRing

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

local notation "Q" => quaternionicSiegelProperParabolic p q α β ha hb i
local notation "R" => quaternionicContentProperParabolic α β ha hb i
local notation "N" => siegelNestedData α β ha hb i

local notation "b₀" => originalQuaternionicCompactCartanBasis p q
local notation "b₁" => (originalQuaternionicCompactCartanBasis p q).map
  (originalQuaternionicCartanEquiv p q).toLinearEquiv
local notation "J" => quaternionicSiegelLeviLieEquiv p q α β ha hb i
local notation "S" => quaternionicSiegelMatrixCoordinates p q

variable (F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q)
    (hγ : F.conjugation = quaternionicSiegelUnitaryConjugation p q α β ha hb i)
local notation "Cu" => siegelMatrixCoordinates p q α β ha hb i F hγ
variable {d : UnitaryBlockDatum p q} {B D : Type}
    [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (U : (siegelMatrixCoordinates p q α β ha hb i F hγ).BlockInductionCoordinates d B D)
    (r : U.RelativeCoordinates (siegelNestedData α β ha hb i).relative (siegel_identifies α β ha hb i))


theorem siegel_relative_axis (k : Fin p ⊕ Fin q) :
    (Cu).lie (r.levi.symm (LieSubalgebra.inclusion (R).cartan_le_levi ((b₁) k))).val =
      Matrix.single (finSumFinEquiv k) (finSumFinEquiv k) 1 :=
  (N).relative_cartan_axis U (siegel_identifies α β ha hb i) r _ _
    (siegel_content_axis α β ha hb i k)

theorem siegel_labelled_character (W : Representations.{0} (R).leviPair)
    (h : ∃ lam, (R).HasLeviInfinitesimalCharacter W lam ∧
      SiegelBlocks.BlockCharacter d 0 (fun j ↦ (originalQuaternionicFullWeightBasis p q).repr lam j)) :
    U.HasBlockCharacter 0 (W.action.comp r.levi.toLieHom) := by
  obtain ⟨lam,hχ,σ,hs,he⟩ := h
  refine U.block_character_of_cartan (R) r.levi (b₁)
    (siegel_relative_axis α β ha hb i F hγ U r) W lam hχ 0 σ hs ?_
  intro a
  have hx := he a
  change (b₁).dualBasis.repr lam (σ a) = _ at hx
  have hh := ((b₁).dualBasis_repr lam (σ a)).symm.trans hx
  rw [Nat.cast_zero] at hh
  rw [Complex.ofReal_zero]
  exact hh

end ClassicalFPP.SectionFive
