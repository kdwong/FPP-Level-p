import AlgebraicFPP.Symplectic.CompactFibreLowest
import AlgebraicFPP.Symplectic.CompactFibreVector
import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.QuaternionicCompactCharacter
import AlgebraicFPP.Symplectic.CompactLeviCoefficient
import AlgebraicFPP.Symplectic.SiegelClassification
import AlgebraicFPP.Symplectic.FibreWeightVector

/-! A compact eigenvector at the actual lowest type of the fine Siegel Levi. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 580000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Contents
open PolarRestriction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "I" => Fin p ⊕ Fin q
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "H" => quaternionicFullCartan ε hε
local notation "T" => originalQuaternionicCompactCartan p q
local notation "a₀" => originalQuaternionicCompactCartanBasis p q
local notation "b" => originalQuaternionicFullWeightBasis p q
private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "c" => quaternionicContentCoordinates α β
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "j" => LieSubalgebra.inclusion (Q).cartan_le_levi
local notation "a" => coordinateBasis p q
local notation "D" => realization α β hα hβ i₀
local notation "C" => quaternionicContentBottomLayerCartan α β hα hβ i₀
local notation "W" => Rows.compactWeight α β

theorem compact_vector (X : Representations.{0} (Q).leviPair)
    (h : SiegelFineType α β hα hβ i₀ X) :
    ∃ v : X.V, v ≠ 0 ∧ ∀ Y : (Q).l,
      (∀ i k, Rows.side i ≠ Rows.side k → (D).matrix Y i k = 0) →
      X.action Y v = weightedTrace (W) ((D).matrix Y) • v := by
  exact (C).compact_levi_vector X (D) Rows.side (W) (fun i ↦ (a₀) i)
    (compactCharacter α β hα hβ i₀) (compactCharacter_lie α β hα hβ i₀)
    (compactCharacter_off α β hα hβ i₀) (matrix_unit α β hα hβ i₀)
    (originalQuaternionicRowWeight p q α β) (compactCharacter_cartan α β hα hβ i₀)
    (lowest_eval α β hα hβ i₀) h

end ClassicalFPP.SectionFive.Contents
