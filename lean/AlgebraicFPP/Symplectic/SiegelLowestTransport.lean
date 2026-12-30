import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SiegelCompactRho
import ClassicalFPP.SectionFiveQuaternionicSiegelHighest
import ClassicalFPP.SectionFiveQuaternionicSiegelCompactTypes
import ClassicalFPP.PrescribedLeviAdmissibilityAndUniqueness
import ClassicalFPP.SectionFourActualUnitaryWitness

/-! Lowest compact types for the matrix realization of the Siegel Levi. -/

noncomputable section
open Langlands.HarishChandra Matrix ClassicalFPP.SectionFour

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct Classical

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {p q : ℕ}
private local instance siegelBottomInputOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "G" => ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "D" => originalQuaternionicCompactWeightData p q
local notation "T" => originalQuaternionicCompactCartan p q
local notation "E" => originalQuaternionicCartanEquiv p q
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
local notation "hK" => quaternionicCompactProductAlgebraicPointsSeparate p q

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : Module.Flat ℂ B := by
  letI : Module.Free ℂ B := Module.Free.of_divisionRing ℂ B
  exact Module.Flat.of_free
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "C" => quaternionicSiegelBottomLayerCartan α β hα hβ i₀
local notation "b" => originalQuaternionicCompactCartanBasis p q
local notation "z" => originalQuaternionicCompactWeightCoordinates p q
local notation "W" => quaternionicUnitaryCoordinateWeight p q
attribute [local irreducible] compactUnitaryFactorCoordinates

theorem siegel_lowest_unitary
    (F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q)
    (hF : ∀ μ hμ, (compactUnitaryFactorCoordinates p q).HasHighestWeight
      (F.compactType μ hμ) μ)
    (Z : Representations.{0} (Q).leviPair) (μ : UnitaryWeight p q)
    (hμ : μ.IsDominantIntegral)
    (hlow : ∃ τ, (C).IsLeviLowest Z τ ((W) μ)) :
    F.IsLowestOnModule (quaternionicSiegelUnitaryModule p q α β hα hβ i₀ Z) μ := by
  obtain ⟨τ,ho,ht,hmin⟩ := hlow
  have hw (ν : UnitaryWeight p q) (hν : ν.IsDominantIntegral) :
      (C).IsLeviHighestWeight
        (quaternionicSiegelLeviType p q (F.compactType ν hν)) ((W) ν) :=
    quaternionicSiegelLeviType_highest p q α β hα hβ i₀ (C) _ _ (hF ν hν)
  refine ⟨hμ,?_,?_⟩
  · exact (quaternionicSiegelLeviType_occurs p q α β hα hβ i₀ (F.compactType μ hμ) Z).mp
      ((C).leviType_occurs_of_same_highestWeight Z
        (quaternionicSiegelLeviType p q (F.compactType μ hμ)) τ ((W) μ) (hw μ hμ) ht ho)
  intro ν hν hocc
  exact le_of_eq_of_le (siegel_lowest_cost α β hα hβ i₀ μ).symm
    (le_of_le_of_eq
      (hmin (quaternionicSiegelLeviType p q (F.compactType ν hν)) ((W) ν)
        ((quaternionicSiegelLeviType_occurs p q α β hα hβ i₀ (F.compactType ν hν) Z).mpr hocc)
        (hw ν hν))
      (siegel_lowest_cost α β hα hβ i₀ ν))

end ClassicalFPP.SectionFive
