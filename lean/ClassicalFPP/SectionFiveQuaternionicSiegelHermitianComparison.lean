import ClassicalFPP.SectionFiveQuaternionicSiegelModuleComparison
import ClassicalFPP.CoordinateConjugationTransport
import ClassicalFPP.SectionFourPairConjugationTransport

/-! The actual selected Siegel Levi module and its unchanged invariant Hermitian form. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ)
private local instance siegelHermitianComparisonOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
local notation "U" => originalQuaternionicSiegelPair p q
local notation "φ" => quaternionicSiegelCompactHopfEquiv p q

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification
private local instance : LieRing (quaternionicSiegelComplexLie p q) := inferInstance
private local instance : LieAlgebra ℂ (quaternionicSiegelComplexLie p q) := inferInstance

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "J" => quaternionicSiegelLeviLieEquiv p q α β hα hβ i₀
local notation "Γ" => (Q).leviPairConjugation (originalQuaternionicSymplecticCartanPair_real p q)
local notation "γ" => CoordinateConjugation.transport (φ) (Γ).coordinate
local notation "κ" => realLieConjugation (quaternionicSiegelRealLie ε hε)

/-- The original real Levi structure, expressed on the standard unitary Siegel pair. -/
def quaternionicSiegelUnitaryConjugation : PairConjugation U :=
  pairCoordinateConjugation (Q).leviPair (U) (φ).toBialgHom (J).toLieHom (J).injective
    (Γ) (γ) (κ)
    (quaternionicSiegelLeviLieEquiv_conjugation p q α β hα hβ i₀)
    (CoordinateConjugation.transport_intertwines (φ) (Γ).coordinate)
    (quaternionicSiegelPairComparison_inclusion p q α β hα hβ i₀)
    (quaternionicSiegelPairComparison_adjoint p q α β hα hβ i₀)

theorem quaternionicSiegelUnitaryConjugation_lie (x : quaternionicSiegelComplexLie p q) :
    (quaternionicSiegelUnitaryConjugation p q α β hα hβ i₀).lie x = (κ) x := rfl

/-- Section 4's form transport preserves every value of the actual inducing form. -/
theorem exists_quaternionicSiegelUnitaryForm (Z : Representations.{0} (Q).leviPair)
    (H : Z.InvariantHermitianForm Γ) :
    ∃ K : (quaternionicSiegelUnitaryModule p q α β hα hβ i₀ Z).InvariantHermitianForm
        (quaternionicSiegelUnitaryConjugation p q α β hα hβ i₀),
      K.toForm = H.toForm :=
  exists_pairCoordinateTransport_form (Q).leviPair (U) (φ).toBialgHom (J).toLieHom
    (J).injective (Γ) (γ) (κ)
    (quaternionicSiegelLeviLieEquiv_conjugation p q α β hα hβ i₀)
    (CoordinateConjugation.transport_intertwines (φ) (Γ).coordinate)
    (quaternionicSiegelPairComparison_inclusion p q α β hα hβ i₀)
    (quaternionicSiegelPairComparison_adjoint p q α β hα hβ i₀)
    (compactUnitaryFactor_pointsSeparate p q) Z H

end ClassicalFPP.SectionFive
