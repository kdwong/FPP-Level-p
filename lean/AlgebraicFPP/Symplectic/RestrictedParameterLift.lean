import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.RestrictedParameterAction
import ClassicalFPP.EnvelopingAdjunction

/-! The canonical map from the restriction of a normalized standard
module to coinduction from the restricted inducing action. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)


variable
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} M)
    {h : Type u} [LieRing h] [LieAlgebra ℂ h] (Q : LieSubalgebra ℂ h)
    (i : h →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g₀)) (j : Q →ₗ⁅ℂ⁆ N.parabolicData.parabolic)
    (hj : ∀ X, (j X).val = i X.val)

local notation "S" => P.ordinaryMember M N χ Z
local notation "W" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "ev" => N.parameterEvaluation P.preservesBracket χ Z
local notation "ρ" => (S).action.comp i
local notation "σ" => (W).action.comp j
local notation "he" => P.restricted_parameter_action M N χ Z Q i j hj

include hj


def restrictedInductionLift : (S).V →ₗ[ℂ] envelopingCoinduced Q (σ) :=
  EnvelopingCoinduction.lift Q (σ) (ρ) (ev) (he)

theorem restrictedInductionLift_counit (w : (S).V) :
    EnvelopingCoinduction.counit Q (σ) (P.restrictedInductionLift M N χ Z Q i j hj w) = (ev) w :=
  EnvelopingCoinduction.counit_lift Q (σ) (ρ) (ev) (he) w

theorem restrictedInductionLift_action (X : h) (w : (S).V) :
    P.restrictedInductionLift M N χ Z Q i j hj ((ρ) X w) =
      EnvelopingCoinduction.action Q (σ) X (P.restrictedInductionLift M N χ Z Q i j hj w) :=
  EnvelopingCoinduction.lift_intertwines Q (σ) (ρ) (ev) (he) X w

end ClassicalFPP.CartanPair
