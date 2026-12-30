import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.RestrictedParameterAction

/-! The positive eigenspace relation for evaluation along a restricted parabolic. -/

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


theorem restricted_spectral_relation (H : h) (r : ℝ) (R : h → Prop)
    (hR : ∀ X, ⁅H,X⁆ = (r : ℂ) • X → R X) (hQ : ∀ X, R X → X ∈ Q)
    (hzero : ∀ X : Q, R X.val → ∀ z : (W).V, (W).action (j X) z = 0)
    (Y : h) (hY : ⁅H,⁅H,Y⁆⁆ = (r : ℂ)^2 • Y) (w : (S).V) :
    (r : ℂ) • (ev) ((S).action (i Y) w) + (ev) ((S).action (i ⁅H,Y⁆) w) = 0 := by
  let U := (r : ℂ) • Y + ⁅H,Y⁆
  have hu : R U := by
    apply hR
    change LieAlgebra.ad ℂ h H ((r : ℂ) • Y + ⁅H,Y⁆) = _
    rw [map_add,map_smul]
    change (r : ℂ) • ⁅H,Y⁆ + ⁅H,⁅H,Y⁆⁆ = (r : ℂ) • ((r : ℂ) • Y + ⁅H,Y⁆)
    rw [hY,smul_add,smul_smul,pow_two,add_comm]
  let X : Q := ⟨U,hQ U hu⟩
  have hz : (ev) ((S).action (i U) w) = 0 :=
    ((he) X w).trans (hzero X hu ((ev) w))
  let Φ := (ev).comp ((ρ).toLinearMap.flip w)
  change Φ ((r : ℂ) • Y + ⁅H,Y⁆) = 0 at hz
  rw [map_add,map_smul] at hz
  exact hz

end ClassicalFPP.CartanPair
