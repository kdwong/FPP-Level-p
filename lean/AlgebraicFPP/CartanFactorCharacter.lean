import AlgebraicFPP.CartanFactorPositive
import AlgebraicFPP.CartanIndependence
import ClassicalFPP.PositiveFactorRho
import ClassicalFPP.SectionFourPositiveFactorCharacter

/-! The normalized character of a Cartan factor in an arbitrary chamber. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {Q : ProperThetaStableParabolic P B}
  {L S : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing S] [LieAlgebra ℂ S]
  {C : PositiveCartan L} {e : (L × S) ≃ₗ⁅ℂ⁆ Q.l}

local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "𝔤" => ℂ ⊗[ℝ] g

namespace CartanFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable (F : CartanFactor Q C e)
local notation "H₀" => F.projection Q.C.positiveElement

open SectionFour
local notation "inc" => e.toLieHom.comp (LieHom.inl ℂ L S)

theorem inclusion_eq : (j).comp F.inclusion = (inc).comp C.h.incl := by
  apply LieHom.ext
  exact F.include_eq

theorem rho (Y : C.h) : Q.rhoL (F.inclusion Y) = F.chamber.rho Y :=
  positiveFactor_rhoL Q F.chamber e F.inclusion F.inclusion_eq
    F.include_positive F.project_positive Y

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

/-- The parameter on the first summand is the restriction of the
normalized Levi parameter, independently of the positive system on
the first summand. -/
theorem character (Z : Representations.{0} Q.leviPair) (ψ : Module.Dual ℂ Q.C.h)
    (hZ : Q.HasLeviInfinitesimalCharacter Z ψ) :
    HasInfinitesimalCharacter (Z.action.comp (inc))
      (C.centralCharacter (ψ.comp F.inclusion.toLinearMap)) := by
  have he : C.centralCharacter (ψ.comp F.inclusion.toLinearMap) =
      F.chamber.centralCharacter (ψ.comp F.inclusion.toLinearMap) :=
    PositiveCartan.centralCharacter_independent C.h C.positiveElement (H₀)
      C.regular F.regular _
  rw [he]
  exact positiveFactor_hasInfinitesimalCharacter Q F.chamber e F.inclusion
    F.inclusion_eq F.include_positive F.rho Z ψ hZ

end CartanFactor
end ClassicalFPP
