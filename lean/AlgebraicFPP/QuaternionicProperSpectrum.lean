import SharedGK.Modules.Basic
import AlgebraicFPP.TypeALeviSpectrum
import AlgebraicFPP.QuaternionicDiagonalSpectrum
import AlgebraicFPP.QuaternionicParabolic

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

theorem spectrum_of_proper_character (hD : D.HasKillingNorm) {μ : Fin n → ℕ}
    (hm : Antitone μ) (hp : μ ≠ 0)
    [(C.parabolic hD hm hp).ambientPair.Presentation]
    (Z : Representations.{0} (C.parabolic hD hm hp).leviPair) [Nontrivial Z.V]
    {u : Fin n → ℝ} {ξ η : Module.Dual ℂ (C.parabolic hD hm hp).C.h}
    (hξ : (C.parabolic hD hm hp).HasLeviInfinitesimalCharacter Z
      (ξ - (C.parabolic hD hm hp).rhoU))
    (hη : (C.parabolic hD hm hp).HasLeviInfinitesimalCharacter Z
      (η - (C.parabolic hD hm hp).rhoU))
    (hv : C.HasSpectrum μ u η) : C.HasSpectrum μ u ξ := by
  refine (C.parabolic hD hm hp).block_spectrum_of_levi_character C.fullCoordinates Z
    (ξ := ξ) (η := η) (grade := quaternionicGrading μ) (v := quaternionicSpectrum μ u) ?_ hξ hη hv
  intro i j h
  exact Complex.ofReal_injective (((C.grading_entry μ i).symm.trans h).trans
    (C.grading_entry μ j))

end Matrices
end TypeC
end ClassicalFPP.SectionNine
