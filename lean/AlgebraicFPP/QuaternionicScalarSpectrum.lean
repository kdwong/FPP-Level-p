import SharedGK.Modules.Basic
import AlgebraicFPP.TypeACentralSpectrum
import AlgebraicFPP.QuaternionicDiagonalSpectrum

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

theorem spectrum_of_zero_row {μ : Fin n → ℕ} (he : μ = 0)
    {u : Fin n → ℝ} {ξ η : Module.Dual ℂ C.fullCartan.h}
    (hχ : C.fullCartan.centralCharacter ξ = C.fullCartan.centralCharacter η)
    (hv : C.HasSpectrum μ u η) : C.HasSpectrum μ u ξ := by
  refine C.fullCoordinates.block_spectrum_of_central_character
    (grade := quaternionicGrading μ) (v := quaternionicSpectrum μ u) ?_ hχ hv
  subst μ
  rintro (i|i) (j|j) <;> simp [quaternionicGrading]

end Matrices
end TypeC
end ClassicalFPP.SectionNine
