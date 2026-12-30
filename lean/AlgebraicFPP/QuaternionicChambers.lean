import AlgebraicFPP.QuaternionicParabolic
import AlgebraicFPP.CompatibleCartan

/-! The compact and full choices of positive roots in the quaternionic case. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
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

def chambers (hD : D.HasKillingNorm) {μ : Fin n → ℕ} (hm : Antitone μ) (hne : μ ≠ 0) :
    D.CompatibleChambers (B := compactGradingStabilizer P (C.grading μ).val) (C.parabolic hD hm hne) where
  contains T := (C.embed T).property
  positive := D.positiveElement
  compact _ := Iff.rfl
  regular a _ := C.fullCartan.regular a
  full a _ := C.fullCartan.rootBase_isPos_iff a


end Matrices
end TypeC
end ClassicalFPP.SectionNine
