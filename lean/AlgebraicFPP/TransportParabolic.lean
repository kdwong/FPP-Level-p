import SharedGK.Modules.Basic
import AlgebraicFPP.TransportParabolicSubalgebra
import AlgebraicFPP.StableGradingParabolic

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
namespace CartanPair
variable {g h : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  (e : g ≃ₗ⁅ℝ⁆ h)

local notation "E" => complexificationLieEquiv e

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] (Q : CartanPair A h)
open TauCeti.Comodule

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (R : ProperThetaStableParabolic Q B)
local notation "P₁" => inRealCoordinates e Q
local notation "D₁" => R.C.imageBy (E).symm
local notation "T₁" => R.C.imageTransport (E).symm
local notation "H₁" => (T₁).e R.grading

theorem transported_grading_real (β : (D₁).h.root) : (β.val H₁).im = 0 := by
  obtain ⟨α,rfl⟩ := (T₁).roots.surjective β
  rw [(T₁).roots_eval]
  exact R.grading_real α

theorem transported_grading_positive (β : (D₁).h.root) (hβ : (D₁).rootBase.IsPos β) :
    0 ≤ (β.val H₁).re := by
  obtain ⟨α,rfl⟩ := (T₁).roots.surjective β
  rw [(T₁).roots_eval]
  exact R.adapted α ((R.C.rootBase_isPos_iff α).mpr
    ((R.C.image_positive (E).symm α).mpr (((D₁).rootBase_isPos_iff _).mp hβ)))

/-- The proper parabolic in the new real coordinates with the transported
Cartan, positive system and grading. -/
def transportParabolic :
    ProperThetaStableParabolic P₁ (compactGradingStabilizer P₁ (H₁).val) :=
  parabolicOfStableGrading P₁ D₁ H₁ (transported_imaginary e Q R)
    (transported_grading_real e Q R) (transported_grading_positive e Q R)
    (transported_parabolic_proper e Q R) (transported_parabolic_theta e Q R)

end CartanPair
end ClassicalFPP
