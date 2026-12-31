import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFactorShift
/-! The parameter on a Cartan element supported on one factor of the Levi. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 510000

namespace ClassicalFPP.CartanFactor
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} {Q : ProperThetaStableParabolic P B}
  {L S : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [LieRing S] [LieAlgebra ℂ S]
  {C : PositiveCartan L} {e : (L × S) ≃ₗ⁅ℂ⁆ Q.l} (F : CartanFactor Q C e)

theorem retract_first (H : Q.C.h)
    (h : (e.symm (LieSubalgebra.inclusion Q.cartan_le_levi H)).2 = 0) :
    F.inclusion (F.projection H) = H := by
  let i := LieSubalgebra.inclusion Q.cartan_le_levi
  suffices he : i (F.inclusion (F.projection H)) = i H from Subtype.ext (congrArg (fun v : Q.l ↦ v.val) he)
  rw [show i (F.inclusion (F.projection H)) = e ((F.projection H).val,0) from F.include_eq _]
  exact (congrArg e (show ((F.projection H).val,(0:S)) = e.symm (i H) from
    Prod.ext (F.project_eq H) h.symm)).trans (e.apply_symm_apply _)

theorem parameter_at_first (ξ : Module.Dual ℂ Q.C.h) (H : Q.C.h)
    (h : (e.symm (LieSubalgebra.inclusion Q.cartan_le_levi H)).2 = 0) :
    (ξ - Q.rhoU).comp F.inclusion.toLinearMap (F.projection H) = ξ H := by
  rw [F.unshifted_parameter, LinearMap.comp_apply]
  exact congrArg ξ (F.retract_first H h)

#print axioms parameter_at_first
end ClassicalFPP.CartanFactor
