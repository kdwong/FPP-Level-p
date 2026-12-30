import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryParabolicAdjointTrace

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

universe u

variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {α : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C α} (J : InductionGeometry G O T)

local notation "p" => J.data.outer.parabolicData.parabolic

/-- The adjoint trace on the real parabolic is the trace on its
complex radical if the adjoint trace of the Levi vanishes. -/
theorem outerRadical_trace_ad_real
    (hl : ∀ x : G.levi, LinearMap.trace ℂ G.levi (LieAlgebra.ad ℂ G.levi x) = 0)
    (Y : J.outerRealParabolic) :
    let N := J.data.outer.parabolicData
    let X : N.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
    LinearMap.trace ℂ N.radical.V (N.radical.action X) =
      (LinearMap.trace ℝ J.outerRealParabolic
        (LieAlgebra.ad ℝ J.outerRealParabolic Y) : ℂ) := by
  intro N X
  have h := N.trace_ad_eq_radical_add_levi
    (LieSubalgebra.inclusion J.levi_le_outer).toLinearMap J.outer_retraction X
  rw [hl, add_zero] at h
  exact h.symm.trans (J.outerParabolic_trace_ad_real Y)

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
