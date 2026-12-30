import ClassicalFPP.RelativeProjectionTrace
import ClassicalFPP.OrdinaryOuterRealParabolic

/-! Adjoint traces on the real and complex ordinary parabolics. -/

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

/-- The complexified adjoint trace is the real adjoint trace on a real
tangent of the actual ordinary parabolic. -/
theorem outerParabolic_trace_ad_real (Y : J.outerRealParabolic) :
    LinearMap.trace ℂ p
      (LieAlgebra.ad ℂ p ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩) =
      (LinearMap.trace ℝ J.outerRealParabolic (LieAlgebra.ad ℝ J.outerRealParabolic Y) : ℂ) := by
  let f := complexificationLieHom J.outerRealParabolic.incl
  have hf : Function.Injective f := by
    intro x y he
    have hp (q : ℂ →ₗ[ℝ] ℝ) : complexificationPart q x = complexificationPart q y := by
      apply Subtype.ext
      have h := congrArg (complexificationPart q) he
      change complexificationPart q (J.outerRealParabolic.incl.toLinearMap.baseChange ℂ x) =
        complexificationPart q (J.outerRealParabolic.incl.toLinearMap.baseChange ℂ y) at h
      rw [complexificationPart_baseChange, complexificationPart_baseChange] at h
      exact h
    rw [complexification_eq_parts x, complexification_eq_parts y, hp Complex.reLm, hp Complex.imLm]
  let e := f.equivRangeOfInjective hf
  let E := e.trans (LieEquiv.ofEq f.range p
    (congrArg SetLike.coe J.outerRealParabolic_complexification))
  have hE : E ((1 : ℂ) ⊗ₜ[ℝ] Y) = (⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩ : p) := by
    apply Subtype.ext
    exact LinearMap.baseChange_tmul _ _ _
  have had : LieAlgebra.ad ℂ (ℂ ⊗[ℝ] J.outerRealParabolic) ((1 : ℂ) ⊗ₜ[ℝ] Y) =
      (LieAlgebra.ad ℝ J.outerRealParabolic Y).baseChange ℂ := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c y =>
      simp [LieAlgebra.ad_apply, LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.baseChange_tmul]
    | add z w hz hw => simp only [map_add, hz, hw]
  rw [← hE, ← LieAlgebra.conj_ad_apply, LinearMap.trace_conj', had, LinearMap.trace_baseChange]
  rfl

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
