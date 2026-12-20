import ClassicalFPP.SectionFourFilteredDeterminant
import ClassicalFPP.RationalPointSeparation

/-! Determinants and traces for two rational complementary subspaces. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped Classical TensorProduct
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable {B U W V : Type*} [CommRing B] [Bialgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (dU : TauCeti.Comodule ℂ B U) (dW : TauCeti.Comodule ℂ B W)
  (dV : TauCeti.Comodule ℂ B V) (E : (U × W) ≃ₗ[ℂ] V)
  (hU : ((E.toLinearMap.comp (LinearMap.inl ℂ U W)).rTensor B).comp dU.coact =
    dV.coact.comp (E.toLinearMap.comp (LinearMap.inl ℂ U W)))
  (hW : ((E.toLinearMap.comp (LinearMap.inr ℂ U W)).rTensor B).comp dW.coact =
    dV.coact.comp (E.toLinearMap.comp (LinearMap.inr ℂ U W)))

include E hU hW

/-- Every linear component of a rational direct sum has the product
of the two determinants and the sum of the two traces. -/
theorem rational_sum_component_determinant_trace (t : B →ₗ[ℂ] ℂ) :
    ((LinearMap.tensorComponent t).comp dV.coact).det =
      ((LinearMap.tensorComponent t).comp dU.coact).det *
        ((LinearMap.tensorComponent t).comp dW.coact).det ∧
    LinearMap.trace ℂ V ((LinearMap.tensorComponent t).comp dV.coact) =
      LinearMap.trace ℂ U ((LinearMap.tensorComponent t).comp dU.coact) +
        LinearMap.trace ℂ W ((LinearMap.tensorComponent t).comp dW.coact) := by
  have hu (u : U) : LinearMap.tensorComponent t (dV.coact (E (u, 0))) =
      E (LinearMap.tensorComponent t (dU.coact u), 0) := by
    have hh := LinearMap.congr_fun hU u
    change _ = dV.coact (E (u, 0)) at hh
    rw [← hh]
    change LinearMap.tensorComponent t (TensorProduct.map
      (E.toLinearMap.comp (LinearMap.inl ℂ U W)) LinearMap.id (dU.coact u)) = _
    exact (LinearMap.tensorComponent_map t (E.toLinearMap.comp (LinearMap.inl ℂ U W))
      LinearMap.id (dU.coact u)).trans rfl
  have hw (w : W) : LinearMap.tensorComponent t (dV.coact (E (0, w))) =
      E (0, LinearMap.tensorComponent t (dW.coact w)) := by
    have hh := LinearMap.congr_fun hW w
    change _ = dV.coact (E (0, w)) at hh
    rw [← hh]
    change LinearMap.tensorComponent t (TensorProduct.map
      (E.toLinearMap.comp (LinearMap.inr ℂ U W)) LinearMap.id (dW.coact w)) = _
    exact (LinearMap.tensorComponent_map t (E.toLinearMap.comp (LinearMap.inr ℂ U W))
      LinearMap.id (dW.coact w)).trans rfl
  exact filtered_determinant_trace E _ _ _ hu
    (fun w ↦ by
      change (E.symm (LinearMap.tensorComponent t (dV.coact (E (0, w))))).2 = _
      rw [hw, E.symm_apply_apply]
      rfl)

/-- The determinant coefficients multiply for two actual rational
complementary subspaces, with their original coactions. -/
theorem rational_sum_determinant_coefficient (hB : AlgebraicPointsSeparate B) :
    (letI := dV; (coefficientMatrix (C := B) (Module.finBasis ℂ V)).det) =
      (letI := dU; (coefficientMatrix (C := B) (Module.finBasis ℂ U)).det) *
        (letI := dW; (coefficientMatrix (C := B) (Module.finBasis ℂ W)).det) := by
  apply hB
  intro p
  rw [map_mul]
  have hh := (rational_sum_component_determinant_trace dU dW dV E hU hW p.toLinearMap).1
  change (atPoint p dV).det = (atPoint p dU).det * (atPoint p dW).det at hh
  rw [det_atPoint p dV, det_atPoint p dU, det_atPoint p dW] at hh
  exact hh

end ClassicalFPP.SectionFour
