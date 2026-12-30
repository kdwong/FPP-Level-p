import ClassicalFPP.SectionThreeAlgebraicCompactDerivatives
import ClassicalFPP.ProductCoordinateTangent

/-! Infinitesimal left translation commutes with restriction to an algebraic subgroup. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

open Langlands.LinearAlgebraicGroups RationalComodule
open scoped TensorProduct
variable {A B : Type*} [CommRing A] [CommRing B] [HopfAlgebra ℂ A] [HopfAlgebra ℂ B]

/-- The pullback of the derivative along the image of a tangent vector
is the derivative of the pullback. -/
theorem pullback_derivative (u : A →ₐc[ℂ] B) (D : AlgebraicGroupLieAlgebra ℂ B) (f : A) :
    u (compactLeftDifferential (coordinateTangentMap u D) f) =
      compactLeftDifferential D (u f) := by
  have ht (t : A ⊗[ℂ] A) :
      u (TensorProduct.lid ℂ A ((tangentFunctional A (coordinateTangentMap u D)).rTensor A t)) =
      TensorProduct.lid ℂ B ((tangentFunctional B D).rTensor B
        (TensorProduct.map u.toCoalgHom.toLinearMap u.toCoalgHom.toLinearMap t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y =>
      simp only [coordinateTangentMap_functional,LinearMap.rTensor_tmul,
        LinearMap.comp_apply,TensorProduct.map_tmul,TensorProduct.lid_tmul,map_smul]
      rfl
  have hΔ : TensorProduct.map u.toCoalgHom.toLinearMap u.toCoalgHom.toLinearMap
      (Coalgebra.comul f) = Coalgebra.comul (u f) :=
    CoalgHomClass.map_comp_comul_apply u f
  have h := ht (Coalgebra.comul f)
  rw [hΔ] at h
  exact h

end ClassicalFPP.SphericalMoments
