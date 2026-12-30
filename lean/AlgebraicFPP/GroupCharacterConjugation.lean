import AlgebraicFPP.PairEquations
import ClassicalFPP.ComplexPointHom

/-! Conjugation fixes the differential of any algebraic character. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open WithConv RationalComodule Langlands.LinearAlgebraicGroups
open scoped TensorProduct RingTheory.LinearMap
variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]

theorem tangent_groupLike_conjugate (u : GroupLike ℂ A)
    (p : WithConv (A →ₐ[ℂ] ℂ)) (D : AlgebraicGroupLieAlgebra ℂ A) :
    tangentFunctional A (conjugateTangent p D) (u : A) = tangentFunctional A D (u : A) := by
  have hp : p.ofConv (u : A) * (p⁻¹).ofConv (u : A) = 1 := by
    change ((evaluateGroupLike u p : ℂˣ) : ℂ) * ((evaluateGroupLike u p⁻¹ : ℂˣ) : ℂ) = 1
    rw [← Units.val_mul,← map_mul,mul_inv_cancel,map_one,Units.val_one]
  have hm (f g : WithConv (A →ₗ[ℂ] ℂ)) :
      (f*g).ofConv (u:A) = f.ofConv (u:A) * g.ofConv (u:A) := by
    rw [LinearMap.convMul_apply,u.isGroupLikeElem_val.comul_eq_tmul_self]
    rfl
  have h := congrArg (fun f : WithConv (A →ₗ[ℂ] ℂ) ↦ f.ofConv (u:A))
    (tangentFunctional_conjugateTangent p D)
  dsimp only at h
  rw [hm,hm] at h
  refine h.trans ?_
  change p.ofConv (u:A) * tangentFunctional A D (u:A) * (p⁻¹).ofConv (u:A) = _
  rw [mul_right_comm,hp,one_mul]

end ClassicalFPP.ABPTV
