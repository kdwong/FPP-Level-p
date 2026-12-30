import SharedGK.Modules.Basic
import AlgebraicFPP.CompactPair
import ClassicalFPP.ProductCoordinateTangent

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open Langlands.LinearAlgebraicGroups
open ClassicalLinearRealGroup
variable {G A B : Type} [CommRing G] [HopfAlgebra ℝ G] [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B]

local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)
local notation "Gℂ" => ℂ ⊗[ℝ] G

private theorem derivation_mul (D : 𝔤₀) (a b : Gℂ) :
    D.val.toLinearMap.baseChange ℂ (a*b) = a • D.val.toLinearMap.baseChange ℂ b +
      b • D.val.toLinearMap.baseChange ℂ a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc =>
    simp only [add_mul,map_add,add_smul,smul_add,ha,hc]
    abel
  | tmul z a =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b c hb hc =>
      simp only [mul_add,map_add,add_smul,smul_add,hb,hc]
      abel
    | tmul w b =>
      simp only [smul_eq_mul,Algebra.TensorProduct.tmul_mul_tmul,LinearMap.baseChange_tmul,
        Derivation.coeFn_coe,Derivation.leibniz,TensorProduct.tmul_add]
      rw [mul_comm w z]

private def extend_derivation (D : 𝔤₀) : Derivation ℂ (Gℂ) (Gℂ) :=
  Derivation.mk' (D.val.toLinearMap.baseChange ℂ) (derivation_mul D)

private theorem extend_tmul (D : 𝔤₀) (z : ℂ) (a : G) :
    extend_derivation D (z ⊗ₜ[ℝ] a) = z ⊗ₜ[ℝ] D.val a := rfl

/-- Extension of one real left-invariant derivation. -/
def extend_real_tangent (D : 𝔤₀) : AlgebraicGroupLieAlgebra ℂ (Gℂ) :=
  ⟨extend_derivation D, by
    intro x
    change Coalgebra.comul (R := ℂ) (extend_derivation D x) =
      (extend_derivation D).toLinearMap.lTensor (Gℂ) (Coalgebra.comul (R := ℂ) x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul z a =>
      rw [extend_tmul,TensorProduct.comul_tmul,TensorProduct.comul_tmul]
      change TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℝ ℂ ℝ ℂ ℂ ℂ G G
          (((1 : ℂ) ⊗ₜ[ℂ] z) ⊗ₜ[ℝ] Coalgebra.comul (R := ℝ) (D.val a)) =
        (extend_derivation D).toLinearMap.lTensor (Gℂ)
          (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℝ ℂ ℝ ℂ ℂ ℂ G G
            (((1 : ℂ) ⊗ₜ[ℂ] z) ⊗ₜ[ℝ] Coalgebra.comul (R := ℝ) a))
      rw [D.property]
      generalize Coalgebra.comul (R := ℝ) a = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t u ht hu => simp only [TensorProduct.tmul_add,map_add,ht,hu]
      | tmul x y =>
        simp only [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
          LinearMap.lTensor_tmul]
        rfl⟩

theorem extend_real_apply (D : 𝔤₀) (z : ℂ) (a : G) :
    (extend_real_tangent D).val (z ⊗ₜ[ℝ] a) = z ⊗ₜ[ℝ] D.val a := rfl

def real_tangent_linear : (AlgebraicGroupLieAlgebra ℝ G) →ₗ[ℝ]
    AlgebraicGroupLieAlgebra ℂ (Gℂ) where
  toFun := extend_real_tangent
  map_add' D E := by
    apply Subtype.ext
    apply Derivation.ext
    intro t
    change (D.val.toLinearMap + E.val.toLinearMap).baseChange ℂ t = _
    rw [LinearMap.baseChange_add]
    rfl
  map_smul' c D := by
    apply Subtype.ext
    apply Derivation.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add t u ht hu => simp only [map_add,ht,hu]
    | tmul z a =>
      change z ⊗ₜ[ℝ] (c • D.val a) = c • (z ⊗ₜ[ℝ] D.val a)
      rw [TensorProduct.tmul_smul]

end InvariantDifferentials
end ABPTV
end ClassicalFPP
