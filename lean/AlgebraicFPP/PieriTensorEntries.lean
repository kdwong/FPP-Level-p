import AlgebraicFPP.PieriCoefficient
import AlgebraicFPP.TwoRowContraction

/-! Matrix coefficients of the tensor with the adjoint representation. -/
noncomputable section
open Finset
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryPieri

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
variable {I : Type} [Fintype I] [DecidableEq I]
  (b : I → I → (W →ₗ[ℂ] V)) (g : PositiveForm V)
local notation "EndV" => Module.End ℂ V
local notation "EndW" => Module.End ℂ W
open scoped TensorProduct
open Matrix LieAlgebra BilinearCoefficient
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "L" => Matrix I I ℂ

def entry (u v : I) : Module.Dual ℂ L where
  toFun A := A u v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def component (u v : I) : V ⊗[ℂ] L →ₗ[ℂ] V :=
  (HighestGrade.contract (entry u v)).comp (TensorProduct.comm ℂ V (L)).toLinearMap

@[simp] theorem component_tmul (u v : I) (x : V) (A : L) :
    component u v (x ⊗ₜ[ℂ] A) = A u v • x := rfl

theorem component_dual (φ : Module.Dual ℂ V) (u v : I) (z : V ⊗[ℂ] L) :
    φ (component u v z) = HighestGrade.contract φ z u v := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x A =>
    rw [component_tmul,HighestGrade.contract_tmul,map_smul,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_comm]
  | add a b ha hb => rw [map_add,map_add,map_add,Matrix.add_apply,ha,hb]

theorem component_unit (M : EndV) (i j u v : I) (z : V ⊗[ℂ] L) :
    component u v (tensorAction M (LieAlgebra.ad ℂ (L) (single i j 1)) z) =
      M (component u v z) + (if u = i then component j v z else 0) -
        (if v = j then component u i z else 0) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add,ha,hb]
    split_ifs <;> abel
  | tmul x A =>
    rw [tensorAction_tmul,map_add,component_tmul,component_tmul,component_tmul,map_smul]
    change A u v • M x + ((⁅single i j (1 : ℂ),A⁆ : L) u v) • x = _
    rw [Ring.lie_def,Matrix.sub_apply]
    by_cases hu : u = i <;> by_cases hv : v = j <;>
      simp [hu,hv,component_tmul,sub_smul] <;> abel

theorem of_tensor (z : W →ₗ[ℂ] V ⊗[ℂ] L) (M : EndV) (N : EndW) (i j : I)
    (h : ∀ y, z (N y) = tensorAction M (LieAlgebra.ad ℂ (L) (single i j 1)) (z y)) :
    Coefficient (fun u v ↦ (component u v).comp z) M N i j := by
  intro u v y
  simp only [LinearMap.comp_apply,h,component_unit]

end UnitaryPieri

end ClassicalFPP
