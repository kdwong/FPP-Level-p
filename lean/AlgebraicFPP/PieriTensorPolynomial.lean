import AlgebraicFPP.PieriTensorAction
import AlgebraicFPP.TwoRowContraction

/-! A compact tensor map obtained by replacing each matrix unit by a covariant entry. -/
noncomputable section
open Finset TensorProduct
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
open BilinearCoefficient

def coefficientTensor (p : I → I → X) : W →ₗ[ℂ] V ⊗[ℂ] X :=
  ∑ i, ∑ j, ((TensorProduct.mk ℂ V X).flip (p i j)).comp (b i j)

theorem coefficientTensor_apply (p : I → I → X) (y : W) :
    coefficientTensor b p y = ∑ i, ∑ j, b i j y ⊗ₜ[ℂ] p i j := by
  simp only [coefficientTensor,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.flip_apply,TensorProduct.mk_apply]

theorem Coefficient.tensor {b : I → I → W →ₗ[ℂ] V}
    {M : EndV} {N : EndW} {a d : I} (h : Coefficient b M N a d)
    {p : I → I → X} {T : Module.End ℂ X}
    (he : ∀ u v, T (p u v) =
      (if d = u then p a v else 0) - (if a = v then p u d else 0)) (y : W) :
    coefficientTensor b p (N y) = tensorAction M T (coefficientTensor b p y) := by
  have hs (q : Prop) [Decidable q] (f : I → V ⊗[ℂ] X) :
      (∑ i, if q then f i else 0) = if q then ∑ i, f i else 0 := by
    by_cases hq : q <;> simp [hq]
  simp only [hs,coefficientTensor_apply,h _ _ y,map_sum,tensorAction_tmul,he,
    TensorProduct.sub_tmul,TensorProduct.add_tmul,TensorProduct.tmul_sub,
    ite_tmul,tmul_ite,TensorProduct.zero_tmul,TensorProduct.tmul_zero,
    sum_sub_distrib,sum_add_distrib,sum_ite_eq,sum_ite_eq',mem_univ,if_true]
  abel

end UnitaryPieri

end ClassicalFPP
