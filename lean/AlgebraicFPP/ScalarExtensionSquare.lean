import SharedGK.Modules.Basic
import AlgebraicFPP.RealCoordinateRestriction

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

open scoped ComplexConjugate
open CoordinateConjugation
variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]

/-- Scalar extension of the two factors of the coproduct. -/
def square (x : A ⊗[ℝ] A) :
    (ℂ ⊗[ℝ] A) ⊗[ℂ] (ℂ ⊗[ℝ] A) :=
  TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℝ ℂ ℝ ℂ ℂ ℂ A A
    (((1 : ℂ) ⊗ₜ[ℂ] 1) ⊗ₜ[ℝ] x)

theorem square_injective : Function.Injective (square (A := A)) := by
  intro x y h
  unfold square at h
  have e := (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℝ ℂ ℝ ℂ ℂ ℂ A A).injective h
  let l := (TensorProduct.lid ℂ ℂ).toLinearMap.restrictScalars ℝ
  apply scalar_injective (A ⊗[ℝ] A)
  have g := congrArg (l.rTensor (A ⊗[ℝ] A)) e
  rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul] at g
  simpa [l] using g

theorem comul_real (a : A) :
    Coalgebra.comul (R := ℂ) ((1 : ℂ) ⊗ₜ[ℝ] a) = square (Coalgebra.comul a) := by
  rw [TensorProduct.comul_tmul]
  rfl

theorem counit_real (a : A) :
    Coalgebra.counit (R := ℂ) ((1 : ℂ) ⊗ₜ[ℝ] a) =
      ((Coalgebra.counit (R := ℝ) a : ℝ) : ℂ) := by
  simp [TensorProduct.counit_tmul,Algebra.smul_def]

theorem square_map (f : (ℂ ⊗[ℝ] A) →ₗ[ℂ] (ℂ ⊗[ℝ] B)) (r : A →ₗ[ℝ] B)
    (h : ∀ a, (1 : ℂ) ⊗ₜ[ℝ] r a = f (1 ⊗ₜ[ℝ] a)) (x : A ⊗[ℝ] A) :
    square (TensorProduct.map r r x) = TensorProduct.map f f (square x) := by
  unfold square
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
  | tmul a b => simp only [TensorProduct.map_tmul,
      TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,h]

end InvariantDifferentials
end ABPTV
end ClassicalFPP
