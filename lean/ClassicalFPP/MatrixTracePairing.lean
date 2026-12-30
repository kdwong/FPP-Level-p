import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
open Matrix
namespace ClassicalFPP
set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {l : Type*} [LieRing l] [LieAlgebra ℂ l] (L : l ≃ₗ⁅ℂ⁆ Matrix ι ι ℂ)

/-- The trace pairing on a Lie algebra in general linear coordinates. -/
def matrixTracePairing : LinearMap.BilinForm ℂ l where
  toFun X :=
    { toFun := fun Y ↦ Matrix.trace (L X * L Y)
      map_add' := fun Y Z ↦ by rw [map_add,mul_add,Matrix.trace_add]
      map_smul' := fun a Y ↦ by
        rw [map_smul,mul_smul_comm,Matrix.trace_smul]
        rfl }
  map_add' X Y := by
    apply LinearMap.ext
    intro Z
    change Matrix.trace (L (X+Y) * L Z) = Matrix.trace (L X * L Z) + Matrix.trace (L Y * L Z)
    rw [map_add,add_mul,Matrix.trace_add]
  map_smul' a X := by
    apply LinearMap.ext
    intro Z
    change Matrix.trace (L (a • X) * L Z) = a • Matrix.trace (L X * L Z)
    rw [map_smul,smul_mul_assoc,Matrix.trace_smul]

theorem matrixTracePairing_apply (X Y : l) :
    matrixTracePairing L X Y = Matrix.trace (L X * L Y) := rfl

theorem matrixTracePairing_comm (X Y : l) :
    matrixTracePairing L X Y = matrixTracePairing L Y X :=
  Matrix.trace_mul_comm _ _

theorem matrixTracePairing_nondegenerate : (matrixTracePairing L).Nondegenerate := by
  have h : (matrixTracePairing L).SeparatingLeft := by
    intro X hX
    apply L.injective
    rw [map_zero,Matrix.ext_iff_trace_mul_right]
    intro Z
    obtain ⟨Y,rfl⟩ := L.surjective Z
    rw [zero_mul,Matrix.trace_zero]
    exact hX Y
  exact ⟨h,fun Y hY ↦ h Y fun X ↦ (matrixTracePairing_comm L Y X).trans (hY X)⟩

theorem matrixTracePairing_invariant (X Y Z : l) :
    matrixTracePairing L ⁅X,Y⁆ Z = -matrixTracePairing L Y ⁅X,Z⁆ := by
  rw [matrixTracePairing_apply,matrixTracePairing_apply,L.map_lie,L.map_lie,
    Ring.lie_def,Ring.lie_def,sub_mul,mul_sub,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_mul_cycle (L X) (L Y) (L Z),Matrix.trace_mul_cycle (L Z) (L X) (L Y),
    Matrix.mul_assoc,Matrix.mul_assoc,neg_sub]

end ClassicalFPP
