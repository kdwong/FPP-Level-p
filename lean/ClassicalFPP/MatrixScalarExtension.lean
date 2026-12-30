import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.Data.Complex.Basic

/-! Scalar extension of linear matrix-valued maps and constant changes
of frame. -/

noncomputable section

open Matrix
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP

variable {V W B I : Type*} [CommRing B] [Algebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Scalar extension of a matrix-valued linear map, expressed on the
right scalar factor. -/
def matrixScalarExtension (f : V →ₗ[ℂ] Matrix I I ℂ) :
    V ⊗[ℂ] B →ₗ[ℂ] Matrix I I B :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    (TensorProduct.lid ℂ B).toLinearMap.comp
      (TensorProduct.map ((LinearMap.proj j).comp ((LinearMap.proj i).comp f)) LinearMap.id)

theorem matrixScalarExtension_tmul (f : V →ₗ[ℂ] Matrix I I ℂ) (v : V) (b : B) :
    matrixScalarExtension f (v ⊗ₜ[ℂ] b) = b • (f v).map (algebraMap ℂ B) := by
  ext i j
  change TensorProduct.lid ℂ B ((f v i j) ⊗ₜ[ℂ] b) = b * algebraMap ℂ B (f v i j)
  simp only [TensorProduct.lid_tmul, Algebra.smul_def, mul_comm]

theorem matrixScalarExtension_natural
    (f : V →ₗ[ℂ] Matrix I I ℂ) (h : W →ₗ[ℂ] V) :
    (matrixScalarExtension f).comp (h.rTensor B) = matrixScalarExtension (f.comp h) := by
  apply TensorProduct.ext'
  intro v b
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, matrixScalarExtension_tmul]

/-- Constant changes of frame commute with scalar extension. -/
theorem matrixScalarExtension_constant_mul [Fintype I]
    (f h : V →ₗ[ℂ] Matrix I I ℂ) (C D : Matrix I I ℂ)
    (hh : ∀ v, h v = C * f v * D) (t : V ⊗[ℂ] B) :
    matrixScalarExtension h t = C.map (algebraMap ℂ B) *
      matrixScalarExtension f t * D.map (algebraMap ℂ B) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu =>
      simp only [map_add, ht, hu, Matrix.mul_add, Matrix.add_mul]
  | tmul v b =>
      rw [matrixScalarExtension_tmul, matrixScalarExtension_tmul, hh,
        Matrix.map_mul, Matrix.map_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul]

end ClassicalFPP
