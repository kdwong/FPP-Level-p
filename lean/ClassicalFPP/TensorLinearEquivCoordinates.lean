import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Data.Complex.Basic

/-! Coordinates after scalar extension of a finite-dimensional vector
space with a specified coordinate equivalence. -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP

variable {V B I : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup B] [Module ℂ B] [Fintype I] [DecidableEq I]

def tensorLinearEquivCoordinates (e : V ≃ₗ[ℂ] (I → ℂ)) :
    V ⊗[ℂ] B ≃ₗ[ℂ] (I → B) :=
  (e.rTensor B).trans ((TensorProduct.comm ℂ (I → ℂ) B).trans
    (TensorProduct.piScalarRight ℂ ℂ B I))

theorem tensorLinearEquivCoordinates_tmul
    (e : V ≃ₗ[ℂ] (I → ℂ)) (v : V) (b : B) (i : I) :
    tensorLinearEquivCoordinates e (v ⊗ₜ[ℂ] b) i = e v i • b := by
  simp only [tensorLinearEquivCoordinates, LinearEquiv.trans_apply,
    LinearEquiv.rTensor_tmul, TensorProduct.comm_tmul,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]

theorem tensorLinearEquivCoordinates_component
    (e : V ≃ₗ[ℂ] (I → ℂ)) (t : V ⊗[ℂ] B) (i : I) :
    tensorLinearEquivCoordinates e t i =
      TensorProduct.lid ℂ B
        (((LinearMap.proj i).comp e.toLinearMap).rTensor B t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [map_add, Pi.add_apply, ht, hu]
  | tmul v b =>
      rw [tensorLinearEquivCoordinates_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
      rfl

end ClassicalFPP
