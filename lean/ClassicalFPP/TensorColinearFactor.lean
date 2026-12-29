import SharedGK.Modules.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Data.Complex.Basic

/-! Descent of a tensor covariance identity through an injective map. -/

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

variable {V W U B : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup B] [Module ℂ B] [Module.Flat ℂ B]

theorem rTensor_colinear_of_injective_factor
    (e : W →ₗ[ℂ] U) (he : Function.Injective e)
    (f : V →ₗ[ℂ] W) (j : V →ₗ[ℂ] U)
    (dV : V →ₗ[ℂ] V ⊗[ℂ] B) (dW : W →ₗ[ℂ] W ⊗[ℂ] B)
    (dU : U →ₗ[ℂ] U ⊗[ℂ] B)
    (hf : e.comp f = j)
    (hW : (e.rTensor B).comp dW = dU.comp e)
    (hV : (j.rTensor B).comp dV = dU.comp j) :
    (f.rTensor B).comp dV = dW.comp f := by
  apply LinearMap.ext
  intro v
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := B) e he
  change e.rTensor B (f.rTensor B (dV v)) = e.rTensor B (dW (f v))
  rw [← LinearMap.rTensor_comp_apply, hf]
  exact (LinearMap.congr_fun hV v).trans
    ((congrArg (fun k : V →ₗ[ℂ] U ↦ dU (k v)) hf.symm).trans
      (LinearMap.congr_fun hW (f v)).symm)

end ClassicalFPP
