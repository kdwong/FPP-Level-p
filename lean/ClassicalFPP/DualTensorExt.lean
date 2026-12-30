import SharedGK.Modules.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Contraction

/-! Linear functionals separate finite-dimensional tensor products. -/

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

variable {V B : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [AddCommGroup B] [Module ℂ B]

/-- Two tensors with a finite-dimensional dual factor agree if their
contractions against every vector agree. -/
theorem dualTensor_ext
    (u v : Module.Dual ℂ V ⊗[ℂ] B)
    (h : ∀ Y : V,
      ((Module.Dual.eval ℂ V Y).rTensor B) u =
        ((Module.Dual.eval ℂ V Y).rTensor B) v) : u = v := by
  let E := dualTensorHomEquiv ℂ V B
  have heval (Y : V) (z : Module.Dual ℂ V ⊗[ℂ] B) :
      (TensorProduct.lid ℂ B)
          ((Module.Dual.eval ℂ V Y).rTensor B z) = E z Y := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul f b =>
      simp only [LinearMap.rTensor_tmul]
      rfl
  apply E.injective
  apply LinearMap.ext
  intro Y
  rw [← heval Y u, ← heval Y v, h Y]

end ClassicalFPP
