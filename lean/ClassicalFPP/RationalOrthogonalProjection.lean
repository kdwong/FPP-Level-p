import ClassicalFPP.DualTensorExt
import Mathlib.RingTheory.Flat.Tensor

/-! Rational invariance of a projection determined by invariant functionals. -/

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

variable {V a B : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup a] [Module ℂ a] [FiniteDimensional ℂ a]
  [Ring B] [Algebra ℂ B] [Module.Flat ℂ B]

/-- If a projection is detected by an injective family of invariant
functionals, then the projection is itself rationally invariant. -/
theorem projection_rational_of_invariant_pairings
    (π : V →ₗ[ℂ] a) (K : a →ₗ[ℂ] Module.Dual ℂ a)
    (hK : Function.Injective K)
    (c : V →ₗ[ℂ] V ⊗[ℂ] B)
    (f : a → V →ₗ[ℂ] ℂ)
    (horth : ∀ Y : a,
      ((Module.Dual.eval ℂ a Y).comp K).comp π = f Y)
    (hcov : ∀ (Y : a) (X : V),
      (f Y).rTensor B (c X) = f Y X ⊗ₜ[ℂ] (1 : B))
    (X : V) :
    π.rTensor B (c X) = π X ⊗ₜ[ℂ] (1 : B) := by
  apply (Module.Flat.rTensor_preserves_injective_linearMap K hK)
  refine dualTensor_ext (V := a) (B := B) _ _ ?_
  intro Y
  let eY := Module.Dual.eval ℂ a Y
  rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
  rw [horth Y, hcov Y X]
  rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
  rw [← LinearMap.congr_fun (horth Y) X]
  rfl

end ClassicalFPP
