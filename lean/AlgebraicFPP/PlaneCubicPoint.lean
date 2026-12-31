import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRotationGeneration
import ClassicalFPP.SemisimpleBlockSpecialization
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! An algebraic group with a faithful differential contains the rotations detected in that differential. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 520000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading.PlaneRotation
open RationalComodule Matrix WithConv
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem span_cubic (D : End ℂ V) (h : ∀ v, D (D (D v)) = D v) :
    (⨆ a : ℂ, D.eigenspace a) = ⊤ := by
  apply top_unique
  intro x _
  let S := ⨆ a : ℂ, D.eigenspace a
  have he (v : V) (a : ℂ) (hv : D v = a • v) : v ∈ S :=
    (le_iSup (fun z ↦ D.eigenspace z) a) (End.mem_eigenspace_iff.mpr hv)
  have h₀ := he (x - D (D x)) 0 (by rw [map_sub,h,sub_self,zero_smul])
  have h₁ := he (D (D x) + D x) 1 (by rw [map_add,h,one_smul,add_comm])
  have h₂ := he (D (D x) - D x) (-1) (by rw [map_sub,h,neg_one_smul,neg_sub])
  exact (show x - D (D x) + (1/2:ℂ) • (D (D x) + D x + (D (D x) - D x)) = x by
    module) ▸ S.add_mem h₀ (S.smul_mem _ (S.add_mem h₁ h₂))

theorem cubic_value (D L : End ℂ V) (h : ∀ v, D (D (D v)) = D v)
    (a b : ℂ) (hr : a^2 + b^2 = 1)
    (he : ∀ t : ℂ, ∀ v, D v = t • v → L v = Complex.exp (Complex.log (a - Complex.I*b) * t) • v)
    (x : V) : L x = x + (-Complex.I*b) • D x + (a-1) • D (D x) := by
  have hm : (a - Complex.I*b)*(a + Complex.I*b) = 1 := by
    linear_combination hr - b^2 * Complex.I_sq
  have hz := left_ne_zero_of_mul_eq_one hm
  have h₀ := he 0 (x - D (D x)) (by rw [map_sub,h,sub_self,zero_smul])
  have h₁ := he 1 (D (D x) + D x) (by rw [map_add,h,one_smul,add_comm])
  have h₂ := he (-1) (D (D x) - D x) (by rw [map_sub,h,neg_one_smul,neg_sub])
  rw [map_sub,mul_zero,Complex.exp_zero,one_smul] at h₀
  rw [map_add,mul_one,Complex.exp_log hz] at h₁
  rw [map_sub,mul_neg_one,Complex.exp_neg,Complex.exp_log hz,inv_eq_of_mul_eq_one_right hm] at h₂
  linear_combination (norm := module) h₀ + (1/2:ℂ) • h₁ + (1/2:ℂ) • h₂

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A] [TauCeti.Comodule ℂ A V]

theorem cubic_point (hi : Function.Injective (lieAction (B := A) V))
    (D : AlgebraicGroupLieAlgebra ℂ A) (F : End ℂ V)
    (hF : lieAction V D = F) (h : ∀ v, F (F (F v)) = F v)
    (a b : ℂ) (hr : a^2 + b^2 = 1) :
    ∃ p : A →ₐ[ℂ] ℂ, ∀ x : V, atPoint p inferInstance x =
      x + (-Complex.I*b) • F x + (a-1) • F (F x) := by
  have hD := regular_eigenspaces_span_of_detecting_representation D hi (by rw [hF]; exact span_cubic F h)
  refine ⟨semisimpleTangentExponential D hD (Complex.log (a - Complex.I*b)),
    cubic_value F _ h a b hr ?_⟩
  intro t v hv
  exact atPoint_semisimpleTangentExponential D hD _ _ (by rw [hF]; exact hv)

#print axioms cubic_point
end ClassicalFPP.OrdinaryGrading.PlaneRotation
