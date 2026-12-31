import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRowsOnFibre
import AlgebraicFPP.RealPlaneTensorPoints

/-! Coefficients of a tensor product in a specified basis of its first factor. -/
noncomputable section
open Module Representation ClassicalFPP.SpinClifford
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

namespace PlaneTensor
variable {V W I : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (e : Basis I ℂ V)

def expand (W : Type) [AddCommGroup W] [Module ℂ W] :
    V ⊗[ℂ] W ≃ₗ[ℂ] (I →₀ W) :=
  (e.repr.rTensor W).trans (TensorProduct.finsuppScalarLeft ℂ W I)

def entry (u : I) : V ⊗[ℂ] W →ₗ[ℂ] W :=
  (Finsupp.lapply u).comp (expand e W).toLinearMap

theorem entry_pure (u : I) (v : V) (w : W) :
    entry e u (v ⊗ₜ[ℂ] w) = e.coord u v • w := by
  have hb : (entry e u).comp ((TensorProduct.mk ℂ V W).flip w) =
      (e.coord u).smulRight w := by
    apply e.ext
    intro i
    simp [entry,expand,LinearEquiv.rTensor_tmul,TensorProduct.finsuppScalarLeft_apply_tmul,
      Finsupp.single_apply,Basis.coord_apply]
  exact LinearMap.congr_fun hb v

theorem ext {z : V ⊗[ℂ] W} (h : ∀ u, entry e u z = 0) : z = 0 := by
  apply (expand e W).injective
  rw [map_zero]
  exact Finsupp.ext h

theorem entry_left (f : End ℂ V) (u v : I) (a : ℂ)
    (hf : ∀ i, e.coord u (f (e i)) = a * e.coord v (e i)) (z : V ⊗[ℂ] W) :
    entry e u (f.rTensor W z) = a • entry e v z := by
  have hc : (e.coord u).comp f = a • e.coord v := e.ext fun i ↦ hf i
  have he : (entry e u).comp (f.rTensor W) = a • entry e v := by
    apply TensorProduct.ext'
    intro x w
    rw [LinearMap.comp_apply,LinearMap.rTensor_tmul,entry_pure,LinearMap.smul_apply,entry_pure,
      ← LinearMap.comp_apply,hc,LinearMap.smul_apply,smul_eq_mul,mul_smul]
  exact LinearMap.congr_fun he z

theorem entry_right (f : End ℂ W) (u : I) (z : V ⊗[ℂ] W) :
    entry e u (f.lTensor V z) = f (entry e u z) := by
  have he : (entry e u).comp (f.lTensor V) = f.comp (entry e u) := by
    apply TensorProduct.ext'
    intro x w
    rw [LinearMap.comp_apply,LinearMap.lTensor_tmul,entry_pure,LinearMap.comp_apply,entry_pure,
      map_smul]
  exact LinearMap.congr_fun he z

#print axioms entry_left
#print axioms entry_right
end PlaneTensor
end ClassicalFPP.SectionSeven
