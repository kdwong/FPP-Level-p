import AlgebraicFPP.RestrictedInvariants
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerTraceForm

/-! Power traces provide invariant homogeneous polynomials in every finite-dimensional representation. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {n : ℕ}
  {W : Type*} [AddCommGroup W] [Module ℂ W] (φ : W →ₗ[ℂ] g)

theorem trace_power_mem {V : Type*} [AddCommGroup V] [Module ℂ V]
    (r : g →ₗ⁅ℂ⁆ Module.End ℂ V) (m : ℕ) :
    (fun y ↦ LinearMap.trace ℂ V ((r (φ y)) ^ m)) ∈ restrictedInvariants φ := by
  obtain ⟨f,hf,hi⟩ := exists_symmetricPower_trace_form r m
  refine ⟨m,f,?_,fun y ↦ (hf (φ y)).symm⟩
  intro X x
  obtain ⟨D,hD⟩ := exists_symmetricPower_factor_sum (LieAlgebra.ad ℂ g X) m
  have h := hi X D hD (SymmetricPower.tprod ℂ x)
  rw [hD,map_sum] at h
  exact h

end ClassicalFPP.ABPTV
