import SharedGK.Modules.Basic
import AlgebraicFPP.SpinCircleLowering

/-! Evaluation in the two opposite normalized principal series. -/

noncomputable section
open LieAlgebra Module CategoryTheory
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven.CircleBlock

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
  {V W E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E] {h e f : g} {z : ℂ}

variable (π : g →ₗ⁅ℂ⁆ End ℂ V) (L : V →ₗ[ℂ] E)

theorem lowered_source
    (hH : ∀ v : V, L (π h v) = (z + 1) • L v) (he : ∀ v : V, L (π e v) = 0)
    {s : ℂ} (hs : s = 1 ∨ s = -1) {v : V}
    (hv : π (rotation e f) v = (2*s) • v) :
    L (π (toZero h e f s) v) = (z - 1) • L v := by
  rw [toZero_left,map_sub,map_add,map_smul,map_smul,LinearMap.sub_apply,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    hv,map_sub,map_add,map_smul,map_smul,map_smul,hH,he,smul_zero,add_zero]
  rcases hs with rfl | rfl <;> module

theorem lowered_target
    (hH : ∀ v : V, L (π h v) = (z - 1) • L v) (hf : ∀ v : V, L (π f v) = 0)
    {s : ℂ} (hs : s = 1 ∨ s = -1) {v : V}
    (hv : π (rotation e f) v = (2*s) • v) :
    L (π (toZero h e f s) v) = (z + 1) • L v := by
  rw [toZero_right,map_add,map_add,map_smul,map_smul,LinearMap.add_apply,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    hv,map_add,map_add,map_smul,map_smul,map_smul,hH,hf,smul_zero,add_zero]
  rcases hs with rfl | rfl <;> module

end ClassicalFPP.SectionSeven.CircleBlock
