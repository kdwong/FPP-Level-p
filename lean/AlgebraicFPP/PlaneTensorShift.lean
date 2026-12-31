import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTensorFrame

/-! Normalization on the parabolic subalgebra inside a block Levi. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

namespace ClassicalFPP.SectionSeven.ParityTensor
variable {V Y W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W] {s : End ℂ V} {t : End ℂ Y}



/-- On adjoining a residual factor the character shift belongs to the
first summand. In particular the half-density occurs only once. -/
def shiftAction (b : End ℂ V) (d : End ℂ W) (c : ℂ) : End ℂ (V ⊗[ℂ] W) :=
  b.rTensor W + d.lTensor V + c • 1

theorem shift_apply (b : End ℂ V) (d : End ℂ W) (c : ℂ) (z : V ⊗[ℂ] W) :
    shiftAction b d c z = b.rTensor W z + d.lTensor V z + c • z := rfl

theorem shift_evaluation (a : End ℂ Y) (b : End ℂ V) (d : End ℂ W)
    (c : ℂ) (e : Y →ₗ[ℂ] V) (he : ∀ v, e (a v) = b (e v) + c • e v) (z : Y ⊗[ℂ] W) :
    e.rTensor W (a.rTensor W z + d.lTensor Y z) = shiftAction b d c (e.rTensor W z) := by
  have h : (e.rTensor W).comp (a.rTensor W + d.lTensor Y) =
      (shiftAction b d c).comp (e.rTensor W) := by
    apply TensorProduct.ext'
    intro y w
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul,map_add,he,TensorProduct.add_tmul,TensorProduct.smul_tmul',
      shift_apply]
    abel
  exact LinearMap.congr_fun h z

end ClassicalFPP.SectionSeven.ParityTensor
