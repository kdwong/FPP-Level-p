import ClassicalFPP.TensorRepresentationInterchange
import ClassicalFPP.SectionSevenDetection

/-! Contraction of the moving noncompact direction with the two
compact rows. The separate spinors are representations of the
covering product. Only the paired tensor descends. -/

noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionSeven

variable {H K A M E F X Y U V : Type} [Group H] [Group K]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- A noncompact projection and the two compact row maps, on
the covering product of the compact group. -/
structure Contraction (p : H →* K) (α : Representation ℂ K A) (μ : Representation ℂ K M)
    (σ : Representation ℂ K (U ⊗[ℂ] V)) (E F X Y : Type)
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] where
  surjective : Function.Surjective p
  left : Representation ℂ H E
  right : Representation ℂ H F
  first : Representation ℂ H X
  second : Representation ℂ H Y
  firstTarget : Representation ℂ H U
  secondTarget : Representation ℂ H V
  projection : IntertwiningMap (α.comp p) (left.tprod right)
  rows : Representation.Equiv (μ.comp p) (first.tprod second)
  contract : (left.tprod first).IntertwiningMap firstTarget
  contract' : (right.tprod second).IntertwiningMap secondTarget
  target : σ.comp p = firstTarget.tprod secondTarget

namespace Contraction

variable {p : H →* K} {α : Representation ℂ K A} {μ : Representation ℂ K M}
    {σ : Representation ℂ K (U ⊗[ℂ] V)} (D : Contraction p α μ σ E F X Y)

def combine : (E ⊗[ℂ] F) ⊗[ℂ] (X ⊗[ℂ] Y) →ₗ[ℂ] U ⊗[ℂ] V :=
  (TensorProduct.map D.contract.toLinearMap D.contract'.toLinearMap).comp
    (TensorProduct.tensorTensorTensorComm ℂ E F X Y).toLinearMap

theorem combine_apply (a : E) (b : F) (x : X) (y : Y) :
    D.combine ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y)) =
      D.contract (a ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] D.contract' (b ⊗ₜ[ℂ] y) := by
  simp only [combine, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul]
  rfl

/-- Descent to the diagonal spin quotient. -/
def intertwiner : (α.tprod μ).IntertwiningMap σ := by
  let T := (D.contract.tensor D.contract').comp
    ((tensorRepresentationInterchange D.left D.right D.first D.second).toIntertwiningMap.comp
      (D.projection.tensor D.rows.toIntertwiningMap))
  refine ⟨T.toLinearMap, fun k ↦ ?_⟩
  obtain ⟨h, rfl⟩ := D.surjective k
  have he := T.isIntertwining' h
  exact he.trans (congrArg (fun Z : End ℂ (U ⊗[ℂ] V) ↦ Z.comp T.toLinearMap)
    (DFunLike.congr_fun D.target h).symm)

theorem apply (a : A) (w : M) :
    D.intertwiner (a ⊗ₜ[ℂ] w) = D.combine (D.projection a ⊗ₜ[ℂ] D.rows w) := rfl

end Contraction
end ClassicalFPP.SectionSeven
