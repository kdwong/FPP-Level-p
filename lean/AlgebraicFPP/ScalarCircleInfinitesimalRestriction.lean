import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleCenterRestriction
import AlgebraicFPP.ScalarCircleInfinitesimal

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle.Splitting
open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "U" => UniversalEnvelopingAlgebra ℂ
variable {g l : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {p : l →ₗ⁅ℂ⁆ g} {d : l →ₗ⁅ℂ⁆ ℂ} {Z : l} (S : Splitting p d Z)

/-- The enveloping action of the determinant-one Lie subalgebra
is the composite with the inclusion of enveloping algebras. -/
theorem lift_inclusion {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : l →ₗ⁅ℂ⁆ Module.End ℂ V) (u : U g) :
    lift ℂ (τ.comp S.inclusion) u = lift ℂ τ (S.envelopingInclusion u) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι x => rw [S.envelopingInclusion_ι,lift_ι_apply,lift_ι_apply]; rfl
  | algebraMap c => rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | mul x y hx hy => rw [map_mul,map_mul,map_mul,hx,hy]

/-- On restriction, the infinitesimal character returns to the
original character, with no regularity requirement. -/
theorem restrict_infinitesimal {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : l →ₗ⁅ℂ⁆ Module.End ℂ V) (a : ℕ)
    (χ : Subalgebra.center ℂ (U g) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter τ (χ.comp (centerProjection p d a S.onto))) :
    HasInfinitesimalCharacter (τ.comp S.inclusion) χ := by
  intro z v
  rw [S.lift_inclusion]
  have h := hχ (S.centerInclusion z) v
  rw [AlgHom.comp_apply,S.center_left_inverse] at h
  exact h

end ABPTV.ScalarCircle.Splitting
end ClassicalFPP
