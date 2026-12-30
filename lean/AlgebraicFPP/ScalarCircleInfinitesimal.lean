import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacters
import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleCenter

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle

attribute [local instance 100] LieRing.ofAssociativeRing
open UniversalEnvelopingAlgebra
local notation "U" => UniversalEnvelopingAlgebra ℂ

variable {g l : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  (p : l →ₗ⁅ℂ⁆ g) (d : l →ₗ⁅ℂ⁆ ℂ) (a : ℕ)

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (τ : l →ₗ⁅ℂ⁆ Module.End ℂ W)
  (e : V ≃ₗ[ℂ] W) (h : ∀ x v, τ x (e v) = e (σ (p x) v) + ((a : ℂ) * d x) • e v)

include h in
theorem action_envelopingProjection (u : U l) (v : V) :
    (lift ℂ τ) u (e v) = e ((lift ℂ σ) (envelopingProjection p d a u) v) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
  | ι x =>
    rw [lift_ι_apply,envelopingProjection_ι,map_add,LinearMap.add_apply,lift_ι_apply,
      AlgHom.commutes,h,map_add]
    exact congrArg (_ + ·) (map_smul e _ _).symm
  | algebraMap c =>
    rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
    exact (map_smul e c v).symm
  | add x y hx hy =>
    rw [map_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,hx,hy]
  | mul x y hx hy =>
    rw [map_mul,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,hy,hx]

include h in
/-- The infinitesimal character of the extension is the original
character composed with the projection of centers. -/
theorem infinitesimal_extension (hp : Function.Surjective p)
    {χ : Subalgebra.center ℂ (U g) →ₐ[ℂ] ℂ} (hχ : HasInfinitesimalCharacter σ χ) :
    HasInfinitesimalCharacter τ (χ.comp (centerProjection p d a hp)) := by
  intro z w
  obtain ⟨v,rfl⟩ := e.surjective w
  rw [action_envelopingProjection p d a σ τ e h]
  exact (congrArg e (hχ (centerProjection p d a hp z) v)).trans (map_smul e _ _)

end ABPTV.ScalarCircle
end ClassicalFPP
