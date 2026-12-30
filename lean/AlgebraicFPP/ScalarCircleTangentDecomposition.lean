import SharedGK.Modules.Basic
import ClassicalFPP.ProductCoordinateTangent
import ClassicalFPP.RationalTangent
import ClassicalFPP.TangentHopfQuotient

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
open Finset
variable {K J : Type} [Group K] [Group J] (F : ComplexAffineGroup J)
  (G : ComplexAffineGroup K)

theorem tangent_sub (Y U : F.Lie) (c : ℂ) (x : F.Coord) :
    F.tangent (Y - c • U) x = F.tangent Y x - c * F.tangent U x := by
  change (Coalgebra.counit : F.Coord →ₗ[ℂ] ℂ) (Y.val x - c • U.val x) = _
  rw [map_sub,map_smul]
  rfl

/-- Suppose the subgroup is the hypersurface δ = 1. At the tangent
level every vector is a sum of a subgroup vector and a multiple of
any fixed vector U on which the differential of δ is nonzero. -/
theorem tangent_decomposition (r : F.Coord →ₐc[ℂ] G.Coord) (hr : Function.Surjective r)
    (δ : F.Coord) (hδ : F.point 1 δ = 1)
    (hker : ∀ x, r x = 0 → ∃ b, x = (δ - 1) * b)
    (U : F.Lie) (hU : F.tangent U δ ≠ 0) (Y : F.Lie) :
    ∃ (X : G.Lie) (c : ℂ), coordinateTangentMap r X = Y - c • U := by
  let c := F.tangent Y δ / F.tangent U δ
  let W := Y - c • U
  have hW : F.tangent W δ = 0 := by
    unfold W c
    rw [tangent_sub,div_mul_cancel₀ _ hU,sub_self]
  have h1 : F.tangent W 1 = 0 := by
    change (Coalgebra.counit : F.Coord →ₗ[ℂ] ℂ) (W.val 1) = 0
    rw [Derivation.map_one_eq_zero,map_zero]
  have he : (Coalgebra.counit : F.Coord →ₗ[ℂ] ℂ) (δ - 1) = 0 := by
    change Bialgebra.counitAlgHom ℂ F.Coord (δ - 1) = 0
    rw [← F.point_one,map_sub,hδ,map_one,sub_self]
  have hk : LinearMap.ker r.toCoalgHom.toLinearMap ≤
      LinearMap.ker (tangentFunctional F.Coord W) := by
    intro x hx
    obtain ⟨b,rfl⟩ := hker x (LinearMap.mem_ker.mp hx)
    rw [LinearMap.mem_ker,tangentFunctional_mul,he,zero_mul,add_zero]
    change F.tangent W (δ - 1) * _ = 0
    rw [map_sub,hW,h1,sub_zero,zero_mul]
  obtain ⟨X,hX⟩ := exists_tangentFunctional_descend r hr W hk
  exact ⟨X,c,tangentFunctional_injective ((coordinateTangentMap_functional r X).trans hX)⟩

end ABPTV.ScalarCircle
end ClassicalFPP
