import SharedGK.Modules.Basic
import AlgebraicFPP.ComplexTangentMorphism
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open Langlands.LinearAlgebraicGroups
open ClassicalLinearRealGroup
variable {G A B : Type} [CommRing G] [HopfAlgebra ℝ G] [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B]

local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)
local notation "Gℂ" => ℂ ⊗[ℝ] G

variable [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  [LieAlgebra.IsSemisimple ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  (P : CartanPair A (AlgebraicGroupLieAlgebra ℝ G))

/-- The compatibility required on real functions identifies the
complexified inclusion on all tangent vectors. -/
theorem tangent_restriction (r : G →ₐc[ℝ] A)
    (hr : ∀ (Z : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) (a : G),
      differential a (P.inclusion Z) =
        tangentFunctional (ℂ ⊗[ℝ] A) Z (1 ⊗ₜ[ℝ] r a))
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :
    coordinateTangentMap (A := ℂ ⊗[ℝ] G) (B := ℂ ⊗[ℝ] A)
        (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) r) D =
      complex_tangent (P.inclusion D) := by
  apply tangentFunctional_injective
  rw [coordinateTangentMap_functional]
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul z a =>
    rw [show z ⊗ₜ[ℝ] a = z • ((1 : ℂ) ⊗ₜ[ℝ] a) by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],map_smul,map_smul,
      complex_tangent_evaluation,hr]
    rfl

theorem restriction_surjective (r : G →ₐc[ℝ] A) (hr : Function.Surjective r) :
    Function.Surjective (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) r) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | tmul z a =>
    obtain ⟨b,rfl⟩ := hr a
    exact ⟨z ⊗ₜ[ℝ] b,rfl⟩

end InvariantDifferentials
end ABPTV
end ClassicalFPP
