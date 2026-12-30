import SharedGK.Modules.Basic
import AlgebraicFPP.AmbientFiniteAction
import AlgebraicFPP.AmbientTangentRestriction
import AlgebraicFPP.ParallelCartanPairs
import AlgebraicFPP.CompactIntegration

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

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The coordinate restriction of the given linear group supplies all
the matching functions from finite-dimensional representations of its
complexified Lie algebra. -/
theorem matching_restriction (Q : CartanPair B (AlgebraicGroupLieAlgebra ℝ G))
    (hQ : IntegratesFinite Q) (e : Q.theta = P.theta)
    (r : G →ₐc[ℝ] A) (hr : Function.Surjective r)
    (ht : ∀ (Z : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) (a : G),
      differential a (P.inclusion Z) =
        tangentFunctional (ℂ ⊗[ℝ] A) Z (1 ⊗ₜ[ℝ] r a)) :
    ∀ a : ℂ ⊗[ℝ] A, ∃ b, Matches (tangent_iso P Q e) a b := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B)) :=
    FiniteDimensional.of_injective Q.inclusion.toLinearMap Q.injective_inclusion
  apply matching_of_finite _ (restriction_surjective r hr)
  intro V _ _ _ c
  let d := (lieAction (B := ℂ ⊗[ℝ] G) V).comp complex_tangent
  obtain ⟨t,ht'⟩ := hQ V d
  refine ⟨t,fun D ↦ ?_⟩
  rw [tangent_restriction P r ht,tangent_inclusion]
  exact ht' D

end InvariantDifferentials
end ABPTV
end ClassicalFPP
