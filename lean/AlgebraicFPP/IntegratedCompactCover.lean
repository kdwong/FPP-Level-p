import SharedGK.Modules.Basic
import AlgebraicFPP.IntegratedCoefficients
import AlgebraicFPP.RealCoverDifferential
import AlgebraicFPP.ConnectedAdjointEquality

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

variable [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] AlgebraicGroupLieAlgebra ℝ G)]
  (Q : CartanPair B (AlgebraicGroupLieAlgebra ℝ G))

/-- The linear covering argument for a fixed Cartan involution.
If the finite-dimensional Lie algebra representations integrate over
the connected compact factor of the proposed cover, the map onto the
given linear form exists and gives the required Cartan pair. -/
theorem integrated_compact_cover (hQ : IntegratesFinite Q) (e : Q.theta = P.theta)
    (K : CompactRealization A) (L : CompactRealization B)
    (ha : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (hb : ∀ x : ℂ ⊗[ℝ] B, x*x = x → x = 0 ∨ x = 1)
    (hp : P.AdjointDefinedOverReal) (hq : Q.AdjointDefinedOverReal)
    (r : G →ₐc[ℝ] A) (hr : Function.Surjective r)
    (ht : ∀ (Z : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) (a : G),
      differential a (P.inclusion Z) =
        tangentFunctional (ℂ ⊗[ℝ] A) Z (1 ⊗ₜ[ℝ] r a)) :
    ∃ p : Inflation A B, p.upstairs P = Q := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap P.injective_inclusion
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B)) :=
    FiniteDimensional.of_injective Q.inclusion.toLinearMap Q.injective_inclusion
  obtain ⟨p,hp'⟩ := inflation_of_matching K L ha hb (tangent_iso P Q e)
    (tangent_iso_real P Q e hp hq) (matching_restriction P Q hQ e r hr ht)
  refine ⟨p,eq_of_same_inclusion _ Q L hb e.symm ?_⟩
  intro D
  change P.inclusion (p.tangent D) = Q.inclusion D
  rw [hp',tangent_inclusion]

end InvariantDifferentials
end ABPTV
end ClassicalFPP
