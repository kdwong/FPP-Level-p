import SharedGK.Modules.Basic
import AlgebraicFPP.FirstLevelRealForm
import AlgebraicFPP.SpecialLinearIntegration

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

open LieAlgebra ClassicalLinearRealGroup
variable {G A B : Type} [CommRing G] [HopfAlgebra ℝ G] [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G

open Langlands.LinearAlgebraicGroups TauCeti.Comodule
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "𝔤" => ℂ ⊗[ℝ] (AlgebraicGroupLieAlgebra ℝ G)

open SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing
variable {G' : Type} [CommRing G'] [HopfAlgebra ℝ G']
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G')]

variable {g : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

/-- It suffices to integrate the defining columns of a special linear
real form. The remaining finite-dimensional representations, the change
of Cartan involution and the central covering are then automatic. -/
theorem theorem11_of_linear_coordinates (H' : ClassicalLinearRealGroup G')
    (e : AlgebraicGroupLieAlgebra ℝ G' ≃ₗ⁅ℝ⁆ g)
    (P : CartanPair A g) (K : CompactRealization A)
    (hr : P.AdjointDefinedOverReal)
    (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (M : MatrixRealization (ℂ ⊗[ℝ] g) I)
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (I → ℂ))
    (hd : letI := c
          ∀ D, (M.φ (P.inclusion D)).toLin' = lieAction (I → ℂ) D)
    (E : CompactWeightData P) (J : PositiveCartan (ℂ ⊗[ℝ] g))
    (hE : E.HasKillingNorm) (hu : FirstLevelAssertion K.linearlyReductive E J) :
    Theorem11 G' H' :=
  theorem11_of_real_lie_equivalence (H := H') e P K hr hk
    (integratesFinite_typeA P K hk LieEquiv.refl M c hd) E J hE hu

end InvariantDifferentials
end ABPTV
end ClassicalFPP
