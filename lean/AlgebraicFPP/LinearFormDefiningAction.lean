import SharedGK.Modules.Basic
import AlgebraicFPP.LinearCoordinatesTheorem
import AlgebraicFPP.ScalarCircleMatrixAction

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

/-- A defining representation of the algebraic pair supplies the
finite-dimensional integration required for a form of special linear
type, even if the compact group is given only by its rational action. -/
theorem theorem11_of_linear_action (H' : ClassicalLinearRealGroup G')
    (e : AlgebraicGroupLieAlgebra ℝ G' ≃ₗ⁅ℝ⁆ g)
    (P : CartanPair A g) (K : CompactRealization A)
    (hr : P.AdjointDefinedOverReal)
    (hk : ∀ x : ℂ ⊗[ℝ] A, x*x = x → x = 0 ∨ x = 1)
    (M : MatrixRealization (ℂ ⊗[ℝ] g) I)
    (ρ : Representation ℂ (Points (ℂ ⊗[ℝ] A)) (I → ℂ))
    (hρ : IsGKModule (ambient P K.linearlyReductive) ρ (ScalarCircle.columns M.φ))
    (E : CompactWeightData P) (J : PositiveCartan (ℂ ⊗[ℝ] g))
    (hE : E.HasKillingNorm) (hu : FirstLevelAssertion K.linearlyReductive E J) :
    Theorem11 G' H' := by
  obtain ⟨c,hc,_⟩ := ABPTV.rational_iff_unique_coaction.mp hρ.1
  refine theorem11_of_linear_coordinates H' e P K hr hk M c ?_ E J hE hu
  intro D
  have h := ABPTV.hasDifferential (ambient P K.linearlyReductive).group c D
  rw [hc] at h
  exact (ambient P K.linearlyReductive).group.differential_unique (hρ.2.2 D) h

end InvariantDifferentials
end ABPTV
end ClassicalFPP
