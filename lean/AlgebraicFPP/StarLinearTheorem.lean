import SharedGK.Modules.Basic
import AlgebraicFPP.LinearStarProjection
import AlgebraicFPP.FirstLevelRealForm
import AlgebraicFPP.StarClassifiedDetection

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

open SectionEight
variable {n : ℕ} [Nontrivial (Fin n)]


variable {G' : Type} [CommRing G'] [HopfAlgebra ℝ G']
  [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G')]

/-- The quaternionic orthogonal case transfers from the maximal linear
form to any linear form with the same real Lie algebra. The compact
torus, the defining projection, and the lowest-type norm are obtained
from the chosen coordinates. -/
theorem theorem11_star_linear (H' : ClassicalLinearRealGroup G')
    (e : AlgebraicGroupLieAlgebra ℝ G' ≃ₗ⁅ℝ⁆ 𝔤₀) :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, ∀ h : H.HasCompactPair P,
    letI := P.complex_isKilling
    letI := HasCompactPair.finite_type (G := H) h
    IntegratesFinite P → ∀ (J : PositiveCartan 𝔤) (_ : RealMatrixCoordinates P n),
      GoodRangeSimple (P := P) (HasCompactPair.reductive (G := H) h) →
      UnitarySummandInputs → Theorem11 G' H' := by
  letI := H.simple
  intro P h
  letI := P.complex_isKilling
  letI := HasCompactPair.finite_type (G := H) h
  intro hi J M hgood hu
  obtain ⟨K,_,_,hK⟩ := HasCompactPair.realization (G := H) h
  have hr := HasCompactPair.adjoint_real (G := H) h
  obtain ⟨p⟩ := linear_star_projection (H := H) h hi M
  obtain ⟨D,_,hD,_,hfirst⟩ :=
    star_firstLevel_of_summands K J M p hK hr hgood hu
  exact theorem11_of_real_lie_equivalence (H := H') e P K hr hK hi D J hD hfirst

end InvariantDifferentials
end ABPTV
end ClassicalFPP
