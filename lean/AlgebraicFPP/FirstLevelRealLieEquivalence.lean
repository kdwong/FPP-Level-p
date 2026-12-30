import SharedGK.Modules.Basic
import AlgebraicFPP.FirstLevelLieLift
import AlgebraicFPP.TransportFirstLevelAssertion

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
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

variable {h : Type} [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] h)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]

/-- Passage from a matrix realization to every classical linear group
with the same real Lie algebra and Cartan involution. The isogeny of
compact groups is obtained by integration. -/
theorem firstLevel_of_real_lie_equivalence :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, ∀ k : H.HasCompactPair P,
    letI := P.complex_isKilling
    letI := HasCompactPair.finite_type (G := H) k
    ∀ (e : 𝔤₀ ≃ₗ⁅ℝ⁆ h) (Q : CartanPair B h) (L : CompactRealization B),
      (∀ x, e (P.theta x) = Q.theta (e x)) → Q.AdjointDefinedOverReal →
      (∀ x : ℂ ⊗[ℝ] B, x*x = x → x = 0 ∨ x = 1) → IntegratesFinite Q →
    ∀ (E : CompactWeightData Q) (J : PositiveCartan (ℂ ⊗[ℝ] h)),
      E.HasKillingNorm → FirstLevelAssertion L.linearlyReductive E J →
    ∀ (D : CompactWeightData P) (C : PositiveCartan (ℂ ⊗[ℝ] 𝔤₀)), D.HasKillingNorm →
      FirstLevelAssertion (HasCompactPair.reductive (G := H) k) D C := by
  letI := H.simple
  intro P k
  letI := P.complex_isKilling
  letI := HasCompactPair.finite_type (G := H) k
  intro e Q L he hr hb hi E J hE h D C hD
  obtain ⟨W,hW,hw⟩ := CartanPair.firstLevel_of_real_coordinates e Q L hr E J hE h
  exact firstLevel_of_integrating_cover (H := H) k (CartanPair.inRealCoordinates e Q) L
    (CartanPair.inRealCoordinates_theta e Q P.theta he) (CartanPair.inRealCoordinates_real e Q hr)
    hb (CartanPair.inRealCoordinates_integrates e Q hi) W _ hW hw D C hD

end InvariantDifferentials
end ABPTV
end ClassicalFPP
