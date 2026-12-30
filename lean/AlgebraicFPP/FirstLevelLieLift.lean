import SharedGK.Modules.Basic
import AlgebraicFPP.CompactLieLift
import AlgebraicFPP.CompactAdjointOrbit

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

/-- It suffices to establish the first-level assertion on a compact
cover which integrates finite-dimensional Lie algebra representations.
The Cartans downstairs may be chosen independently. -/
theorem firstLevel_of_integrating_cover [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)] :
    letI := H.simple
    ∀ {P : CartanPair A 𝔤₀}, ∀ h : H.HasCompactPair P,
    letI := P.complex_isKilling
    letI := HasCompactPair.finite_type (G := H) h
    ∀ (Q : CartanPair B 𝔤₀) (L : CompactRealization B),
      Q.theta = P.theta → Q.AdjointDefinedOverReal →
      (∀ x : ℂ ⊗[ℝ] B, x*x = x → x = 0 ∨ x = 1) →
      IntegratesFinite Q →
      ∀ (E : CompactWeightData Q) (J : PositiveCartan (ℂ ⊗[ℝ] 𝔤₀)),
        E.HasKillingNorm → FirstLevelAssertion L.linearlyReductive E J →
      ∀ (D : CompactWeightData P) (C : PositiveCartan (ℂ ⊗[ℝ] 𝔤₀)), D.HasKillingNorm →
        FirstLevelAssertion (HasCompactPair.reductive (G := H) h) D C := by
  letI := H.simple
  intro P h
  letI := P.complex_isKilling
  letI := HasCompactPair.finite_type (G := H) h
  intro Q L e hq hb hQ E J hE hu D C hD
  obtain ⟨p,rfl,c⟩ := linear_central_quotient (H := H) h Q L e hq hb hQ
  exact p.firstLevelAssertion_of_cover _ _ c hE hu (HasCompactPair.orbits (G := H) h)
    D hD C

end InvariantDifferentials
end ABPTV
end ClassicalFPP
