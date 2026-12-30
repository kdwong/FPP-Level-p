import SharedGK.Modules.Basic
import AlgebraicFPP.FirstLevelRealLieEquivalence
import AlgebraicFPP.CartanLieIsomorphism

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
variable {G B : Type} [CommRing G] [HopfAlgebra ℝ G]
  [CommRing B] [HopfAlgebra ℝ B] [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  {H : ClassicalLinearRealGroup G}
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G

variable {h : Type} [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] h)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]

/-- Theorem 1.1 is invariant under a change of the linear real form
with fixed real Lie algebra, provided that the chosen source integrates
all finite-dimensional representations. The compact subgroups and
positive Cartans of the two groups need not be identified in advance. -/
theorem theorem11_of_real_lie_equivalence (e : 𝔤₀ ≃ₗ⁅ℝ⁆ h)
    (Q : CartanPair B h) (L : CompactRealization B) (hr : Q.AdjointDefinedOverReal)
    (hb : ∀ x : ℂ ⊗[ℝ] B, x*x = x → x = 0 ∨ x = 1)
    (hi : IntegratesFinite Q) (E : CompactWeightData Q) (J : PositiveCartan (ℂ ⊗[ℝ] h))
    (hE : E.HasKillingNorm) (hu : FirstLevelAssertion L.linearlyReductive E J) :
    Theorem11 G H := by
  letI := H.simple
  intro A a hA P D
  letI := P.complex_isKilling
  intro C k hD
  letI := HasCompactPair.finite_type (G := H) k
  obtain ⟨f,hf⟩ := CartanPair.exists_intertwining_equiv e P.theta Q.theta P.isCartan Q.isCartan
  exact firstLevel_of_real_lie_equivalence (H := H) k f Q L hf hr hb hi E J hE hu D C hD

end InvariantDifferentials
end ABPTV
end ClassicalFPP
