import SharedGK.Modules.Basic
import AlgebraicFPP.FirstLevelRealForm
import AlgebraicFPP.SplitRealIntegration
import ClassicalFPP.SectionFourOriginalCompactRealConjugation
import AlgebraicFPP.SplitSymplecticNorm

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 960000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV
namespace InvariantDifferentials

open LieAlgebra ClassicalLinearRealGroup
variable {G : Type} [CommRing G] [HopfAlgebra ℝ G] [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  (H : ClassicalLinearRealGroup G)
local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ G
open SectionFour SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

/-- The split symplectic assertion on the defining pair suffices for
all connected linear real forms with the same Lie algebra. -/
theorem theorem11_of_split {m : ℕ}
    (e : 𝔤₀ ≃ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp (Fin (m+1)) ℝ)
    (J : PositiveCartan (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (m+1)) ℝ))
    (hu : FirstLevelAssertion (originalCompact_isLinearlyReductive (m+1))
      (originalNativeCompactWeightData (m+1)) J) :
    Theorem11 G H :=
  theorem11_of_real_lie_equivalence e (originalSymplecticCartanPair (m+1))
    (splitCompactRealization (m+1)) (originalSymplecticCartanPair_real (m+1))
    (compactOriginalCoordinate_connected (m+1)) (integratesFinite_split m)
    (originalNativeCompactWeightData (m+1)) J (CompactWeightData.split_hasKillingNorm (m+1)) hu

end InvariantDifferentials
end ABPTV
end ClassicalFPP
