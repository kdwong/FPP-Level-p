import SharedGK.Modules.Basic
import AlgebraicFPP.Main
import AlgebraicFPP.TransportPositiveCartan
import AlgebraicFPP.TransportCartanInvolution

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

variable {G h : Type} [CommRing G] [HopfAlgebra ℝ G] [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  (H : ClassicalLinearRealGroup G) [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] h)]

/-- Any positive Cartan in the original statement supplies one in
the chosen real Lie algebra coordinates. -/
theorem theorem11_of_cartan_choices (e : AlgebraicGroupLieAlgebra ℝ G ≃ₗ⁅ℝ⁆ h)
    (hJ : ∀ _ : PositiveCartan (ℂ ⊗[ℝ] h), Theorem11 G H) : Theorem11 G H := by
  letI := H.simple
  intro A a hA P D
  letI := P.complex_isKilling
  intro C
  exact hJ (C.imageBy (complexificationLieEquiv e)) A P D C

end InvariantDifferentials
end ABPTV
end ClassicalFPP
