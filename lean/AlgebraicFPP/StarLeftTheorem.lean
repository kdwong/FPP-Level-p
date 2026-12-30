import AlgebraicFPP.StarOriginalTheorem
import AlgebraicFPP.UnitarySummandTheorem
import AlgebraicFPP.ClassicalLeftInduction
import AlgebraicFPP.LeftMain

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

variable {h : Type} [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] h)]

/-- Theorem 1.1 for every real linear form of the quaternionic
orthogonal Lie algebra, assuming the good-range irreducibility theorem
[KV95, Theorem 0.50] in the normalization by left induction. -/
theorem leftTheorem11_star (e : 𝔤₀ ≃ₗ⁅ℝ⁆ h) (Q : CartanPair B h)
    (M : RealMatrixCoordinates Q n) (hkv : LeftGoodRangeTheorem) :
    LeftTheorem11 G H := by
  letI := H.simple
  apply (leftTheorem11_iff H).mpr
  refine theorem11_star (H := H) e Q M ?_ unitary_summand_inputs
  intro _ A' _ _ _ P K hr hk
  exact hkv.right P K hr hk

end InvariantDifferentials
end ABPTV
end ClassicalFPP
