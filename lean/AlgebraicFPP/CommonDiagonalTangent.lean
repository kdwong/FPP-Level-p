import SharedGK.Modules.Basic
import AlgebraicFPP.CommonDiagonalHalfTurn
import AlgebraicFPP.LaurentTangentBasis
import ClassicalFPP.ProductCoordinateTangent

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


open TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "T" => DiagonalLaurentCoordinate I

open SectionSeven
local notation "U" => DiagonalLaurentCoordinate (I ⊕ Unit)

theorem double_tangent (i : I) :
    coordinateTangentMap doubleDiagonal (diagonalLaurentTangent i) =
      (2 : ℂ) • diagonalLaurentTangent (Sum.inl i : I ⊕ Unit) +
        diagonalLaurentTangent (Sum.inr ()) := by
  apply torusCoordinates_injective
  funext k
  rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,torusCoordinates_tangent,
    torusCoordinates_tangent,smul_eq_mul]
  change tangentFunctional U (coordinateTangentMap doubleDiagonal (diagonalLaurentTangent i))
    (diagonalLaurentMonomial (Pi.single k 1)) = _
  rw [coordinateTangentMap_functional]
  change tangentFunctional T (diagonalLaurentTangent i)
    (doubleDiagonal (diagonalLaurentMonomial (Pi.single k 1))) = _
  rw [double_monomial,diagonalLaurentTangent_functional,diagonalLaurentExponent_monomial]
  change ((2 * (Pi.single k 1 : (I ⊕ Unit) → ℤ) (Sum.inl i) +
    (Pi.single k 1 : (I ⊕ Unit) → ℤ) (Sum.inr ()) : ℤ) : ℂ) = _
  simp [Pi.single_apply,eq_comm]

end InvariantDifferentials
end ABPTV
end ClassicalFPP
