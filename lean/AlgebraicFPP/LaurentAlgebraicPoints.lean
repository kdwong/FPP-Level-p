import SharedGK.Modules.Basic
import ClassicalFPP.DiagonalLaurentTangent
import ClassicalFPP.RationalPointSeparation
import Mathlib.RingTheory.FiniteType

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

theorem torus_separates : AlgebraicPointsSeparate T :=
  algebraicPointsSeparate_of_reduced_finiteType T

theorem torus_connected (x : T) (h : x*x = x) : x = 0 ∨ x = 1 := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  · exact Or.inr (mul_left_cancel₀ h0 (h.trans (mul_one x).symm))

end InvariantDifferentials
end ABPTV
end ClassicalFPP
