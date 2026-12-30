import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCirclePairRestriction
import AlgebraicFPP.ScalarCircleTangent
import AlgebraicFPP.CentralCharacterSpace

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K J g l : Type} [Group K] [Group J] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]


namespace ScalarCircle

/-- The inclusion of a determinant-one pair in its scalar extension.
The two projections identify the larger Lie algebra with the direct sum
of the smaller one and the tangent line of the scalar torus. -/
structure DeterminantPair (H : HarishChandraPair K g) (Q : HarishChandraPair J l) (n : ℕ) where
  q : K × ℂˣ →* J
  p : l →ₗ⁅ℂ⁆ g
  d : l →ₗ⁅ℂ⁆ ℂ
  det : Determinant H.group Q.group q n
  split : Splitting p d (Q.embedding (axis Q.group det.scalar))
  adj (k : K) (t : ℂˣ) (x : l) : p (Q.adjoint (q (k,t)) x) = H.adjoint k (p x)
  scalar (j : J) (x : l) : d (Q.adjoint j x) = d x
  tangent (X) : p (Q.embedding (coordinateTangentMap det.r X)) = H.embedding X
  zero (X) : d (Q.embedding (coordinateTangentMap det.r X)) = 0

namespace DeterminantPair
variable {H : HarishChandraPair K g} {Q : HarishChandraPair J l} {n : ℕ}
  (D : DeterminantPair H Q n)

abbrev inclusion : PairHom H Q :=
  subgroup D.det D.split D.adj D.scalar D.tangent D.zero

/-- The scalar torus acts trivially by conjugation. -/
theorem adjoint_one (t : ℂˣ) (x : l) : Q.adjoint (D.q (1,t)) x = x := by
  apply D.split.separate
  · rw [D.adj,map_one]
    rfl
  · exact D.scalar _ _

variable [NeZero n]

theorem quotient : Quotient H.group Q.group D.q := by
  let ζ := ((Complex.isPrimitiveRoot_exp n (NeZero.ne n)).isUnit (NeZero.ne n)).unit
  have hζ : IsPrimitiveRoot ζ n := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).isUnit_unit
    (NeZero.ne n)
  exact D.det.quotient hζ

theorem tangents : Tangents H Q D.q D.p D.d := by
  have hδ (t : ℂˣ) : Q.group.point (D.q (1,t)) (D.det.δ : Q.group.Coord) = (t : ℂ) ^ n := by
    rw [D.det.value,D.det.degree,Units.val_pow_eq_pow_val]
  exact tangents_of_determinant H Q D.q D.p D.d D.det.r D.det.onto D.det.subgroup
    D.det.scalar D.det.axis_value D.det.δ hδ D.det.kernel D.tangent D.zero
    D.split.projected D.split.normalized

/-- The central family whose eigenspaces are the scalar degrees. -/
def torus : CentralFamily Q ℂˣ where
  point t := D.q (1,t)
  central t j := by
    obtain ⟨⟨k,u⟩,rfl⟩ := D.det.surjective j
    rw [← map_mul,← map_mul]
    simp [mul_comm t u]
  adjoint := D.adjoint_one

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
