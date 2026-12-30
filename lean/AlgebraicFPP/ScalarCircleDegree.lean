import SharedGK.Modules.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import AlgebraicFPP.ScalarCircleRestriction
import AlgebraicFPP.ScalarCircleDeterminant
import AlgebraicFPP.ScalarCircleDifferential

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
variable {H : HarishChandraPair K g} {Q : HarishChandraPair J l}
  (r : PairHom H Q) (q : K × ℂˣ →* J) (p : l →ₗ⁅ℂ⁆ g)
  (d : l →ₗ⁅ℂ⁆ ℂ) (a : ℕ)

/-- The compact scalar weight determines the action of the logarithmic
generator of the scalar torus on the Lie algebra module. -/
theorem degree_differential (X : GK.{0} Q) (hx : HasDegree q a X)
    (s : Q.group.Coord →ₐc[ℂ] DiagonalLaurentCoordinate (Fin 1))
    (hs : ∀ (z : Fin 1 → ℂˣ) b, SectionFour.diagonalLaurentEvaluation 1 z (s b) =
      Q.group.point (q (1,z 0)) b) (v : X.V) :
    X.lieAction (Q.embedding (axis Q.group s)) v = (a : ℂ) • v := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  obtain ⟨b,hb,hd⟩ := X.isGK.2.2 (axis Q.group s) v f
  have he (t : ℂˣ) : Q.group.point (q (1,t)) b = (t : ℂ) ^ a * f v := by
    rw [hb,hx,map_smul,smul_eq_mul]
  rw [map_sub,map_smul,smul_eq_mul,← hd,tangent_axis Q.group q s hs a b _ he,sub_self]

/-- Restriction to the kernel of a determinant preserves simple
Harish–Chandra modules in each scalar degree. -/
theorem simple_of_degree {n : ℕ} [NeZero n]
    (E : Determinant H.group Q.group q n) (hr : ∀ k, r.hom k = q (k,1))
    (hrec : ∀ x, r.lie (p x) + d x • Q.embedding (axis Q.group E.scalar) = x)
    (X : HC.{0} Q) (hX : Simple X) (hx : HasDegree q a X.obj) :
    ∃ Y : HC.{0} H, Simple Y ∧ Y.obj = r.restrict.obj X.obj := by
  have hζ := (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).isUnit_unit (NeZero.ne n)
  apply simple_restriction r q p d a hr (E.quotient hζ) X hX hx
  intro x v
  conv_lhs => rw [← hrec x]
  rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    degree_differential q a X.obj hx E.scalar E.axis_value,smul_smul,mul_comm]

end ScalarCircle
end ABPTV
end ClassicalFPP
