import SharedGK.Modules.Basic
import ClassicalFPP.DiagonalLaurentTangent
import ClassicalFPP.TangentHopfQuotient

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

def torusCoordinates : AlgebraicGroupLieAlgebra ℂ T →ₗ[ℂ] (I → ℂ) where
  toFun D i := tangentFunctional T D (diagonalLaurentMonomial (Pi.single i 1))
  map_add' D E := by
    funext i
    change Coalgebra.counit (R := ℂ) (D.val _ + E.val _) = _
    rw [map_add]
    rfl
  map_smul' z D := by
    funext i
    change Coalgebra.counit (R := ℂ) (z • D.val _) = _
    rw [map_smul]
    rfl

theorem torusCoordinates_tangent (i k : I) :
    torusCoordinates (diagonalLaurentTangent i) k = if k = i then 1 else 0 := by
  change tangentFunctional T (diagonalLaurentTangent i)
    (diagonalLaurentMonomial (Pi.single k 1)) = _
  rw [diagonalLaurentTangent_functional,diagonalLaurentExponent_monomial]
  simp [Pi.single_apply,eq_comm]

theorem torus_monomial_derivative (D : AlgebraicGroupLieAlgebra ℂ T) (m : I → ℤ) :
    tangentFunctional T D (diagonalLaurentMonomial m) =
      ∑ i, (m i : ℂ) * torusCoordinates D i := by
  let f : (I → ℤ) →+ ℂ :=
    { toFun := fun u ↦ tangentFunctional T D (diagonalLaurentMonomial u)
      map_zero' := by
        change tangentFunctional T D 1 = 0
        simp [tangentFunctional]
      map_add' := fun u v ↦ by
        have h : diagonalLaurentMonomial (u+v) =
            diagonalLaurentMonomial u * diagonalLaurentMonomial v := by
          simp [diagonalLaurentMonomial,AddMonoidAlgebra.single_mul_single]
        rw [h,tangentFunctional_mul]
        simp [diagonalLaurentMonomial,AddMonoidAlgebra.counit_single] }
  have hm : m = ∑ i, m i • (Pi.single i 1 : I → ℤ) := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  change f m = _
  conv_lhs => rw [hm,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul,zsmul_eq_mul]
  rfl

theorem torusCoordinates_injective : Function.Injective (torusCoordinates (I := I)) := by
  intro D E h
  apply tangentFunctional_injective
  apply LinearMap.ext
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single m z =>
    have he : (AddMonoidAlgebra.single m z : T) = z • diagonalLaurentMonomial m := by
      simp [diagonalLaurentMonomial,AddMonoidAlgebra.smul_single]
    rw [he,map_smul,map_smul,torus_monomial_derivative,torus_monomial_derivative,h]

theorem torus_tangent_finite :
    FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ T) :=
  FiniteDimensional.of_injective torusCoordinates torusCoordinates_injective

end InvariantDifferentials
end ABPTV
end ClassicalFPP
