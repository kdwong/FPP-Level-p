import SharedGK.Modules.Basic
import AlgebraicFPP.CartanInclusionReal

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

open LieAlgebra
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  (P : CartanPair A g)

variable (Q : CartanPair B g) (e : Q.theta = P.theta)

include e in
theorem common_range : Q.inclusion.range = P.inclusion.range := by
  rw [Q.range_eq_fixed,P.range_eq_fixed,e]

/-- The compact tangent spaces identify through the common fixed-point algebra. -/
def tangent_iso (e : Q.theta = P.theta) :
    AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B) ≃ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A) :=
  ((LieEquiv.ofInjective Q.inclusion Q.injective_inclusion).trans
    (LieEquiv.ofEq Q.inclusion.range P.inclusion.range
      (congrArg SetLike.coe (common_range P Q e)))).trans
        (LieEquiv.ofInjective P.inclusion P.injective_inclusion).symm

theorem tangent_inclusion (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B)) :
    P.inclusion (tangent_iso P Q e D) = Q.inclusion D :=
  congrArg Subtype.val ((LieEquiv.ofInjective P.inclusion P.injective_inclusion).apply_symm_apply
    ((LieEquiv.ofEq Q.inclusion.range P.inclusion.range (congrArg SetLike.coe (common_range P Q e)))
      ((LieEquiv.ofInjective Q.inclusion Q.injective_inclusion) D)))

variable [IsKilling ℂ (ℂ ⊗[ℝ] g)]

theorem tangent_iso_real (hP : P.AdjointDefinedOverReal) (hQ : Q.AdjointDefinedOverReal)
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B)) :
    tangent_iso P Q e ((CoordinateConjugation.complexification B).tangent D) =
      (CoordinateConjugation.complexification A).tangent (tangent_iso P Q e D) := by
  apply P.injective_inclusion
  rw [tangent_inclusion,← inclusion_real _ hQ,← inclusion_real _ hP,tangent_inclusion]

end InvariantDifferentials
end ABPTV
end ClassicalFPP
