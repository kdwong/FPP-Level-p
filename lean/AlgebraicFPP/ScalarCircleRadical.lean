import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleProjection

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

namespace DeterminantPair
variable {H : HarishChandraPair K g} {Q : HarishChandraPair J l} {n : ℕ}
  (D : DeterminantPair H Q n)

variable [NeZero n] {U V : LieSubalgebra ℂ g}

variable {h : H.Stable U} {b : H.Stable V} (π : h.Projection b)

theorem projection_first (x : D.enlarged U) :
    D.projectLie V ((D.projection π).π x) = π.π (D.projectLie U x) :=
  D.levimap_first π x

theorem projection_second (x : D.enlarged U) :
    D.projectScalar V ((D.projection π).π x) = D.projectScalar U x :=
  D.levimap_second π x

theorem radical_kernel (x : (D.projection π).radical.V) :
    π.π (D.projectLie U ((D.projection π).radicalInclusion x)) = 0 := by
  rw [← D.projection_first π,(D.projection π).radicalInclusion_mem,map_zero]

theorem radical_scalar (x : (D.projection π).radical.V) :
    D.projectScalar U ((D.projection π).radicalInclusion x) = 0 := by
  rw [← D.projection_second π,(D.projection π).radicalInclusion_mem,map_zero]

def radicalMap : (D.projection π).radical.V →ₗ[ℂ] π.radical.V where
  toFun x := π.ofKernel _ (D.radical_kernel π x)
  map_add' x y := by
    apply π.radicalInclusion_injective
    refine Eq.trans ?_ (π.radicalInclusion.map_add _ _).symm
    exact ((D.projectLie U).toLinearMap.comp
      (D.projection π).radicalInclusion).map_add x y
  map_smul' t x := by
    apply π.radicalInclusion_injective
    refine Eq.trans ?_ (π.radicalInclusion.map_smul t _).symm
    exact ((D.projectLie U).toLinearMap.comp
      (D.projection π).radicalInclusion).map_smul t x

theorem radicalMap_val (x : (D.projection π).radical.V) :
    π.radicalInclusion (D.radicalMap π x) =
      D.projectLie U ((D.projection π).radicalInclusion x) := rfl

/-- The new direction lies in the Levi algebra. Hence the projections
identify the two nilradicals, even as representations of the smaller Levi. -/
def radicalEquiv : (D.projection π).radical.V ≃ₗ[ℂ] π.radical.V := by
  apply LinearEquiv.ofBijective (D.radicalMap π)
  constructor
  · intro x y he
    apply (D.projection π).radicalInclusion_injective
    apply D.separate
    · exact congrArg π.radicalInclusion he
    · rw [D.radical_scalar,D.radical_scalar]
  · intro y
    let z := (D.restrict h).split.inclusion (π.radicalInclusion y)
    have hz : D.projectLie U z = π.radicalInclusion y :=
      (D.restrict h).split.project_inclusion _
    have hm : (D.projection π).π z = 0 := by
      apply D.separate
      · rw [D.projection_first,hz,π.radicalInclusion_mem,map_zero]
      · rw [D.projection_second,map_zero]
        exact (D.restrict h).split.scalar_inclusion _
    exact ⟨(D.projection π).ofKernel z hm,π.radicalInclusion_injective hz⟩

theorem radicalEquiv_val (x : (D.projection π).radical.V) :
    π.radicalInclusion (D.radicalEquiv π x) =
      D.projectLie U ((D.projection π).radicalInclusion x) := rfl

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
