import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleCounit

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
variable [NeZero n] (a : ℕ)

/-- Extension in degree a is left adjoint to taking that degree and
restricting to the determinant-one subgroup. Both triangle identities
reduce to the projection formula on the common finite center. -/
def adjunction : D.up a ⊣ D.down a where
  unit := D.unit a
  counit := D.counit a
  left_triangle_components X := by
    apply GK.hom_ext
    apply LinearMap.ext
    intro v
    exact D.project_embed a X v
  right_triangle_components Y := by
    apply GK.hom_ext
    apply LinearMap.ext
    intro v
    exact D.embed_project a ((D.down a).obj Y) (D.root_down a Y) v

instance : (D.up a).IsLeftAdjoint := ⟨_,⟨D.adjunction a⟩⟩
instance : (D.down a).IsRightAdjoint := ⟨_,⟨D.adjunction a⟩⟩

theorem up_exact : (D.up a).PreservesHomology :=
  (D.up a).preservesHomology_of_preservesMonos_and_cokernels

theorem down_exact : (D.down a).PreservesHomology :=
  (D.down a).preservesHomology_of_preservesEpis_and_kernels

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
