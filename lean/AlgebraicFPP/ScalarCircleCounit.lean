import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleUnit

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

theorem root_down (Y : GK.{0} Q) (t : rootsOfUnity n ℂ)
    (v : ((D.down a).obj Y).V) :
    ((D.down a).obj Y).compactAction (D.root t) v = rootWeight n a t • v := by
  rw [D.down_group,D.root_eq]
  exact D.homogeneous_degree a Y t.val v

/-- Reconstructing the infinitesimal action uses precisely the
logarithmic differential of the scalar torus. -/
theorem lie_down (Y : GK.{0} Q) (x : l) (v : ((D.down a).obj Y).V) :
    ((D.homogeneous a).obj Y).lieAction x v =
      ((D.down a).obj Y).lieAction (D.p x) v + ((a : ℂ) * D.d x) • v := by
  conv_lhs => rw [← D.split.sum x]
  rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    degree_differential D.q a _ (D.homogeneous_degree a Y) D.det.scalar
      D.det.axis_value,smul_smul,mul_comm,D.down_lie]

def fromDouble (Y : GK.{0} Q) :
    (D.up a).obj ((D.down a).obj Y) ⟶ (D.homogeneous a).obj Y := by
  let X := (D.down a).obj Y
  let m := D.embed a X
  let f := GK.linear m
  refine GK.ofLinear f ?_ ?_
  · intro j v
    obtain ⟨⟨k,t⟩,rfl⟩ := D.det.surjective j
    change GK.linear m ((D.extension a X).compactAction (D.q (k,t)) v) =
      ((D.homogeneous a).obj Y).compactAction (D.q (k,t)) (GK.linear m v)
    rw [D.extension_group,map_smul,GK.group]
    exact (degree_action D.inclusion D.q a (fun _ ↦ rfl) _ (D.homogeneous_degree a Y)
      k t (GK.linear m v)).symm
  · intro x v
    change GK.linear m ((D.extension a X).lieAction x v) =
      ((D.homogeneous a).obj Y).lieAction x (GK.linear m v)
    rw [D.extension_lie,map_add,map_smul,GK.lie,D.lie_down]

/-- Inclusion of the degree-a part gives the counit. -/
def counit : D.down a ⋙ D.up a ⟶ 𝟭 (GK.{0} Q) where
  app Y := D.fromDouble a Y ≫ D.incl a Y
  naturality X Y f := by
    apply GK.hom_ext
    rfl

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
