import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleDown
import AlgebraicFPP.ScalarCircleSourceProjection
import AlgebraicFPP.ScalarCircleUp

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

/-- Inclusion of the degree-a part into the original module. -/
abbrev incl (Y : GK.{0} Q) : (D.homogeneous a).obj Y ⟶ Y :=
  D.torus.inclusion (fun t ↦ (t : ℂ)^a) Y

theorem incl_injective (Y : GK.{0} Q) : Function.Injective (GK.linear (D.incl a Y)) :=
  D.torus.inclusion_injective (fun t ↦ (t : ℂ)^a) Y

/-- The extension has the prescribed scalar degree on its entire space. -/
def toDouble (X : GK.{0} H) :
    (D.source a).obj X ⟶ (D.down a).obj ((D.up a).obj X) := by
  let m : ((D.source a).obj X).V →ₗ[ℂ] ((D.down a).obj ((D.up a).obj X)).V :=
    (LinearMap.id (R := ℂ) (M := (D.extension a X).V)).codRestrict
      (D.torus.space (fun t ↦ (t : ℂ)^a) (D.extension a X))
      (fun v t ↦ D.extension_degree a X t v)
  refine GK.ofLinear m ?_ ?_
  · intro k v
    apply D.incl_injective a (D.extension a X)
    change ((D.source a).obj X).compactAction k v =
      (D.extension a X).compactAction (D.q (k,1)) v
    rw [D.extension_group,Units.val_one,one_pow,one_smul]
  · intro x v
    apply D.incl_injective a (D.extension a X)
    change ((D.source a).obj X).lieAction x v =
      (D.extension a X).lieAction (D.split.inclusion x) v
    rw [D.extension_lie,D.split.project_inclusion,D.split.scalar_inclusion,
      mul_zero,zero_smul,add_zero]

/-- Projection to the compatible central character, followed by extension
and restriction, gives the unit. -/
def unit : 𝟭 (GK.{0} H) ⟶ D.up a ⋙ D.down a where
  app X := (D.project a).app X ≫ D.toDouble a X
  naturality X Y f := by
    apply GK.hom_ext
    apply LinearMap.ext
    intro v
    apply D.incl_injective a (D.extension a Y)
    exact D.project_map a f v

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
