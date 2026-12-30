import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleActionOnPart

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

theorem extension_group (X : GK.{0} H) (k : K) (t : ℂˣ)
    (v : ((D.source a).obj X).V) :
    (D.extension a X).compactAction (D.q (k,t)) v =
      (t : ℂ)^a • ((D.source a).obj X).compactAction k v :=
  LinearMap.congr_fun (D.action_eq a X k t) v

theorem extension_lie (X : GK.{0} H) (x : l) (v : ((D.source a).obj X).V) :
    (D.extension a X).lieAction x v = ((D.source a).obj X).lieAction (D.p x) v +
      ((a : ℂ) * D.d x) • v :=
  differential_apply D.p D.d ((D.source a).obj X).lieAction a x v

theorem extension_degree (X : GK.{0} H) : HasDegree D.q a (D.extension a X) := by
  intro t v
  rw [D.extension_group,map_one,Module.End.one_apply]

def extensionMap {X Y : GK.{0} H} (f : X ⟶ Y) : D.extension a X ⟶ D.extension a Y := by
  let m := (D.source a).map f
  let L := GK.linear m
  refine GK.ofLinear L ?_ ?_
  · intro j v
    obtain ⟨⟨k,t⟩,rfl⟩ := D.det.surjective j
    rw [D.extension_group,D.extension_group,map_smul]
    exact congrArg ((t : ℂ)^a • ·) (GK.group m k v)
  · intro x v
    rw [D.extension_lie,D.extension_lie,map_add,map_smul]
    exact congrArg (· + ((a : ℂ) * D.d x) • L v) (GK.lie m (D.p x) v)

/-- Extend the summand on which the common center acts through the
specified character. This is defined on all pair modules. -/
abbrev up : GK.{0} H ⥤ GK.{0} Q where
  obj := D.extension a
  map f := D.extensionMap a f
  map_id X := GK.hom_ext rfl
  map_comp f g := GK.hom_ext rfl

instance : (D.up a).Additive where
  map_add := by intros; exact GK.hom_ext rfl

instance : (D.up a).PreservesMonomorphisms where
  preserves {X Y} f hf := by
    apply GK.mono_of_injective
    intro v w he
    apply D.finiteCenter.inclusion_injective (rootWeight n a) X
    apply GK.injective f
    exact congrArg (GK.linear (D.finiteCenter.inclusion (rootWeight n a) Y)) he

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
