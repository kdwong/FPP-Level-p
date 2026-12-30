import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCirclePair
import AlgebraicFPP.CentralCharacterExact
import AlgebraicFPP.ScalarCircleRetract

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

/-- First take the eigenspace of scalar degree a, then restrict the
two actions to the determinant-one pair. -/
abbrev homogeneous : GK.{0} Q ⥤ GK.{0} Q :=
  D.torus.functor (fun t ↦ (t : ℂ) ^ a)

abbrev down : GK.{0} Q ⥤ GK.{0} H := D.homogeneous a ⋙ D.inclusion.restrict

theorem homogeneous_degree (Y : GK.{0} Q) : HasDegree D.q a ((D.homogeneous a).obj Y) :=
  D.torus.part_eigen (fun t ↦ (t : ℂ)^a) Y

theorem surjective_down {X Y : GK.{0} Q} (f : X ⟶ Y) [Epi f] :
    Function.Surjective (GK.linear ((D.down a).map f)) :=
  D.torus.surjective_part (fun t ↦ (t : ℂ)^a) f

instance : (D.down a).PreservesEpimorphisms where
  preserves f _ := GK.epi_of_surjective _ (D.surjective_down a f)

theorem down_group (Y : GK.{0} Q) (k : K) (v : ((D.down a).obj Y).V) :
    ((D.down a).obj Y).compactAction k v =
      ((D.homogeneous a).obj Y).compactAction (D.q (k,1)) v := rfl

theorem down_lie (Y : GK.{0} Q) (x : g) (v : ((D.down a).obj Y).V) :
    ((D.down a).obj Y).lieAction x v =
      ((D.homogeneous a).obj Y).lieAction (D.split.inclusion x) v := rfl

def downIso (Y : GK.{0} Q) (hy : HasDegree D.q a Y) :
    (D.down a).obj Y ≅ D.inclusion.restrict.obj Y :=
  D.inclusion.restrict.mapIso
    (D.torus.partIso (fun t ↦ (t : ℂ)^a) Y (fun v t ↦ hy t v))

/-- The degree functor recovers any prescribed extension of this weight. -/
def recover {X : GK.{0} H} {Y : GK.{0} Q} (e : X.V ≃ₗ[ℂ] Y.V)
    (he : Extends D.q a X.compactAction Y.compactAction e)
    (hl : ∀ x v, Y.lieAction x (e v) = e (X.lieAction (D.p x) v) + ((a : ℂ) * D.d x) • e v) :
    X ≅ (D.down a).obj Y :=
  restrictionIso D.inclusion D.q D.p D.d a (fun _ ↦ rfl)
    D.split.project_inclusion D.split.scalar_inclusion e he hl ≪≫
    (D.downIso a Y (degree_of_extension D.q a e he)).symm

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
