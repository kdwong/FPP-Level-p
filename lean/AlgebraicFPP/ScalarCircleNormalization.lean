import SharedGK.Modules.Basic
import SharedGK.Normalization.Opposed
import AlgebraicFPP.ScalarCircleRadicalAction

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

theorem projection_inclusion (x : U) :
    (D.projection π).π ((D.restrict h).split.inclusion x) =
      (D.restrict b).split.inclusion (π.π x) := by
  have hx : D.projectLie U ((D.restrict h).split.inclusion x) = x :=
    (D.restrict h).split.project_inclusion _
  apply D.separate
  · rw [D.projection_first,hx]
    exact ((D.restrict b).split.project_inclusion _).symm
  · rw [D.projection_second]
    exact ((D.restrict h).split.scalar_inclusion _).trans
      ((D.restrict b).split.scalar_inclusion _).symm

theorem normalized_scalar (X : GK.{0} (D.stable b).pair) (t : ℂˣ) (v : X.V) :
    ((D.projection π).normalizedInflation.obj X).compactAction (D.q (1,t)) v =
      X.compactAction (D.q (1,t)) v := by
  rw [(D.projection π).normalizedInflation_compactAction,D.radical_det,
    GKCoordinates.determinantCoefficient,← det_atPoint,
    LinearMap.ext (π.radical_evaluation 1),map_one π.radical.compactAction,
    map_one LinearMap.det,one_smul]

/-- The determinant of the radical and its differential both restrict
without a scalar correction. -/
def normalization :
    (D.projection π).normalizedInflation ⋙ (D.restrict h).inclusion.restrict ≅
    (D.restrict b).inclusion.restrict ⋙ π.normalizedInflation := by
  refine NatIso.ofComponents (fun X ↦ GK.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V)
    ?_ ?_) (fun _ ↦ GK.hom_ext rfl)
  · intro k v
    refine ((D.projection π).normalizedInflation_compactAction X (D.q (k,1)) v).trans ?_
    refine Eq.trans ?_ (π.normalizedInflation_compactAction
      ((D.restrict b).inclusion.restrict.obj X) k v).symm
    rw [D.radical_det]
    rfl
  · intro x v
    refine ((D.projection π).normalizedInflation_lieAction X
      ((D.restrict h).split.inclusion x) v).trans ?_
    refine Eq.trans ?_ (π.normalizedInflation_lieAction
      ((D.restrict b).inclusion.restrict.obj X) x v).symm
    have hp : D.projectLie V ((D.restrict b).split.inclusion (π.π x)) = π.π x :=
      (D.restrict b).split.project_inclusion _
    rw [D.projection_inclusion,D.radical_trace,hp]
    rfl

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
