import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleNormalization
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

variable [NeZero n] {U V : LieSubalgebra ℂ g}

variable {h : H.Stable U} {b : H.Stable V} (π : h.Projection b)

variable (a : ℕ)

theorem inflation_space (X : GK.{0} (D.stable b).pair) :
    (D.restrict h).torus.space (fun t ↦ (t : ℂ)^a) ((D.projection π).normalizedInflation.obj X) =
    (D.restrict b).torus.space (fun t ↦ (t : ℂ)^a) X := by
  ext v
  change (∀ t : ℂˣ, ((D.projection π).normalizedInflation.obj X).compactAction (D.q (1,t)) v =
      (t : ℂ)^a • v) ↔ ∀ t : ℂˣ, X.compactAction (D.q (1,t)) v = (t : ℂ)^a • v
  simp only [D.normalized_scalar]

def homogeneousInflation :
    (D.projection π).normalizedInflation ⋙ (D.restrict h).homogeneous a ≅
      (D.restrict b).homogeneous a ⋙ (D.projection π).normalizedInflation := by
  refine NatIso.ofComponents (fun X ↦ GK.isoOfLinearEquiv
    (LinearEquiv.ofEq _ _ (D.inflation_space π a X)) ?_ ?_) ?_
  · intro k v
    apply (D.restrict b).incl_injective a X
    let w := GK.linear ((D.restrict h).incl a ((D.projection π).normalizedInflation.obj X)) v
    refine ((D.projection π).normalizedInflation_compactAction X k w).trans ?_
    refine Eq.trans ?_ (congrArg (GK.linear ((D.restrict b).incl a X))
      ((D.projection π).normalizedInflation_compactAction
        (((D.restrict b).homogeneous a).obj X) k
        (LinearEquiv.ofEq _ _ (D.inflation_space π a X) v))).symm
    rw [map_smul,GK.group]
    rfl
  · intro x v
    apply (D.restrict b).incl_injective a X
    let w := GK.linear ((D.restrict h).incl a ((D.projection π).normalizedInflation.obj X)) v
    refine ((D.projection π).normalizedInflation_lieAction X x w).trans ?_
    refine Eq.trans ?_ (congrArg (GK.linear ((D.restrict b).incl a X))
      ((D.projection π).normalizedInflation_lieAction
        (((D.restrict b).homogeneous a).obj X) x
        (LinearEquiv.ofEq _ _ (D.inflation_space π a X) v))).symm
    rw [map_add,map_smul,GK.lie]
    rfl
  · intro X Y f
    apply GK.hom_ext
    apply LinearMap.ext
    intro v
    apply (D.restrict b).incl_injective a Y
    rfl

/-- Taking the scalar degree commutes with normalized inflation. -/
def inflation :
    (D.projection π).normalizedInflation ⋙ (D.restrict h).down a ≅
      (D.restrict b).down a ⋙ π.normalizedInflation :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (D.homogeneousInflation π a) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (D.normalization π) ≪≫ (Functor.associator _ _ _).symm

end DeterminantPair
end ScalarCircle
end ABPTV
end ClassicalFPP
