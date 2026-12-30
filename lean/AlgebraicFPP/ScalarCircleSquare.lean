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

variable {K' J' g' l' : Type} [Group K'] [Group J']
  [LieRing g'] [LieAlgebra ℂ g'] [LieRing l'] [LieAlgebra ℂ l']
  {H : HarishChandraPair K g} {Q : HarishChandraPair J l}
  {H' : HarishChandraPair K' g'} {Q' : HarishChandraPair J' l'} {n : ℕ}

/-- A square of restrictions of pairs respecting the two projections
and the scalar torus. Both compact restriction and restriction to a
stable Lie subalgebra give such squares. -/
structure Square (D : DeterminantPair H Q n) (E : DeterminantPair H' Q' n) where
  smallK : K' →* K
  largeK : J' →* J
  smallLie : g' →ₗ⁅ℂ⁆ g
  largeLie : l' →ₗ⁅ℂ⁆ l
  small_pair : ∀ X : GK.{0} H, IsGKModule H' (X.compactAction.comp smallK) (X.lieAction.comp smallLie)
  large_pair : ∀ X : GK.{0} Q, IsGKModule Q' (X.compactAction.comp largeK) (X.lieAction.comp largeLie)
  group (k : K') (t : ℂˣ) : largeK (E.q (k,t)) = D.q (smallK k,t)
  projection (x : l') : D.p (largeLie x) = smallLie (E.p x)
  degree (x : l') : D.d (largeLie x) = E.d x

namespace Square
variable {D : DeterminantPair H Q n} {E : DeterminantPair H' Q' n}
  (S : Square D E)

abbrev small : GK.{0} H ⥤ GK.{0} H' :=
  GK.pullback S.smallK S.smallLie S.small_pair

abbrev large : GK.{0} Q ⥤ GK.{0} Q' :=
  GK.pullback S.largeK S.largeLie S.large_pair

theorem root (z : rootsOfUnity n ℂ) : S.smallK (E.root z) = D.root z := by
  apply D.det.injective
  change D.q (S.smallK (E.root z),1) = D.q (D.root z,1)
  rw [← S.group,E.root_eq,S.group,map_one,D.root_eq]

variable [NeZero n] (a : ℕ) (X : GK.{0} H)

theorem space :
    E.finiteCenter.space (rootWeight n a) (S.small.obj X) =
      D.finiteCenter.space (rootWeight n a) X := by
  ext v
  change (∀ t : rootsOfUnity n ℂ, X.compactAction (S.smallK (E.root t)) v =
      rootWeight n a t • v) ↔ ∀ t : rootsOfUnity n ℂ, X.compactAction (D.root t) v =
      rootWeight n a t • v
  simp only [S.root]

/-- Both operations select the identical subspace of the original space. -/
def equiv : ((E.source a).obj (S.small.obj X)).V ≃ₗ[ℂ] ((D.source a).obj X).V :=
  LinearEquiv.ofEq _ _ (S.space a X)

theorem equiv_group (k : K') (v : ((E.source a).obj (S.small.obj X)).V) :
    S.equiv a X (((E.source a).obj (S.small.obj X)).compactAction k v) =
      ((D.source a).obj X).compactAction (S.smallK k) (S.equiv a X v) := by
  apply D.finiteCenter.inclusion_injective (rootWeight n a) X
  rfl

theorem equiv_lie (x : g') (v : ((E.source a).obj (S.small.obj X)).V) :
    S.equiv a X (((E.source a).obj (S.small.obj X)).lieAction x v) =
      ((D.source a).obj X).lieAction (S.smallLie x) (S.equiv a X v) := by
  apply D.finiteCenter.inclusion_injective (rootWeight n a) X
  rfl

end Square
end ScalarCircle
end ABPTV
end ClassicalFPP
