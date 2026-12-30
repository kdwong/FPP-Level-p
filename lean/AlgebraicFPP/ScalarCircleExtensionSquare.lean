import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleSquare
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

variable {K' J' g' l' : Type} [Group K'] [Group J']
  [LieRing g'] [LieAlgebra ℂ g'] [LieRing l'] [LieAlgebra ℂ l']
  {H : HarishChandraPair K g} {Q : HarishChandraPair J l}
  {H' : HarishChandraPair K' g'} {Q' : HarishChandraPair J' l'} {n : ℕ}

namespace Square
variable {D : DeterminantPair H Q n} {E : DeterminantPair H' Q' n}
  (S : Square D E)
variable [NeZero n] (a : ℕ)

def component (X : GK.{0} H) :
    E.extension a (S.small.obj X) ≅ S.large.obj (D.extension a X) := by
  refine GK.isoOfLinearEquiv (S.equiv a X) ?_ ?_
  · intro j v
    obtain ⟨⟨k,t⟩,rfl⟩ := E.det.surjective j
    change S.equiv a X ((E.extension a (S.small.obj X)).compactAction (E.q (k,t)) v) =
      (D.extension a X).compactAction (S.largeK (E.q (k,t))) (S.equiv a X v)
    rw [S.group,E.extension_group,D.extension_group,map_smul,S.equiv_group]
  · intro x v
    change S.equiv a X ((E.extension a (S.small.obj X)).lieAction x v) =
      (D.extension a X).lieAction (S.largeLie x) (S.equiv a X v)
    rw [E.extension_lie,D.extension_lie,S.projection,S.degree,map_add,map_smul,S.equiv_lie]

/-- The two ways of extending in degree a and restricting are naturally
isomorphic, by the identity on the central character summand. -/
def extendIso : S.small ⋙ E.up a ≅ D.up a ⋙ S.large :=
  NatIso.ofComponents (S.component a) (by
    intro X Y f
    apply GK.hom_ext
    apply LinearMap.ext
    intro v
    apply D.finiteCenter.inclusion_injective (rootWeight n a) Y
    rfl)

end Square
end ScalarCircle
end ABPTV
end ClassicalFPP
