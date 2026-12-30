import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleExtensionSquare
import AlgebraicFPP.ScalarCircleAdjunction
import SharedGK.CompactFunctors.CompactRestriction
import ClassicalFPP.RightDerivedProjection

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

variable {K' J' : Type} [Group K'] [Group J']
  {H : HarishChandraPair K g} {Q : HarishChandraPair J l}
  {H' : HarishChandraPair K' g} {Q' : HarishChandraPair J' l} {n : ℕ}
  (D : DeterminantPair H Q n) (E : DeterminantPair H' Q' n)
  (r : H'.CompactMap H) (s : Q'.CompactMap Q)
  (he : ∀ k t, s.hom (E.q (k,t)) = D.q (r.hom k,t))
  (hp : ∀ x, D.p x = E.p x) (hd : ∀ x, D.d x = E.d x)

def compactSquare : Square D E where
  smallK := r.hom
  largeK := s.hom
  smallLie := LieHom.id
  largeLie := LieHom.id
  small_pair X := (r.restrict.obj X).isGK
  large_pair X := (s.restrict.obj X).isGK
  group := he
  projection := hp
  degree := hd

variable [NeZero n] (a : ℕ)

/-- Taking the prescribed scalar character commutes with the algebraic
Zuckerman functor for a square of compact restrictions. -/
def zuckerman :
    s.zuckerman ⋙ D.down a ≅ E.down a ⋙ r.zuckerman :=
  Adjunction.rightAdjointUniq
    (((D.adjunction a).comp s.zuckermanAdjunction).ofNatIsoLeft
      ((compactSquare D E r s he hp hd).extendIso a).symm)
    (r.zuckermanAdjunction.comp (E.adjunction a))

/-- The same statement in every cohomological degree. -/
def derived (i : ℕ) :
    s.rightZuckerman i ⋙ D.down a ≅ E.down a ⋙ r.rightZuckerman i := by
  have := D.down_exact a
  have := E.down_exact a
  exact RightDerived.projectionIsoOfLeftAdjoints r.zuckermanAdjunction
    s.zuckermanAdjunction (D.adjunction a) (E.adjunction a)
    ((compactSquare D E r s he hp hd).extendIso a).symm i

end ScalarCircle
end ABPTV
end ClassicalFPP
