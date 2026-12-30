import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleExtensionSquare
import AlgebraicFPP.ScalarCircleAdjunction
import SharedGK.LieInduction.Stable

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

variable {H : HarishChandraPair K g} {Q : HarishChandraPair J l} {n : ℕ}
  {U : LieSubalgebra ℂ g} {V : LieSubalgebra ℂ l}
  (h : H.Stable U) (h' : Q.Stable V)
  (D : DeterminantPair H Q n) (E : DeterminantPair h.pair h'.pair n)
  (he : ∀ k t, E.q (k,t) = D.q (k,t))
  (hp : ∀ x : V, D.p x = (E.p x : g)) (hd : ∀ x : V, D.d x = E.d x)

def lieSquare : Square D E where
  smallK := MonoidHom.id _
  largeK := MonoidHom.id _
  smallLie := U.incl
  largeLie := V.incl
  small_pair X := (h.restrict.obj X).isGK
  large_pair X := (h'.restrict.obj X).isGK
  group := he
  projection := hp
  degree := hd

/-- Scalar character restriction commutes with coinduction from an
invariant Lie subalgebra containing the scalar summand. -/
def coinduction [NeZero n] (a : ℕ) :
    h'.coinduce ⋙ D.down a ≅ E.down a ⋙ h.coinduce :=
  Adjunction.rightAdjointUniq
    (((D.adjunction a).comp h'.coinductionAdjunction).ofNatIsoLeft
      ((lieSquare h h' D E he hp hd).extendIso a).symm)
    (h.coinductionAdjunction.comp (E.adjunction a))

end ScalarCircle
end ABPTV
end ClassicalFPP
