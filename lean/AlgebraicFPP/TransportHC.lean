import SharedGK.Modules.Basic
import AlgebraicFPP.HCObject
import AlgebraicFPP.Symplectic.CoordinatePull

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open RationalComodule SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [rP : P.Presentation] {Q : GKCoordinates B h} [rQ : Q.Presentation]
  {a : A ≃ₐc[ℂ] B} {j : h ≃ₗ⁅ℂ⁆ g}
namespace Identifies
variable (u : Identifies P Q a j) (hB : AlgebraicPointsSeparate B)

open Langlands.HarishChandra ABPTV

/-- The pullback on the full Harish–Chandra subcategory. -/
def pullHC (X : HC.{0} rP.pair) : HC.{0} rQ.pair :=
  ⟨u.pull hB X.obj, (u.pull hB X.obj).isHC_iff.mpr
    (u.harishChandra hB (inCoordinates_hc rP X))⟩

theorem simple_pullHC (X : HC.{0} rP.pair) (hs : Simple X) : Simple (u.pullHC hB X) :=
  (inCoordinates_simple rQ _).mpr (u.irreducible hB ((inCoordinates_simple rP X).mp hs))

theorem pullHC_action (X : HC.{0} rP.pair) :
    (u.pullHC hB X).obj.lieAction = X.obj.lieAction.comp j.toLieHom := rfl

def pullCancel (hA : AlgebraicPointsSeparate A) (X : HC.{0} rQ.pair) :
    (u.pullHC hB (u.reverse.pullHC hA X)).obj ≅ X.obj :=
  (u.equivalence hB).counitIso.app X.obj

def pullIso {X Y : Representations.{0} P} (i : X ≅ Y) :
    u.pull hB X ≅ u.pull hB Y := (u.equivalence hB).functor.mapIso i

end Identifies
end ClassicalFPP.SectionTen
