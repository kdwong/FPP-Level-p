import ClassicalFPP.SectionTenPairIdentification

/-! Isomorphisms after changing the coordinates of an algebraic pair. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen
open RationalComodule SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  {a : A ≃ₐc[ℂ] B} {j : h ≃ₗ⁅ℂ⁆ g}

/-- Two modules which become isomorphic in the same coordinates are
already isomorphic on the original pair. -/
def Identifies.recoverIso (u : Identifies P Q a j) (hB : AlgebraicPointsSeparate B)
    {X Y : Representations.{0} P} (f : u.pull hB X ≅ u.pull hB Y) : X ≅ Y :=
  let E := u.equivalence hB
  E.unitIso.app X ≪≫ E.inverse.mapIso (show E.functor.obj X ≅ E.functor.obj Y from f) ≪≫
    (E.unitIso.app Y).symm

end ClassicalFPP.SectionTen
