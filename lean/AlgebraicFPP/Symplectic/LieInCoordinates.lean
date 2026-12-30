import AlgebraicFPP.Symplectic.CoordinateCoinduction
import ClassicalFPP.LieRestrictionCoinduction

/-! The evaluation property of rational Lie coinduction in block coordinates. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen.Identifies
open RationalComodule SectionFour Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  {a : A ≃ₐc[ℂ] B} {j : h ≃ₗ⁅ℂ⁆ g}


open RationalCoinduction

variable (u : Identifies P Q a j) (hB : AlgebraicPointsSeparate B)
    {p : LieSubalgebra ℂ g} {q : LieSubalgebra ℂ h}
    {P' : GKCoordinates A p} [P'.Presentation] {Q' : GKCoordinates B q} [Q'.Presentation]
    (ip : p.incl.comp P'.inclusion = P.inclusion)
    (ap : (p.incl.toLinearMap.rTensor A).comp P'.adjoint.coact =
      P.adjoint.coact.comp p.incl.toLinearMap)
    (l : q ≃ₗ⁅ℂ⁆ p) (hl : ∀ x : q, j x.val = (l x).val)

include hl in
theorem coinduced_in_coordinates (v : Identifies P' Q' a l)
    (hp : EnvelopingCoaction.PreservesBracket P.adjoint)
    (Z : Representations.{0} P') :
    IsCoinduced q.incl (v.pull hB Z)
      (u.pull hB ((lieCoinductionFunctor p P P' hp ap ip).obj Z)) :=
  u.pull_coinduced hB v (inferInstance : P.Presentation).separates p.incl q.incl hl
    (isCoinduced.{0,0,0} (P := P) p Z hp)

end ClassicalFPP.SectionTen.Identifies
