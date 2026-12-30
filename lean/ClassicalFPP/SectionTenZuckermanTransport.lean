import ClassicalFPP.SectionTenPairIdentification
import ClassicalFPP.ZuckermanProduct

/-! The derived Zuckerman functor and an isomorphism of compact restriction diagrams. -/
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

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  {a : A ≃ₐc[ℂ] B} {j : h ≃ₗ⁅ℂ⁆ g}

namespace Identifies
open Representations
variable (u : Identifies P Q a j) (hB : AlgebraicPointsSeparate B)
  {A' B' : Type} [CommRing A'] [HopfAlgebra ℂ A']
  [CommRing B'] [HopfAlgebra ℂ B'] {P' : GKCoordinates A' g} [P'.Presentation] {Q' : GKCoordinates B' h} [Q'.Presentation]
  (r : GKCoordinates.CompactRestriction P P') (s : GKCoordinates.CompactRestriction Q Q')
  (b : A' ≃ₐc[ℂ] B') (he : b.toBialgHom.comp r.coordinate = s.coordinate.comp a.toBialgHom)

/-- Inducing after identifying the compact groups agrees with first
inducing and then identifying the ambient pairs. -/
def derived (v : Identifies P' Q' b j) (hB' : AlgebraicPointsSeparate B')
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hP' : EnvelopingCoaction.PreservesBracket P'.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hQ' : EnvelopingCoaction.PreservesBracket Q'.adjoint)
    (n : ℕ) (X : Representations.{0} P') :
    u.pull hB ((zuckermanDerived hP hP' r.coordinate.toCoalgHom.toLinearMap n).obj X) ≅
      (zuckermanDerived hQ hQ' s.coordinate.toCoalgHom.toLinearMap n).obj (v.pull hB' X) :=
  (zuckermanDerivedIsoOfPairEquivalences r s (u.equivalence hB) (v.equivalence hB')
    (u.square hB r s b he v hB') hP hP' hQ hQ' n).app X

end Identifies
end ClassicalFPP.SectionTen
