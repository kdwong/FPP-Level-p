import ClassicalFPP.RationalInducedPair

noncomputable section

open scoped TensorProduct
open Langlands.RealCoveringGroups TauCeti.Comodule

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe g v


variable {B : Type*} {𝔤 : Type g} [CommRing B] [Bialgebra ℂ B]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤] (k : LieSubalgebra ℂ 𝔤)

variable (P : GKCoordinates B 𝔤) [P.Presentation] (Q : GKCoordinates B k) [Q.Presentation]
  (Z : Representations.{v} Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (k.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp k.incl.toLinearMap)

/-- On the balanced tensor quotient the infinitesimal compact action
is multiplication by the image of the compact Lie algebra in the
universal enveloping algebra. -/
theorem pairModule_tangent
    (hinc : k.incl.comp Q.inclusion = P.inclusion)
    (hder : letI := P.adjoint
      ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : 𝔤),
        coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
    (D : AlgebraicGroupLieAlgebra ℂ B) (z : compactLieInducedModule k Z.action) :
    UniversalEnvelopingAlgebra.ι ℂ (P.inclusion D) • z =
      LinearMap.tensorComponent (tangentFunctional B D)
        ((pairModule k P Q Z hP hi hinc hder).coact z) := by
  let X := pairModule k P Q Z hP hi hinc hder
  exact LinearMap.congr_fun (X.differential D) z

end ClassicalFPP.RationalInduction
