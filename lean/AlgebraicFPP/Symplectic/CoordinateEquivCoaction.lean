import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.NormalizedParabolicCoaction

/-! Compact coactions under coordinate equivalence. -/

noncomputable section
open CategoryTheory TauCeti.Comodule LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {B C g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    (P : GKCoordinates B g) (Q : GKCoordinates C h) [P.Presentation] [Q.Presentation]
    (hC : AlgebraicPointsSeparate C) (a : B ≃ₐc[ℂ] C) (b : h ≃ₗ⁅ℂ⁆ g)
    (hi : ∀ t, b (Q.inclusion t) = P.inclusion (coordinateTangentMap a.toBialgHom t))
    (ha : ∀ (p : C →ₐ[ℂ] ℂ) (x : h),
      b (atPoint p Q.adjoint x) = atPoint (p.comp a.toAlgEquiv.toAlgHom) P.adjoint (b x))

theorem pairCoordinateEquivalenceOfIso_coaction (X : Representations.{u} P) :
    ((pairCoordinateEquivalenceOfIso P Q hC a b hi ha).functor.obj X).coaction =
      corestrictRationalComodule a.toBialgHom.toCoalgHom X.coaction :=
  pairCoordinateTransport_coaction P Q a.toBialgHom b.toLieHom hi ha hC X

theorem pairCoordinateEquivalenceOfIso_coact (X : Representations.{u} P) :
    ((pairCoordinateEquivalenceOfIso P Q hC a b hi ha).functor.obj X).coact =
      (LinearMap.lTensor X.V a.toBialgHom.toLinearMap).comp X.coact := by
  unfold Representations.coact
  rw [pairCoordinateEquivalenceOfIso_coaction] <;> rfl

end ClassicalFPP.SectionFour
