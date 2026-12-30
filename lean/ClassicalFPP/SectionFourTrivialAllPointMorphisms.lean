import ClassicalFPP.SectionThreeAlgebraicForwardCocycle

noncomputable section

open CategoryTheory Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- A pair morphism intertwines the actions of all algebraic compact points. -/
def restrictMorphismToAllPoints
    {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {X Y : Representations.{0} P} (f : X ⟶ Y) :
    (pointRepresentation X.coaction).IntertwiningMap (pointRepresentation Y.coaction) := by
  letI : Group (WithConv (A →ₐ[ℂ] ℂ)) := AlgHom.convGroup
  exact Representations.restrictMorphism (P := P) (X := X) (Y := Y)
    (MonoidHom.id (WithConv (A →ₐ[ℂ] ℂ))) f

/-- Injectivity of the map on compact multiplicities follows from injectivity
at all algebraic compact points when the given points separate coordinates. -/
theorem compactMultiplicity_injective_of_pointMorphism
    {A g K U : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    [Group K] [AddCommGroup U] [Module ℂ U] {P : GKCoordinates A g} [P.Presentation]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (hκ : SeparatingPointFamily (fun k ↦ (κ k).ofConv))
    (τ : TauCeti.Comodule ℂ A U) {X Y : Representations.{0} P} (f : X ⟶ Y)
    (hf : Function.Injective (IntertwiningMap.llcomp (pointRepresentation τ)
      (pointRepresentation X.coaction) (pointRepresentation Y.coaction)
      (restrictMorphismToAllPoints f))) :
    Function.Injective (Representations.compactMultiplicityMap κ ((pointRepresentation τ).comp κ) f) :=
  AlgebraicKnappSteinFamily.compactMultiplicity_injective_of_all_points κ hκ τ
    (X := X) (Y := Y) f hf

end ClassicalFPP.SectionFour
