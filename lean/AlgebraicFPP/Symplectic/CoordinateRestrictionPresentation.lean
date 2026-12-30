import AlgebraicFPP.Symplectic.TranslatedPresentation

/-! Transport of a presentation along an isomorphism of compact
coordinate rings. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 330000

namespace ClassicalFPP.SectionFour

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] (P : GKCoordinates A g) [R : P.Presentation]

def coordinateRestrictionPresentation (φ : A →ₐc[ℂ] B) (ψ : B →ₐc[ℂ] A)
    (hψφ : ψ.comp φ = BialgHom.id ℂ A) (hφψ : φ.comp ψ = BialgHom.id ℂ B) :
    (coordinateRestrictedPair P φ).Presentation :=
  R.translated (BialgEquiv.ofBialgHom φ ψ hφψ hψφ)

end ClassicalFPP.SectionFour
