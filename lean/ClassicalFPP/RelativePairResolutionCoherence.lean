import ClassicalFPP.RelativePairCoefficients

noncomputable section

open CategoryTheory WithConv ClassicalFPP.RationalComodule

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      TauCeti.Comodule.coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (hred : IsLinearlyReductive.{u} B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

/-- For a finite coefficient, the two established standard relative
projective resolutions agree, including their actual augmentations. -/
theorem relativePairProjectiveResolutionTensor_eq_arbitrary :
    relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred T =
      relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ T l hl h₁ := by
  rfl

end ClassicalFPP.LieCochain
