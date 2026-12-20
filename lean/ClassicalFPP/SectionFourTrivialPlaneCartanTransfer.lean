import ClassicalFPP.SectionFourPlaneHighestWeight

noncomputable section

open LieAlgebra LieModule

set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

/-- Anticommutation with the compact Cartan element is preserved by an
equivalence intertwining the Cartan actions and the two reflections. -/
theorem planeCartan_anti_of_equiv
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [LieRingModule compactLie U] [LieRingModule compactLie W]
    (E : U ≃ₗ[ℂ] W) (R : U → U) (R' : W → W)
    (hE : ∀ u, E (R u) = R' (E u))
    (hCartan : ∀ u, E ⁅cartanH,u⁆ = ⁅cartanH,E u⁆)
    (hR' : ∀ w, R' ⁅cartanH,w⁆ = -⁅cartanH,R' w⁆) (u : U) :
    R ⁅cartanH,u⁆ = -⁅cartanH,R u⁆ := by
  apply E.injective
  calc
    E (R ⁅cartanH,u⁆) = R' (E ⁅cartanH,u⁆) := hE _
    _ = R' ⁅cartanH,E u⁆ := congrArg R' (hCartan u)
    _ = -⁅cartanH,R' (E u)⁆ := hR' _
    _ = -⁅cartanH,E (R u)⁆ := congrArg (fun w : W ↦ -⁅cartanH,w⁆) (hE u).symm
    _ = -(E ⁅cartanH,R u⁆) := congrArg Neg.neg (hCartan (R u)).symm
    _ = E (-⁅cartanH,R u⁆) := (map_neg E _).symm

end ClassicalFPP.SectionFour.RealPlane
