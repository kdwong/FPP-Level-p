import ClassicalFPP.PrescribedMultiplicityOneQuotients
import ClassicalFPP.RationalFirstLevel

noncomputable section

open CategoryTheory
namespace ClassicalFPP.Representations

universe u v

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

/-- The long-operator image and the prescribed irreducible quotient are
identified by an isomorphism commuting with the original quotient map. -/
theorem exists_prescribedQuotientIso_of_longImage {X W J : Representations.{u} P}
    (a : X ⟶ W) (q : X ⟶ J) (hq : Function.Surjective (linearMap q))
    (hJ : J.IsIrreducible) (ha : (intertwinerImage a).IsIrreducible)
    (hred : RationalComodule.IsLinearlyReductive.{u} A)
    {T : Type v} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ A T)
    (hJ' : letI := c; letI := J.coaction
      ∃ f : TauCeti.Comodule.Hom ℂ A T J.V, f.toLinearMap ≠ 0)
    (ha' : letI := c; letI := (intertwinerImage a).coaction
      ∃ f : TauCeti.Comodule.Hom ℂ A T (intertwinerImage a).V, f.toLinearMap ≠ 0)
    (hm : letI := c; letI := X.coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A T X.V) = 1) :
    ∃ e : intertwinerImage a ≅ J, intertwinerToImage a ≫ e.hom = q :=
  exists_iso_of_irreducible_quotients_of_compact_multiplicity_one
    (intertwinerToImage a) q (intertwinerToImage_surjective a) hq ha hJ hred c ha' hJ' hm

end ClassicalFPP.Representations
