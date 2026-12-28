import ClassicalFPP.AlgebraicHermitianScalarUniqueness

noncomputable section
open ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]

/-- Complex conjugation preserves the finite multiplicities of rational compact types. -/
theorem finite_hom_conjugateModule (X : Representations.{u} P)
    (hB : AlgebraicPointsSeparate B) (γ : PairConjugation P)
    {T : Type u} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (c : TauCeti.Comodule ℂ B T)
    (hfin : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (a : TauCeti.Comodule ℂ B U), letI := a; letI := X.coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B U X.V)) :
    letI := c
    letI := (conjugateModule X γ hB).coaction
    Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B T (conjugateModule X γ hB).V) := by
  rw [conjugateModule_coaction]
  exact finite_hom_conjugate_of_finiteMultiplicity γ.coordinate hB X.coaction c hfin


end ClassicalFPP.Representations
