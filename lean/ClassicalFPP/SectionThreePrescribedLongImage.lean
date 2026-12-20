import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.CompactMultiplicityOneQuotients
import ClassicalFPP.RationalFirstLevel

noncomputable section

open CategoryTheory TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.PairModule

universe u

variable {A₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {P : AlgebraicPair (ℂ ⊗[ℝ] A₀) g}

local notation "A" => ℂ ⊗[ℝ] A₀

/-- The long-operator image and the prescribed irreducible quotient are
identified by an isomorphism commuting with the original quotient map. -/
theorem exists_prescribedQuotientIso_of_longImage {X W J : PairModule.{u} P}
    (a : X ⟶ W) (q : X ⟶ J) (hq : Function.Surjective (linearMap q))
    (hJ : J.IsIrreducible) (ha : (intertwinerImage a).IsIrreducible)
    (hred : RationalComodule.IsLinearlyReductive.{u} A) (δ : CompactType A₀)
    (hδJ : δ.Occurs J.coaction) (hδa : δ.Occurs (intertwinerImage a).coaction)
    (hm : letI := δ.action; letI := X.coaction
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) X.V) = 1) :
    ∃ E : intertwinerImage a ≅ J, intertwinerToImage a ≫ E.hom = q :=
  exists_iso_of_irreducible_quotients_of_compact_multiplicity_one
    (intertwinerToImage a) q (intertwinerToImage_surjective a) hq ha hJ hred δ.action hδa hδJ hm

end ClassicalFPP.PairModule
