import SharedGK.CoefficientRestriction

/-! Exactness of evaluation on the points of a Harish–Chandra pair. -/

noncomputable section
open CategoryTheory Langlands.HarishChandra

namespace ClassicalFPP.GKModule

variable {A g : Type} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g} (R : P.toGKCoordinates.Presentation)

local notation "E" => presentation (P := P) R

theorem evaluation_exact : (presentation.{0} (P := P) R).functor.PreservesHomology := by
  let _ : (E).functor.Additive := ⟨by intros; exact GK.hom_ext rfl⟩
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

theorem evaluation_preservesInjectives :
    (presentation.{0} (P := P) R).functor.PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (E).symm.toAdjunction

end ClassicalFPP.GKModule
