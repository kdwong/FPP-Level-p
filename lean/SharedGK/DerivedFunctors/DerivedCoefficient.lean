import SharedGK.Modules.Basic
import SharedGK.Comparison.CanonicalZuckerman

/-! The comparison in each degree of the derived compact functor. -/

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

open Representations
variable {A B g : Type} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} {Q : GKCoordinates B g}
  (E : P.Presentation) (F : Q.Presentation)
  (u : GKCoordinates.CompactRestriction P Q) (r : F.pair.CompactMap E.pair)
  (hu : ∀ k, E.point (r.hom k) = (F.point k).comp u.coordinate.toAlgHom)

variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

def coefficientRightZuckerman (n : ℕ) :
    letI := E
    letI := F
    zuckermanDerived hP hQ u.coordinate.toCoalgHom.toLinearMap n ≅ r.rightZuckerman n := by
  letI := E
  letI := F
  exact deriveRightIso (coefficientZuckerman E F u r hu hP) n

end ClassicalFPP.ABPTV
