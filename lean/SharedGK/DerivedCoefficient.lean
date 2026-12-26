import SharedGK.ExactEvaluation

/-! The comparison in each degree of the derived compact functor. -/

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

open GKModule
variable {A B g : Type} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates A g} {Q : PairCoordinates B g}
  (E : P.toGKCoordinates.Presentation) (F : Q.toGKCoordinates.Presentation)
  (u : PairCoordinates.CompactRestriction P Q) (r : F.pair.CompactMap E.pair)
  (hu : ∀ k, E.point (r.hom k) = (F.point k).comp u.coordinate.toAlgHom)

local notation "T" => GKModule.presentation (P := P) E
local notation "S" => GKModule.presentation (P := Q) F

variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

def coefficientRightZuckerman (n : ℕ) :
    zuckermanDerived hP hQ u.coordinate.toCoalgHom.toLinearMap n ⋙ (T).functor ≅
      (S).functor ⋙ r.rightZuckerman n := by
  letI := enoughInjectives hQ
  letI : (T).functor.Additive := ⟨by intros; exact GK.hom_ext rfl⟩
  letI : (S).functor.Additive := ⟨by intros; exact GK.hom_ext rfl⟩
  letI : (T).functor.PreservesHomology := evaluation_exact (P := P) E
  letI : (S).functor.PreservesHomology := evaluation_exact (P := Q) F
  letI : (S).functor.PreservesInjectiveObjects := evaluation_preservesInjectives (P := Q) F
  exact RightDerived.projectionIso (zuckermanFunctor (Q := Q) hP u.coordinate.toCoalgHom.toLinearMap)
    (T).functor (S).functor (coefficientZuckerman E F u r hu hP) n

end ClassicalFPP.ABPTV
