import ClassicalFPP.HarishChandraSubquotients
import SharedGK.Subquotients.SubquotientCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacters

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A l : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A l} [R : P.Presentation]
  {χ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ l) →ₐ[ℂ] ℂ}

theorem morphism_enveloping {X Y : Representations.{0} P} (f : X ⟶ Y)
    (a : UniversalEnvelopingAlgebra ℂ l) (x : X.V) :
    GK.linear f ((UniversalEnvelopingAlgebra.lift ℂ X.lieAction) a x) =
      (UniversalEnvelopingAlgebra.lift ℂ Y.lieAction) a (GK.linear f x) := by
  letI := X.envelopingModule
  letI := Y.envelopingModule
  exact (Representations.envelopingLinearMap
    (Representations.morphism_intertwines (P := P) f)).map_smul a x

/-- The scalar action of the center passes to all algebraic subquotients,
including subquotients of modules that are not finitely generated. -/
theorem subquotient_infinitesimalCharacter {X Y : Representations.{0} P}
    (h : GK.IsSubquotient Y X) (hχ : HasInfinitesimalCharacter X.lieAction χ) :
    HasInfinitesimalCharacter Y.lieAction χ := by
  obtain ⟨S,i,q,hi,hq⟩ := h
  have hS : HasInfinitesimalCharacter S.lieAction χ :=
    hχ.of_injective (GK.linear i) (GK.injective i) (morphism_enveloping (P := P) i)
  exact hS.of_surjective (GK.linear q) (GK.surjective q) (morphism_enveloping (P := P) q)

end ClassicalFPP.ABPTV
