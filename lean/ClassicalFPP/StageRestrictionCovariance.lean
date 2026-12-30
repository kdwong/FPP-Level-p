import ClassicalFPP.SectionFourWallInduction
import ClassicalFPP.LeviRestrictionDescent
import ClassicalFPP.OrdinaryCompactLeviRestriction

/-! Covariance and naturality of evaluation in stages. -/

noncomputable section

open CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 180000

namespace ClassicalFPP.SectionFour

variable {A B g l : Type} [CommRing A] [CommRing B] [HopfAlgebra ℂ A] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]
    {X : Representations.{0} P} {Y : Representations.{0} Q}

open OrdinaryInduction

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


variable {N : NormalizedData P Q} {hP : EnvelopingCoaction.PreservesBracket P.adjoint}
    {χ : PairCharacter N.parabolicData.parabolicPair}
    {R : X.V →ₗ[ℂ] Y.V}

theorem IsStageRestriction.compact (h : IsStageRestriction N hP χ (X := X) (U := Y) R)
    (hχ : (χ.value : B) = 1) (k : B →ₐ[ℂ] ℂ) (v : X.V) :
    atPoint k Y.coaction (R v) =
      R (atPoint (k.comp N.parabolicData.compact.coordinate.toAlgHom) X.coaction v) := by
  obtain ⟨e, rfl⟩ := h
  rw [LinearMap.comp_apply, N.parameterEvaluation_atPoint hP χ Y hχ, morphism_at_point]
  rfl

theorem IsStageRestriction.lie (h : IsStageRestriction N hP χ (X := X) (U := Y) R)
    (hs : Function.Surjective N.parabolicData.projection)
    (y : l) : ∃ (z : g) (a : ℂ), ∀ v,
      R (X.action z v) = Y.action y (R v) + a • R v := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨z, rfl⟩ := hs y
  refine ⟨z.val, N.halfDensity.differential z + χ.differential z, fun v ↦ ?_⟩
  let V := (N.parameterFunctor χ hP).obj Y
  have he : Representations.linearMap e.hom (X.action z.val v) =
      V.action z.val (Representations.linearMap e.hom v) :=
    (Representations.morphism_intertwines e.hom).1 z.val v
  rw [LinearMap.comp_apply, he]
  exact N.parameterEvaluation_action hP χ Y z _

theorem IsStageRestriction.surjective (h : IsStageRestriction N hP χ (X := X) (U := Y) R)
    (hs : Function.Surjective (N.parameterEvaluation hP χ Y)) :
    Function.Surjective R := by
  obtain ⟨e, rfl⟩ := h
  apply hs.comp
  intro v
  exact ⟨Representations.linearMap e.inv v,
    LinearMap.congr_fun (congrArg Representations.linearMap e.inv_hom_id) v⟩

/-- Conjugation of a morphism induced from the smaller Levi. -/
def inducedThroughStage (N : NormalizedData P Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    {X : Representations.{0} P} {U : Representations.{0} Q}
    (e : X ≅ (N.parameterFunctor χ hP).obj U) (p : U ⟶ U) : X ⟶ X :=
  e.hom ≫ (N.parameterFunctor χ hP).map p ≫ e.inv

theorem inducedThroughStage_evaluation
    (e : X ≅ (N.parameterFunctor χ hP).obj Y) (p : Y ⟶ Y)
    (he : (N.parameterEvaluation hP χ Y).comp (Representations.linearMap e.hom) = R)
    (v : X.V) :
    R (Representations.linearMap (inducedThroughStage N hP χ e p) v) = Representations.linearMap p (R v) := by
  subst R
  let a := Representations.linearMap ((N.parameterFunctor χ hP).map p) (Representations.linearMap e.hom v)
  have hev : Representations.linearMap e.hom (Representations.linearMap e.inv a) = a :=
    LinearMap.congr_fun (congrArg Representations.linearMap e.inv_hom_id) a
  exact (congrArg (N.parameterEvaluation hP χ Y) hev).trans
    (LinearMap.congr_fun (N.parameterEvaluation_map hP χ Y p) (Representations.linearMap e.hom v))

end ClassicalFPP.SectionFour
