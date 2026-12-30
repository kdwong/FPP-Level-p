import AlgebraicFPP.SpinChamberInduction
import AlgebraicFPP.Symplectic.InducedSelection
import ClassicalFPP.SectionFiveQuaternionicEvaluationProjectors

/-! Induction by stages along a fixed face of the positive chamber. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 620000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionFour SectionFive
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]

theorem OrdinaryVariation.evaluation_determines (V : OrdinaryVariation P E)
    (h : Function.Injective V.fibre) (t : Ray) :
    CompactEvaluationDetermines (V.member t) (V.evaluate t) := by
  intro W _ _ c
  let _ := c
  let _ := (V.member t).coaction
  intro i j he
  apply (V.reciprocity (V.χ t) V.Z c).injective
  let _ : TauCeti.Comodule ℂ V.B W :=
    TauCeti.Comodule.Corestrict V.N.parabolicData.compact.coordinate.toCoalgHom
  let _ := (pairCharacterTwist (V.χ t) (V.N.inflationFunctor.obj V.Z)).coaction
  apply TauCeti.Comodule.Hom.ext
  intro w
  exact h (he w)

attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

/-- The algebraic properties of induction by stages needed on a fixed face.
The inducing representation is a locally finite sum of simple summands,
as for the tempered representation of the Levi subgroup determined by
the vanishing roots. The character varies with the parameter. The
identification by stages respects evaluation. -/
structure TemperedStage (X : Ray → Representations.{0} P.pairCoordinates)
    (ev : ∀ t, (X t).V →ₗ[ℂ] E) where
  B : Type
  [ring : CommRing B]
  [hopf : HopfAlgebra ℂ B]
  l : Type
  [lie : LieRing l]
  [alg : LieAlgebra ℂ l]
  M : GKCoordinates B l
  [presentation : M.Presentation]
  N : OrdinaryInduction.NormalizedData P.pairCoordinates M
  χ : Ray → PairCharacter N.parabolicData.parabolicPair
  trivial : ∀ t, ((χ t).value : B) = 1
  Z : Representations.{0} M
  tempered : Z.LocallyFiniteSum
  eval : Z.V →ₗ[ℂ] E
  separates : CompactEvaluationDetermines Z eval
  stages : ∀ t, X t ≅ (N.parameterFunctor (χ t) P.preservesBracket).obj Z
  evaluation : ∀ t, eval.comp ((N.parameterEvaluation P.preservesBracket (χ t) Z).comp
    (Representations.linearMap (stages t).hom)) = ev t

namespace TemperedStage
attribute [instance] ring hopf lie alg presentation

variable {X : Ray → Representations.{0} P.pairCoordinates}
  {ev : ∀ t, (X t).V →ₗ[ℂ] E} (D : TemperedStage (P := P) X ev)

abbrev inductionAt (t : Ray) := D.N.parameterFunctor (D.χ t) P.preservesBracket

def partialEvaluation (t : Ray) : (X t).V →ₗ[ℂ] D.Z.V :=
  (D.N.parameterEvaluation P.preservesBracket (D.χ t) D.Z).comp
    (Representations.linearMap (D.stages t).hom)

def induce (q : D.Z ⟶ D.Z) (t : Ray) : X t ⟶ X t :=
  (D.stages t).hom ≫ (D.inductionAt t).map q ≫ (D.stages t).inv

theorem partial_induce (q : D.Z ⟶ D.Z) (t : Ray) (v : (X t).V) :
    D.partialEvaluation t (Representations.linearMap (D.induce q t) v) =
      Representations.linearMap q (D.partialEvaluation t v) :=
  stagedEvaluation_projector D.N P.preservesBracket (D.χ t) D.Z (D.stages t)
    LinearMap.id q (Representations.linearMap q) (fun _ ↦ rfl) (D.induce q t) rfl v

end TemperedStage
end ClassicalFPP.SectionSeven
