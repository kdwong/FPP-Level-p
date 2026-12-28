import ClassicalFPP.PairHomTensorRange
import ClassicalFPP.CompactZuckermanComputation
import ClassicalFPP.CompactMultiplicity

noncomputable section

open CategoryTheory TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {A g : Type u} [CommRing A] [Bialgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
  (T X : Representations.{u} P)

/-- For a full compact algebraic pair, pair-morphism evaluation and rational
comodule evaluation have the same image. -/
theorem range_homTensorEvaluation_eq_rationalEvaluation
    (hfull : Function.Surjective P.inclusion) :
    letI := T.coaction
    letI := X.coaction
    LinearMap.range (homTensorEvaluation T X) =
      LinearMap.range (RationalComodule.evaluation (A := A) (U := T.V) (V := X.V)) := by
  letI := T.coaction
  letI := X.coaction
  letI : AddCommGroup (TauCeti.Comodule.Hom ℂ A T.V X.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  let E := fullCompactHomEquiv hfull T X
  let F : (TauCeti.Comodule.Hom ℂ A T.V X.V) →ₗ[ℂ] (T ⟶ X) := E.symm.toLinearMap
  have hF : Function.Surjective F := E.symm.surjective
  have heq : homTensorEvaluationAfter (M := TauCeti.Comodule.Hom ℂ A T.V X.V) T X F =
      RationalComodule.evaluation (A := A) (U := T.V) (V := X.V) := by
    apply TensorProduct.ext'
    intro f t
    rfl
  calc
    LinearMap.range (homTensorEvaluation T X) =
        LinearMap.range (homTensorEvaluationAfter
          (M := TauCeti.Comodule.Hom ℂ A T.V X.V) T X F) :=
      (range_homTensorEvaluationAfter T X F hF).symm
    _ = _ := congrArg LinearMap.range heq

/-- The compact pair tensor evaluation is precisely the sum of the images
of all rational intertwiners from the prescribed compact type. -/
theorem range_homTensorEvaluation_eq_iSup
    (hfull : Function.Surjective P.inclusion) :
    letI := T.coaction
    letI := X.coaction
    LinearMap.range (homTensorEvaluation T X) =
      ⨆ f : Hom ℂ A T.V X.V, LinearMap.range f.toLinearMap := by
  letI := T.coaction
  letI := X.coaction
  exact (range_homTensorEvaluation_eq_rationalEvaluation T X hfull).trans
    RationalComodule.range_evaluation

end ClassicalFPP.Representations
