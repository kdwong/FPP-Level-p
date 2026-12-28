import ClassicalFPP.PairHomTensorEvaluation
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {A g M : Type*} [CommRing A] [Bialgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] [AddCommGroup M] [Module ℂ M]
  {P : GKCoordinates A g} [P.Presentation] (T X : Representations.{u} P)

/-- A surjective correspondence of multiplicity spaces does not change the
isotypic image of tensor evaluation. -/
theorem range_homTensorEvaluationAfter (F : M →ₗ[ℂ] (T ⟶ X))
    (hF : Function.Surjective F) :
    LinearMap.range (homTensorEvaluationAfter T X F) =
      LinearMap.range (homTensorEvaluation T X) := by
  apply le_antisymm
  · change LinearMap.range ((homTensorEvaluation T X).comp (F.rTensor T.V)) ≤ _
    exact LinearMap.range_comp_le_range _ _
  · rintro y ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := F.rTensor_surjective (Q := T.V) hF x
    exact ⟨z, by simp only [homTensorEvaluationAfter, LinearMap.comp_apply, hz]⟩

end ClassicalFPP.Representations
