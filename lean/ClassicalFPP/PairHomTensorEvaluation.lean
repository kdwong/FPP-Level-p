import ClassicalFPP.PairCategory

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.GKModule

universe u

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : PairCoordinates A g}

/-- Evaluation of an equivariant map on a vector in its source, extended
linearly from pure tensors. -/
def homTensorEvaluation (T X : GKModule.{u} P) :
    (T ⟶ X) ⊗[ℂ] T.V →ₗ[ℂ] X.V :=
  TensorProduct.lift
    { toFun := fun f ↦ linearMap f
      map_add' := by intros; simp only [linearMap_add]
      map_smul' := by intros; simp only [linearMap_smul, RingHom.id_apply] }

@[simp] theorem homTensorEvaluation_tmul (T X : GKModule.{u} P)
    (f : T ⟶ X) (t : T.V) :
    homTensorEvaluation T X (f ⊗ₜ[ℂ] t) = linearMap f t := rfl

/-- Evaluation after a linear correspondence from a multiplicity space. -/
def homTensorEvaluationAfter {M : Type*} [AddCommGroup M] [Module ℂ M]
    (T X : GKModule.{u} P) (F : M →ₗ[ℂ] (T ⟶ X)) :
    M ⊗[ℂ] T.V →ₗ[ℂ] X.V :=
  (homTensorEvaluation T X).comp (F.rTensor T.V)

@[simp] theorem homTensorEvaluationAfter_tmul {M : Type*}
    [AddCommGroup M] [Module ℂ M] (T X : GKModule.{u} P)
    (F : M →ₗ[ℂ] (T ⟶ X)) (m : M) (t : T.V) :
    homTensorEvaluationAfter T X F (m ⊗ₜ[ℂ] t) = linearMap (F m) t := rfl

end ClassicalFPP.GKModule
