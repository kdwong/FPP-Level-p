import ClassicalFPP.SectionFourPairDeterminantCharacter

/-! Matrix coordinates and the existing determinant differential of a finite pair representation. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
  (X : Representations P) {I : Type u} [Fintype I] [DecidableEq I]
  (E : X.V ≃ₗ[ℂ] (I → ℂ))

/-- The matrix Lie action in prescribed defining coordinates. -/
def matrixLieAction : g →ₗ⁅ℂ⁆ Matrix I I ℂ :=
  (LinearMap.toMatrixAlgEquiv' : Module.End ℂ (I → ℂ) ≃ₐ[ℂ] Matrix I I ℂ).toLieEquiv.toLieHom.comp
    ((E.conjAlgEquiv ℂ).toLieEquiv.toLieHom.comp X.action)

theorem matrixLieAction_apply (x : g) (v : X.V) :
    E (X.action x v) = (matrixLieAction X E x).mulVec (E v) := by
  change E (X.action x v) = Matrix.toLinAlgEquiv'
    (LinearMap.toMatrixAlgEquiv' (E.conjAlgEquiv ℂ (X.action x))) (E v)
  rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  change E (X.action x v) = E (X.action x (E.symm (E v)))
  rw [E.symm_apply_apply]

variable [FiniteDimensional ℂ X.V]

/-- The logarithmic differential of the existing determinant character. -/
def actionTrace : g →ₗ[ℂ] ℂ := (LinearMap.trace ℂ X.V).comp X.action.toLinearMap

theorem actionTrace_matrix (x : g) : actionTrace X x = (matrixLieAction X E x).trace := by
  let A := X.action x
  have he : E.conj A = (matrixLieAction X E x).toLin' := by
    change E.conj A = Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' (E.conjAlgEquiv ℂ A))
    rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
    rfl
  change LinearMap.trace ℂ X.V A = _
  rw [← LinearMap.trace_conj' A E, he, Matrix.trace_toLin'_eq]

/-- Rational invariance of the trace is the adjoint identity of the
already constructed determinant character. -/
theorem actionTrace_adjoint (x : g) :
    (actionTrace X).rTensor B (P.adjoint.coact x) = actionTrace X x ⊗ₜ[ℂ] (1 : B) := by
  let χ := pairDeterminantCharacter X 1
  have hχ : χ.differential.toLinearMap = actionTrace X := by
    apply LinearMap.ext
    intro y
    exact pairDeterminantCharacter_one_apply X y
  have he := χ.adjoint x
  change χ.differential.toLinearMap.rTensor B (P.adjoint.coact x) =
    χ.differential.toLinearMap x ⊗ₜ[ℂ] (1 : B) at he
  rwa [hχ] at he

end ClassicalFPP.Representations
