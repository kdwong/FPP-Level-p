import ClassicalFPP.LinearAdjointDetection
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! Compact tensor evaluation from the actual highest coefficient of a quotient. -/

noncomputable section
open scoped TensorProduct InnerProductSpace
set_option autoImplicit false

namespace ClassicalFPP

variable {P U Z T : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup Z] [Module ℂ Z]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]

/-- Evaluation of the split coefficient on the first factor and of the
actual inducing map on the second factor. -/
def tensorFunctionalEvaluation (z : P) (f : U →ₗ[ℂ] Z) : P ⊗[ℂ] U →ₗ[ℂ] Z :=
  (TensorProduct.lid ℂ Z).toLinearMap.comp (TensorProduct.map (innerₛₗ ℂ z) f)

/-- A highest coefficient descending through the inducing quotient computes
the prescribed pure-tensor Hermitian coefficient of compact evaluation. -/
theorem tensorFunctionalEvaluation_coefficient (z : P) (v : U)
    (f : U →ₗ[ℂ] Z) (l : Z →ₗ[ℂ] ℂ)
    (hl : ∀ u : U, l (f u) = ⟪v, u⟫_ℂ) (w : P ⊗[ℂ] U) :
    l (tensorFunctionalEvaluation z f w) = ⟪z ⊗ₜ[ℂ] v, w⟫_ℂ := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, inner_add_right, ha, hb]
  | tmul a b =>
    change l (⟪z, a⟫_ℂ • f b) = ⟪z ⊗ₜ[ℂ] v, a ⊗ₜ[ℂ] b⟫_ℂ
    rw [map_smul, hl, TensorProduct.inner_tmul, smul_eq_mul]

/-- A nonzero Cartan projection of the split tensor gives an explicit
vector on which the original compact evaluation is nonzero. -/
theorem tensorFunctionalEvaluation_detects_adjoint_image
    (z : P) (v : U) (f : U →ₗ[ℂ] Z) (l : Z →ₗ[ℂ] ℂ)
    (hl : ∀ u : U, l (f u) = ⟪v, u⟫_ℂ)
    (q : P ⊗[ℂ] U →ₗ[ℂ] T) (hq : q (z ⊗ₜ[ℂ] v) ≠ 0) :
    tensorFunctionalEvaluation z f (q.adjoint (q (z ⊗ₜ[ℂ] v))) ≠ 0 := by
  apply linearMap_detects_adjoint_image_of_functional
    (tensorFunctionalEvaluation z f) q (z ⊗ₜ[ℂ] v) l 1 one_ne_zero ?_ hq
  intro w
  exact (tensorFunctionalEvaluation_coefficient z v f l hl w).trans (one_mul _).symm

end ClassicalFPP
