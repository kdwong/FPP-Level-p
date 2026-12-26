import ClassicalFPP.SymplecticMatrixFrame
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Complex.Basic

/-! Preservation of a Hermitian matrix under a prescribed defining coordinate equivalence. -/

noncomputable section
open Matrix
set_option autoImplicit false
set_option Elab.async false

namespace ClassicalFPP

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- A matrix preserves the form $\overline v^{\mathsf T}Hw$ precisely when
its conjugate transpose satisfies the usual matrix equation. -/
theorem matrix_preserves_hermitian_iff (H X : Matrix n n ℂ) :
    X.conjTranspose * H * X = H ↔
      ∀ v w, star (X.mulVec v) ⬝ᵥ H.mulVec (X.mulVec w) = star v ⬝ᵥ H.mulVec w := by
  have hm (v w : n → ℂ) :
      star (X.mulVec v) ⬝ᵥ H.mulVec (X.mulVec w) =
        star v ⬝ᵥ (X.conjTranspose * H * X).mulVec w := by
    simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  constructor
  · intro h v w
    rw [hm, h]
  · intro h
    apply Matrix.toBilin'.injective
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    simp only [Matrix.toBilin'_apply']
    have hv := h (star v) w
    rw [hm] at hv
    simpa only [star_star] using hv

/-- The preservation equation is unchanged by the specified linear
isometry, using conjugation by that same equivalence on every matrix. -/
theorem matrixFrameAlgEquiv_preserves_hermitian_iff
    (H : Matrix n n ℂ) (K : Matrix p p ℂ) (e : (n → ℂ) ≃ₗ[ℂ] (p → ℂ))
    (he : ∀ v w, star (e v) ⬝ᵥ K.mulVec (e w) = star v ⬝ᵥ H.mulVec w)
    (X : Matrix n n ℂ) :
    (matrixFrameAlgEquiv e X).conjTranspose * K * matrixFrameAlgEquiv e X = K ↔
      X.conjTranspose * H * X = H := by
  rw [matrix_preserves_hermitian_iff, matrix_preserves_hermitian_iff]
  constructor
  · intro h v w
    rw [← he (X.mulVec v) (X.mulVec w), ← he v w,
      matrixFrameAlgEquiv_action, matrixFrameAlgEquiv_action, h]
  · intro h v w
    obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨w, rfl⟩ := e.surjective w
    rw [← matrixFrameAlgEquiv_action, ← matrixFrameAlgEquiv_action, he, he, h]

end ClassicalFPP
