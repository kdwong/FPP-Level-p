import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Symplectic groups under an isometry of their defining bilinear forms. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace ClassicalFPP

variable {R n p : Type*} [CommRing R]
  [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- Conjugation of all matrices by a specified linear coordinate equivalence. -/
def matrixFrameAlgEquiv (e : (n → R) ≃ₗ[R] (p → R)) :
    Matrix n n R ≃ₐ[R] Matrix p p R :=
  Matrix.toLinAlgEquiv'.trans ((e.conjAlgEquiv R).trans LinearMap.toMatrixAlgEquiv')

theorem matrixFrameAlgEquiv_action (e : (n → R) ≃ₗ[R] (p → R))
    (X : Matrix n n R) (v : n → R) :
    e (X.mulVec v) = (matrixFrameAlgEquiv e X).mulVec (e v) := by
  change e (X.mulVec v) = Matrix.toLinAlgEquiv'
    (LinearMap.toMatrixAlgEquiv' (e.conjAlgEquiv R (Matrix.toLinAlgEquiv' X))) (e v)
  rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  change e (X.mulVec v) = e (X.mulVec (e.symm (e v)))
  rw [e.symm_apply_apply]

private theorem symplectic_mem_iff_preserves_bilin (X : Matrix (n ⊕ n) (n ⊕ n) R) :
    X ∈ Matrix.symplecticGroup n R ↔
      ∀ v w, Matrix.toBilin' (Matrix.J n R) (X.mulVec v) (X.mulVec w) =
        Matrix.toBilin' (Matrix.J n R) v w := by
  rw [SymplecticGroup.mem_iff', ← Matrix.toBilin'.injective.eq_iff,
    ← Matrix.toBilin'_comp]
  constructor
  · intro h v w
    exact congrArg (fun B : LinearMap.BilinForm R (n ⊕ n → R) ↦ B v w) h
  · intro h
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    exact h v w

variable (e : (n ⊕ n → R) ≃ₗ[R] (p ⊕ p → R))
  (he : ∀ v w, Matrix.toBilin' (Matrix.J p R) (e v) (e w) =
    Matrix.toBilin' (Matrix.J n R) v w)

include he

/-- Preservation of the symplectic form is invariant under the specified
linear isometry, for every defining matrix. -/
theorem matrixFrameAlgEquiv_mem_symplectic_iff (X : Matrix (n ⊕ n) (n ⊕ n) R) :
    matrixFrameAlgEquiv e X ∈ Matrix.symplecticGroup p R ↔
      X ∈ Matrix.symplecticGroup n R := by
  rw [symplectic_mem_iff_preserves_bilin, symplectic_mem_iff_preserves_bilin]
  constructor
  · intro h v w
    rw [← he (X.mulVec v) (X.mulVec w), ← he v w,
      matrixFrameAlgEquiv_action, matrixFrameAlgEquiv_action, h]
  · intro h v w
    obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨w, rfl⟩ := e.surjective w
    rw [← matrixFrameAlgEquiv_action, ← matrixFrameAlgEquiv_action, he, he, h]

/-- The same defining coordinate equivalence identifies the two symplectic
groups, using conjugation on every group element. -/
def symplecticMatrixFrameEquiv : Matrix.symplecticGroup n R ≃* Matrix.symplecticGroup p R where
  toFun X := ⟨matrixFrameAlgEquiv e X.val,
    (matrixFrameAlgEquiv_mem_symplectic_iff e he X.val).mpr X.property⟩
  invFun Y := ⟨(matrixFrameAlgEquiv e).symm Y.val,
    (matrixFrameAlgEquiv_mem_symplectic_iff e he _).mp
      (by simpa only [AlgEquiv.apply_symm_apply] using Y.property)⟩
  left_inv X := Subtype.ext ((matrixFrameAlgEquiv e).symm_apply_apply X.val)
  right_inv Y := Subtype.ext ((matrixFrameAlgEquiv e).apply_symm_apply Y.val)
  map_mul' X Y := Subtype.ext (map_mul (matrixFrameAlgEquiv e) X.val Y.val)

end ClassicalFPP
