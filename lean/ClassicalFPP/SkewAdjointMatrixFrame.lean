import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Symplectic change of defining coordinates through skew-adjoint endomorphisms. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace ClassicalFPP

attribute [local instance] LieRing.ofAssociativeRing

variable {R n p : Type*} [CommRing R]
  [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- The matrix and endomorphism realizations of the skew-adjoint Lie algebra
are identified by the usual matrix action. -/
def skewAdjointMatrixEndEquiv (J : Matrix n n R) :
    skewAdjointMatricesLieSubalgebra J ≃ₗ⁅R⁆
      skewAdjointLieSubalgebra (Matrix.toBilin' J) := by
  apply LieEquiv.ofSubalgebras _ _ Matrix.toLinAlgEquiv'.toLieEquiv
  ext f
  simp only [Submodule.mem_map_equiv, LieSubalgebra.mem_map_submodule]
  change LinearMap.toMatrix' f ∈ skewAdjointMatricesSubmodule J ↔
    f ∈ (Matrix.toBilin' J).skewAdjointSubmodule
  rw [mem_skewAdjointMatricesSubmodule, LinearMap.mem_skewAdjointSubmodule]
  rw [Matrix.IsSkewAdjoint, ← isAdjointPair_toLinearMap₂']
  simp only [Matrix.toLin'_toMatrix', map_neg]
  rfl

/-- A linear isometry between two matrix bilinear forms identifies their
skew-adjoint Lie algebras by conjugating the defining endomorphisms. -/
def skewAdjointMatrixFrameEquiv (J : Matrix n n R) (K : Matrix p p R)
    (e : (n → R) ≃ₗ[R] (p → R))
    (he : ∀ v w, Matrix.toBilin' K (e v) (e w) = Matrix.toBilin' J v w) :
    skewAdjointMatricesLieSubalgebra J ≃ₗ⁅R⁆ skewAdjointMatricesLieSubalgebra K := by
  have h : (Matrix.toBilin' K).compl₁₂ e.toLinearMap e.toLinearMap =
      Matrix.toBilin' J := by
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    exact he v w
  let F := skewAdjointLieSubalgebraEquiv (Matrix.toBilin' K) e
  rw [h] at F
  exact (skewAdjointMatrixEndEquiv J).trans
    (F.trans (skewAdjointMatrixEndEquiv K).symm)

end ClassicalFPP
