import AlgebraicFPP.FrameComplexification
import ClassicalFPP.SectionSixZeroRotation

/-! Identification of a real orthogonal Levi in either order of the
two definite summands. -/

noncomputable section
open Matrix
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.OrthogonalReflection.Frame
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N I J : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] (A : Frame N I J) {D T : Matrix N N ℝ}
  (hD : A.form = D ∨ A.form = -D)

include hD in
theorem isometry_iff (X : Matrix N N ℝ) :
    X ∈ skewAdjointMatricesLieSubalgebra D ↔ Xᵀ * A.form = A.form * -X := by
  rw [mem_skewAdjointMatricesLieSubalgebra,mem_skewAdjointMatricesSubmodule]
  change Xᵀ * D = D * -X ↔ _
  rcases hD with h | h
  · rw [h]
  rw [h,Matrix.mul_neg Xᵀ D,Matrix.neg_mul D (-X),neg_inj]

include hD in
theorem centralizer (hT : A.grading = T) :
    A.IsLevi (orthogonalMatrixCentralizer D T) := by
  intro X
  change (X ∈ skewAdjointMatricesLieSubalgebra D ∧ ⁅T,X⁆ = 0) ↔ _
  rw [Ring.lie_def,sub_eq_zero,A.isometry_iff hD, Lies,hT]

include hD in
theorem ambient (hT : A.grading = 0) :
    A.IsLevi (skewAdjointMatricesLieSubalgebra D) := by
  intro X
  simp only [A.isometry_iff hD,Lies,hT,Matrix.zero_mul,Matrix.mul_zero,eq_self,and_true]

theorem reflected_grading (hT : A.grading = T) (i : I) :
    A.reflection i * T * A.reflection i = T := by
  rw [← hT,A.reflection_grading,Matrix.mul_assoc,A.reflection_square,Matrix.mul_one]

end ClassicalFPP.OrthogonalReflection.Frame
