import SharedGK.Modules.Basic
import AlgebraicFPP.RealSkewCoordinates
import AlgebraicFPP.SkewConjugationMatrix
import AlgebraicFPP.MatrixAlternatives

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 560000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Complexification

variable {g I : Type} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [Fintype I] [DecidableEq I]

open SectionSix SectionEight

/-- In the quaternionic orthogonal case the real equations in the
paired basis give the required complex orthogonal equivalence. -/
theorem complex_orthogonal_of_real_skew {n : ℕ} [Nontrivial (Fin n)]
    (f : g →ₗ⁅ℝ⁆ Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (h : IsFixedMatrixLie (skewAdjointMatricesLieSubalgebra
      (orthogonalPairingMatrix SectionEight.opposite)) (skewConj SectionEight.side) f) :
    ∃ φ : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆
        skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (SectionEight.opposite (n := n))),
      ∀ X, (φ (complexificationConjugation g X)).val =
        -matrixTheta SectionEight.side ((φ X).valᴴ) := by
  have hc (i : Fin n ⊕ Fin n) : SectionEight.side (SectionEight.opposite i) = !(SectionEight.side i) := by cases i <;> rfl
  obtain ⟨φ,hφ⟩ := h.realization (skewConj_involutive _)
    (skewConj_stable _ SectionEight.opposite_twice _ hc)
  exact ⟨φ,hφ⟩

end Complexification
end ClassicalFPP.ABPTV
