import ClassicalFPP.SectionFourCentralOrdinaryCompactSubspaces
import ClassicalFPP.SectionFourSymplecticCartan

/-! Skew symmetry of the actual central compact tangent matrices. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp

/-- Every tangent vector of the full compact split-element stabilizer is
skew symmetric in the original real symplectic coordinates. -/
theorem centralOriginalOrdinaryCompact_tangent_skew
    (D : AlgebraicGroupLieAlgebra ℂ
      (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)) :
    (symplecticComplexification
      ((centralOriginalOrdinaryAmbientPair s hs).inclusion D)).val.transpose =
      -(symplecticComplexification
        ((centralOriginalOrdinaryAmbientPair s hs).inclusion D)).val := by
  let P := originalSymplecticCartanPair n
  let X := (centralOriginalOrdinaryAmbientPair s hs).inclusion D
  have hK : X ∈ P.k := by
    change P.inclusion
      (coordinateTangentMap (centralOriginalOrdinaryComplexRestriction s hs) D) ∈ P.k
    change P.inclusion
      (coordinateTangentMap (centralOriginalOrdinaryComplexRestriction s hs) D) ∈
        complexifiedLieSubalgebra (fixedLieSubalgebra P.theta)
    rw [← P.range_eq_fixed]
    exact ⟨_, rfl⟩
  have hθ : complexificationLieEquiv P.theta X = X :=
    (cartan_compact_iff_theta_fixed (P := P) X).mp hK
  have hθmatrix : ∀ Y : LieAlgebra.Symplectic.sp (Fin n) ℝ,
      (P.theta Y).val = -Y.val.transpose := by
    intro Y
    rfl
  have hmatrix := symplecticComplexification_theta P.theta hθmatrix X
  rw [hθ] at hmatrix
  simpa only [Matrix.transpose_neg, Matrix.transpose_transpose] using
    congrArg Matrix.transpose hmatrix

end ClassicalFPP.SectionFour
