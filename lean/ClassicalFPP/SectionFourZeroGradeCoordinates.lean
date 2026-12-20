import ClassicalFPP.SectionFourZeroCompactHighest
import ClassicalFPP.SectionFourZeroGradePair

/-! Original compact coordinates for an actual restricted grading equal to zero. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true
namespace ClassicalFPP.SectionFour
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification
variable {n : ℕ} (c : Fin n → ℝ) (hc : c = 0)

/-- The prescribed compact type under the same original coordinate equivalence. -/
def zeroGradeCompactType (σ : CompactType (compactLeviCoordinateAlgebra n c)) :
    CompactType (compactSymplecticCoordinateAlgebra n) :=
  corestrictCompactType (zeroGradeCoordinateEquiv c hc).toBialgHom.toCoalgHom
    (zeroGradeCoordinateEquiv c hc).injective σ

theorem zeroGradeCompactType_occurs
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (d : RationalRepresentation (compactLeviCoordinateAlgebra n c) V)
    (σ : CompactType (compactLeviCoordinateAlgebra n c)) :
    (zeroGradeCompactType c hc σ).Occurs
      (corestrictRationalComodule (zeroGradeCoordinateEquiv c hc).toBialgHom.toCoalgHom d) ↔
      σ.Occurs d :=
  compactType_occurs_corestrict_iff (zeroGradeCoordinateEquiv c hc).toBialgHom.toCoalgHom
    (zeroGradeCoordinateEquiv c hc).injective σ d

theorem zeroGradeCompact_highest_of_native
    (σ : CompactType (compactLeviCoordinateAlgebra n c))
    (α : Fin n → ℂ) (v : Fin σ.dim → ℂ)
    (hv : OriginalNativeMatrixHighestVector c σ.action α v) :
    (originalNativeCompactWeightData n).IsHighestWeight (zeroGradeCompactType c hc σ)
      (originalNativeCompactWeight n α) := by
  subst c
  exact originalZeroCompact_highest_of_native n σ α v hv

theorem zeroGradeCompact_native_of_highest
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (ξ : Module.Dual ℂ (originalNativeCompactCartan n))
    (hξ : (originalNativeCompactWeightData n).IsHighestWeight δ ξ) :
    ∃ v : Fin δ.dim → ℂ, OriginalNativeMatrixHighestVector c
      (corestrictRationalComodule (zeroGradeCoordinateEquiv c hc).symm.toBialgHom.toCoalgHom δ.action)
      (originalNativeCompactWeightCoordinates n ξ) v := by
  subst c
  exact originalZeroCompact_native_of_highest n δ ξ hξ

end ClassicalFPP.SectionFour
