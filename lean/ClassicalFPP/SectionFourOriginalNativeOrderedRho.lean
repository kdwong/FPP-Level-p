import ClassicalFPP.SectionFourParabolicMatrixRho
import ClassicalFPP.SectionFourOriginalNativeOrderedCharacter

/-! The actual ordered native Levi half-sum and its character parameter. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance realKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance complexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a) (μ : Fin n → ℤ) (hμ : Antitone μ)
  (hc : c ≠ 0)
  (hadapt : ∀ α : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re)
local notation "m" => (contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card
local notation "Q" => originalAdaptedGradingParabolic n μ hμ c hc hadapt
local notation "E" => contentLocalNativeOrderedProductLieEquiv c a ha μ hμ
local notation "r" => contentLocalNativeOrderedCartan c a ha μ hμ
local notation "I" => productMatrixCartanInclusion (Q) m (E) (r) rfl

/-- The actual original Levi positive system induces the standard lower
half-sum on its ordered native matrix factor. -/
theorem originalNativeOrdered_rhoL (H : matrixDiagonalLie m) :
    (Q).rhoL ((I) H) = matrixRowWeight m (fun k ↦ -matrixStandardRho m k) H := by
  exact productMatrix_rhoL (Q) m (E) (r) rfl
    (contentLocalNativeOrderedSection_positive c a ha μ hμ hc hadapt)
    (contentLocalNativeOrderedProjection_positive c a ha μ hμ hc hadapt) H

/-- Every original ordered half-sum coordinate has its standard lower sign. -/
theorem originalNativeOrdered_rhoL_row :
    productMatrixParameterRow (Q) m (E) (r) rfl (Q).rhoL =
      fun k ↦ -matrixStandardRho m k := by
  funext k
  change (Q).rhoL ((I) (matrixDiagonalUnit m k)) = _
  rw [originalNativeOrdered_rhoL c a ha μ hμ hc hadapt, matrixRowWeight_diagonalUnit]

/-- The actual original parameter plus its Levi half-sum has precisely
the standard matrix highest-weight row. -/
theorem originalNativeOrdered_parameter_add_rhoL_row (param : Module.Dual ℂ (Q).C.h) :
    productMatrixParameterRow (Q) m (E) (r) rfl (param + (Q).rhoL) =
      fun k ↦ productMatrixParameterRow (Q) m (E) (r) rfl param k - matrixStandardRho m k := by
  funext k
  change param ((I) (matrixDiagonalUnit m k)) + (Q).rhoL ((I) (matrixDiagonalUnit m k)) = _
  rw [originalNativeOrdered_rhoL c a ha μ hμ hc hadapt, matrixRowWeight_diagonalUnit]
  rfl

end ClassicalFPP.SectionFour
