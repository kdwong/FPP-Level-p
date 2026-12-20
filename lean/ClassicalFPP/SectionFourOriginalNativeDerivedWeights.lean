import ClassicalFPP.SectionFourOriginalNativeOrderedNaturality
import ClassicalFPP.SectionFourParabolicMatrixDerivedWeights

/-! Actual original coroots, scalar center, and defining coordinate Weyl permutations. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance realKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance complexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

attribute [local instance] ProperThetaStableParabolic.leviDerived_isKilling
  ProperThetaStableParabolic.leviDerivedCartan_isCartan

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a) (μ : Fin n → ℤ) (hμ : Antitone μ)
  (hc : c ≠ 0)
  (hadapt : ∀ α : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re)
local notation "m" => (contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card
local notation "Q" => originalAdaptedGradingParabolic n μ hμ c hc hadapt

/-- The actual ordered matrix coroot inside the derived Cartan of the same original Levi. -/
def originalNativeOrderedDerivedCoroot (i j : Fin m) (hij : i ≠ j) : (Q).leviDerivedCartan :=
  productMatrixDerivedCoroot (Q) m (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ)
    (contentLocalNativeOrderedCartan c a ha μ hμ) rfl i j hij

theorem originalNativeOrderedDerivedCoroot_projection (i j : Fin m) (hij : i ≠ j) :
    contentLocalNativeOrderedCartan c a ha μ hμ
      ((Q).leviDerivedCartanInclusion (originalNativeOrderedDerivedCoroot c a ha μ hμ hc hadapt i j hij)) =
      matrixCoroot m i j :=
  productMatrixDerivedCoroot_projection (Q) m (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ)
    (contentLocalNativeOrderedCartan c a ha μ hμ) rfl i j hij

/-- The actual full general linear scalar center of the same original Levi. -/
def originalNativeOrderedScalarCenter : (Q).leviCenter :=
  productMatrixScalarCenter (Q) m (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ)
    (contentLocalNativeOrderedCartan c a ha μ hμ) rfl

theorem originalNativeOrderedScalarCenter_projection :
    (contentLocalNativeOrderedCartan c a ha μ hμ
      ((Q).leviCenterCartanInclusion (originalNativeOrderedScalarCenter c a ha μ hμ hc hadapt))).val =
      (1 : Matrix (Fin m) (Fin m) ℂ) :=
  productMatrixScalarCenter_projection (Q) m (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ)
    (contentLocalNativeOrderedCartan c a ha μ hμ) rfl

/-- The coordinate weights of the actual ordered defining factor on the original derived Cartan. -/
def originalNativeOrderedDerivedCoordinateWeight (i : Fin m) : Module.Dual ℂ (Q).leviDerivedCartan :=
  productMatrixDerivedCoordinateWeight (Q) m (contentLocalNativeOrderedCartan c a ha μ hμ) i


end ClassicalFPP.SectionFour
