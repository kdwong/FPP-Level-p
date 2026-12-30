import ClassicalFPP.SectionFourOriginalFactorParameterComparison
import ClassicalFPP.SectionFourOriginalNativeMatrixCoordinates

/-! Exact original/unitary parameter comparison in the constructed native coordinates. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance realKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance complexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "s" => signContentGrading (signedContent μ)
local notation "p" => (contentLevelIndexSet s 1).card
local notation "q" => (contentLevelIndexSet s (-1)).card
local notation "m" => p + q
local notation "axes" => contentLocalProductAxes s 1 zero_lt_one
local notation "t" => s ∘ (axes).symm ∘ Sum.inl
local notation "Q" => coarseContentParabolic n μ hμ hc
local notation "P₁" => originalGradedLeviPair m (t)
local notation "E" => contentLocalNativeOrderedProductLieEquiv s 1 zero_lt_one μ hμ
local notation "r" => contentLocalNativeOrderedCartan s 1 zero_lt_one μ hμ

include hμ hc

/-- In the constructed original native unitary coordinates, the selected
Levi parameter and the supplied matrix parameter coincide up to unsigned
permutation. All Lie-coordinate identifications are conclusions. -/
theorem originalNativeFactor_selected_parameter_permutation
    (Z : Representations (Q).leviPair) (param : Module.Dual ℂ (Q).C.h)
    (hZ : (Q).HasLeviInfinitesimalCharacter Z param)
    (Y : Representations.{0} (P₁)) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Y.V ⊗[ℂ] W →ₗ[ℂ] Z.V) (hT : Function.Injective T)
    (hLie : ∀ (x : originalRotationLeviLie m (t)) (y : Y.V) (w : W),
      T (Y.action x y ⊗ₜ[ℂ] w) =
        Z.action (contentLeviProductLieJoin s (axes) (x, 0)) (T (y ⊗ₜ[ℂ] w)))
    (w : W) (hw : w ≠ 0) (y : Y.V) (hy : y ≠ 0)
    (F : UnitarySignatureContext (P₁) p q)
    (hγ : F.conjugation = originalGradedLeviPairConjugation m (t))
    (Λ : Fin m → ℝ)
    (hΛ : (contentLocalNativeUnitaryMatrixCoordinates s 1 zero_lt_one F hγ).HasMatrixInfinitesimalCharacter Y Λ) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i,
      productMatrixParameterRow (Q) m (E) (r) rfl param (σ i) = (Λ i : ℂ) := by
  exact originalFactor_selected_parameter_permutation μ hμ hc Z param hZ Y T hT hLie w hw y hy
    F (contentLocalNativeUnitaryMatrixCoordinates s 1 zero_lt_one F hγ)
    (contentLocalNativeUnitaryMatrixCoordinates_lie s 1 zero_lt_one F hγ) Λ hΛ

end ClassicalFPP.SectionFour
