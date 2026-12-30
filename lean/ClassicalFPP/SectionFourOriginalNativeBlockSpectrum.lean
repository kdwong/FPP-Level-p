import ClassicalFPP.SectionFourOriginalNativeParameterComparison
import ClassicalFPP.SectionFourUnitaryMatrixCharacterTransport

/-! The actual selected original parameter and the full signed spectrum of its unitary block datum. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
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

/-- The full signed unitary block spectrum, with all multiplicities and
the scalar center retained, is the parameter row of the actual selected
original Levi factor. The supplied standard block interpretation is
applied to the constructed native matrix coordinates. -/
theorem originalNativeFactor_selected_block_spectrum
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
    (hF : (contentLocalNativeUnitaryMatrixCoordinates s 1 zero_lt_one F hγ).RealizesBlockData)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid) (e : F.representation d ≅ Y) :
    ∃ Λ : Fin m → ℝ, (List.ofFn Λ).Perm d.signedCoordinateList ∧
      ∃ σ : Equiv.Perm (Fin m), ∀ i,
        productMatrixParameterRow (Q) m (E) (r) rfl param (σ i) = (Λ i : ℂ) := by
  obtain ⟨Λ, hΛ, hχ⟩ := unitaryMatrixRealizesBlockData_actualModule
    (contentLocalNativeUnitaryMatrixCoordinates s 1 zero_lt_one F hγ) hF d hd Y e
  exact ⟨Λ, hΛ, originalNativeFactor_selected_parameter_permutation μ hμ hc
    Z param hZ Y T hT hLie w hw y hy F hγ Λ hχ⟩

end ClassicalFPP.SectionFour
