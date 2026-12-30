import ClassicalFPP.SectionFourCoarseFactorOrderedCharacter
import ClassicalFPP.SectionFourOriginalNativeOrderedParameter
import ClassicalFPP.SectionFourMatrixCharacterReindex
import ClassicalFPP.SectionFourTensorFactorCharacter

/-! Exact selected-original and unitary matrix parameters on the same actual factor. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1600000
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

/-- The selected original Levi parameter and the supplied unitary matrix
parameter coincide up to permutation on the same actual unitary factor.
The matrix-coordinate equality is a structural comparison of the full
Lie equivalences; it is not an assumed infinitesimal-character equality. -/
theorem originalFactor_selected_parameter_permutation
    (Z : Representations (Q).leviPair) (param : Module.Dual ℂ (Q).C.h)
    (hZ : (Q).HasLeviInfinitesimalCharacter Z param)
    (Y : Representations (P₁)) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Y.V ⊗[ℂ] W →ₗ[ℂ] Z.V) (hT : Function.Injective T)
    (hLie : ∀ (x : originalRotationLeviLie m (t)) (y : Y.V) (w : W),
      T (Y.action x y ⊗ₜ[ℂ] w) =
        Z.action (contentLeviProductLieJoin s (axes) (x, 0)) (T (y ⊗ₜ[ℂ] w)))
    (w : W) (hw : w ≠ 0) (y : Y.V) (hy : y ≠ 0)
    (F : UnitarySignatureContext (P₁) p q) (M : UnitaryMatrixCoordinates F)
    (hM : M.lie = contentLocalNativeFactorLieEquiv s 1 zero_lt_one)
    (Λ : Fin m → ℝ) (hΛ : M.HasMatrixInfinitesimalCharacter Y Λ) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i,
      productMatrixParameterRow (Q) m (E) (r) rfl param (σ i) = (Λ i : ℂ) := by
  obtain ⟨π, hπ, hχ⟩ := originalNativeOrdered_selected_parameter s 1 zero_lt_one μ hμ
    (signContentGrading_ne_zero _ hc) (originalCoarseContentGrading_adapted n μ hμ) Z param hZ
  let d := Y.action.comp
    (contentLocalNativeOrderedFactorLieEquiv s 1 zero_lt_one μ hμ).symm.toLieHom
  have hd : HasInfinitesimalCharacter d (matrixShiftedCartanCharacter m π
      (productMatrixParameterRow (Q) m (E) (r) rfl param)) := by
    apply tensorFactor_hasInfinitesimalCharacter d
      (Z.action.comp ((E).toLieHom.comp (LieHom.inl ℂ (Matrix (Fin m) (Fin m) ℂ) _)))
      T hT ?_ w hw _ hχ
    intro A u z
    exact hLie ((contentLocalNativeOrderedFactorLieEquiv s 1 zero_lt_one μ hμ).symm A) u z
  have hstd := unitaryMatrixInfinitesimalCharacter_projection M Y Λ π hπ hΛ
  have ho := matrix_hasInfinitesimalCharacter_reindex (M.matrixAction Y)
    (matrixShiftedCartanCharacter m π (fun i ↦ (Λ i : ℂ))) hstd
    (contentLocalNativeHeightOrder s 1 zero_lt_one μ hμ)
  have he : (M.matrixAction Y).comp
      (Matrix.reindexLieEquiv (contentLocalNativeHeightOrder s 1 zero_lt_one μ hμ)).toLieHom = d := by
    exact congrArg (fun L : originalRotationLeviLie m (t) ≃ₗ⁅ℂ⁆ Matrix (Fin m) (Fin m) ℂ ↦
      (Y.action.comp L.symm.toLieHom).comp
        (Matrix.reindexLieEquiv (contentLocalNativeHeightOrder s 1 zero_lt_one μ hμ)).toLieHom) hM
  have hdo : HasInfinitesimalCharacter d
      (matrixShiftedCartanCharacter m π (fun i ↦ (Λ i : ℂ))) :=
    Eq.mp (congrArg (fun u ↦ HasInfinitesimalCharacter u
      (matrixShiftedCartanCharacter m π (fun i ↦ (Λ i : ℂ)))) he) ho
  exact coarseContentFactor_matrix_parameter_permutation μ hμ hc d y hy
    (productMatrixParameterRow (Q) m (E) (r) rfl param) (fun i ↦ (Λ i : ℂ)) π hπ hd hdo

end ClassicalFPP.SectionFour
