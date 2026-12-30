import ClassicalFPP.SectionFourOriginalNativeMatrixCoordinates
import ClassicalFPP.SectionFourOriginalNativeOrderedParameter
import ClassicalFPP.SectionFourNativeFactorCartanOrder
import ClassicalFPP.SectionFourMatrixCharacterReindex
import ClassicalFPP.SectionFourTensorFactorCharacter
import ClassicalFPP.SectionFourUnitaryMatrixCharacterTransport
import ClassicalFPP.SectionFourMatrixParameterPermutation

/-! The actual selected block spectrum for an arbitrary adapted original grading. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
  (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : c ≠ 0)
  (hadapt : ∀ α : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => p + q
local notation "axes" => contentLocalProductAxes c a ha
local notation "t" => c ∘ (axes).symm ∘ Sum.inl
local notation "Q" => originalAdaptedGradingParabolic n μ hμ c hc hadapt
local notation "P₁" => originalGradedLeviPair m (t)
local notation "E" => contentLocalNativeOrderedProductLieEquiv c a ha μ hμ
local notation "r" => contentLocalNativeOrderedCartan c a ha μ hμ

/-- The full selected Levi parameter and the matrix parameter on its
actual chosen factor agree up to an unsigned permutation. The complete
native Lie-coordinate identification is proved by the native constructor. -/
theorem originalAdaptedNativeFactor_selected_parameter_permutation
    (Z : Representations (Q).leviPair) (param : Module.Dual ℂ (Q).C.h)
    (hZ : (Q).HasLeviInfinitesimalCharacter Z param)
    (Y : Representations.{0} (P₁)) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Y.V ⊗[ℂ] W →ₗ[ℂ] Z.V) (hT : Function.Injective T)
    (hLie : ∀ (x : originalRotationLeviLie m (t)) (y : Y.V) (w : W),
      T (Y.action x y ⊗ₜ[ℂ] w) =
        Z.action (contentLeviProductLieJoin c (axes) (x, 0)) (T (y ⊗ₜ[ℂ] w)))
    (w : W) (hw : w ≠ 0) (y : Y.V) (hy : y ≠ 0)
    (F : UnitarySignatureContext (P₁) p q)
    (hγ : F.conjugation = originalGradedLeviPairConjugation m (t))
    (Λ : Fin m → ℝ)
    (hΛ : (contentLocalNativeUnitaryMatrixCoordinates c a ha F hγ).HasMatrixInfinitesimalCharacter Y Λ) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i,
      productMatrixParameterRow (Q) m (E) (r) rfl param (σ i) = (Λ i : ℂ) := by
  obtain ⟨π, hπ, hχ⟩ := originalNativeOrdered_selected_parameter c a ha μ hμ hc hadapt Z param hZ
  let d := Y.action.comp (contentLocalNativeOrderedFactorLieEquiv c a ha μ hμ).symm.toLieHom
  have hd : HasInfinitesimalCharacter d (matrixShiftedCartanCharacter m π
      (productMatrixParameterRow (Q) m (E) (r) rfl param)) := by
    apply tensorFactor_hasInfinitesimalCharacter d
      (Z.action.comp ((E).toLieHom.comp (LieHom.inl ℂ (Matrix (Fin m) (Fin m) ℂ) _)))
      T hT ?_ w hw _ hχ
    intro A u z
    exact hLie ((contentLocalNativeOrderedFactorLieEquiv c a ha μ hμ).symm A) u z
  let M := contentLocalNativeUnitaryMatrixCoordinates c a ha F hγ
  have hstd := unitaryMatrixInfinitesimalCharacter_projection M Y Λ π hπ hΛ
  have ho := matrix_hasInfinitesimalCharacter_reindex (M.matrixAction Y)
    (matrixShiftedCartanCharacter m π (fun i ↦ (Λ i : ℂ))) hstd
    (contentLocalNativeHeightOrder c a ha μ hμ)
  have he : (M.matrixAction Y).comp
      (Matrix.reindexLieEquiv (contentLocalNativeHeightOrder c a ha μ hμ)).toLieHom = d := by
    have hs := congrArg LieEquiv.symm (contentLocalNativeUnitaryMatrixCoordinates_lie c a ha F hγ)
    rw [UnitaryMatrixCoordinates.matrixAction, hs]
    rfl
  exact matrixShifted_parameter_permutation m d y hy
    (productMatrixParameterRow (Q) m (E) (r) rfl param) (fun i ↦ (Λ i : ℂ)) π hπ hd (he ▸ ho)

/-- The full signed coordinate list of the supplied unitary block datum
is the real parameter list of the actual selected original factor.
Every multiplicity and the scalar central coordinate are retained. -/
theorem originalAdaptedNativeFactor_selected_block_spectrum
    (Z : Representations (Q).leviPair) (param : Module.Dual ℂ (Q).C.h)
    (hZ : (Q).HasLeviInfinitesimalCharacter Z param)
    (Y : Representations.{0} (P₁)) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : Y.V ⊗[ℂ] W →ₗ[ℂ] Z.V) (hT : Function.Injective T)
    (hLie : ∀ (x : originalRotationLeviLie m (t)) (y : Y.V) (w : W),
      T (Y.action x y ⊗ₜ[ℂ] w) =
        Z.action (contentLeviProductLieJoin c (axes) (x, 0)) (T (y ⊗ₜ[ℂ] w)))
    (w : W) (hw : w ≠ 0) (y : Y.V) (hy : y ≠ 0)
    (F : UnitarySignatureContext (P₁) p q)
    (hγ : F.conjugation = originalGradedLeviPairConjugation m (t))
    (hF : (contentLocalNativeUnitaryMatrixCoordinates c a ha F hγ).RealizesBlockData)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid) (e : F.representation d ≅ Y) :
    ∃ Λ : Fin m → ℝ, (List.ofFn Λ).Perm d.signedCoordinateList ∧
      ∃ σ : Equiv.Perm (Fin m), ∀ i,
        productMatrixParameterRow (Q) m (E) (r) rfl param (σ i) = (Λ i : ℂ) := by
  obtain ⟨Λ, hΛ, hχ⟩ := unitaryMatrixRealizesBlockData_actualModule
    (contentLocalNativeUnitaryMatrixCoordinates c a ha F hγ) hF d hd Y e
  exact ⟨Λ, hΛ, originalAdaptedNativeFactor_selected_parameter_permutation c a ha μ hμ hc hadapt
    Z param hZ Y T hT hLie w hw y hy F hγ Λ hχ⟩

end ClassicalFPP.SectionFour
