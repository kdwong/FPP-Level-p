import ClassicalFPP.SectionFourOriginalNativeProductFactor
import ClassicalFPP.SectionFourParabolicMatrixPositive

/-! Actual native matrix heights for the original positive Levi. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance realKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance complexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => (contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card
local notation "axes" => contentLocalProductAxes c a ha

/-- The real diagonal heights of the actual native unitary factor. -/
def contentLocalNativePositiveHeight (μ : Fin n → ℤ) : Fin m → ℝ :=
  fun i ↦ compactFactorSigns p q i * originalLowestPositiveVector μ ((axes).symm (.inl i))

/-- The actual native heights are distinct, including between the two unitary rows. -/
theorem contentLocalNativePositiveHeight_injective (μ : Fin n → ℤ) (hμ : Antitone μ) :
    Function.Injective (contentLocalNativePositiveHeight c a ha μ) := by
  let σ : Fin m → Fin n ⊕ Fin n :=
    Sum.elim (fun i : Fin p ↦ Sum.inl ((axes).symm (.inl (finSumFinEquiv (.inl i)))))
      (fun i : Fin q ↦ Sum.inr ((axes).symm (.inl (finSumFinEquiv (.inr i))))) ∘
        finSumFinEquiv.symm
  have hσ (i : Fin m) :
      nativeSignedDiagonal (fun j ↦ (originalLowestPositiveVector μ j : ℂ)) (σ i) =
        (contentLocalNativePositiveHeight c a ha μ i : ℂ) := by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    cases i <;> simp [σ, contentLocalNativePositiveHeight, compactFactorSigns,
      compactFactorSignedLevel, nativeSignedDiagonal]
  have hσval (i : Fin m) : Sum.elim id id (σ i) = (axes).symm (.inl i) := by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    cases i <;> simp [σ]
  intro i j hij
  have he := (originalLowestPositiveVector_signed_injective μ hμ)
    ((hσ i).trans ((congrArg (fun r : ℝ ↦ (r : ℂ)) hij).trans (hσ j).symm))
  have he' := congrArg (Sum.elim id id) he
  rw [hσval, hσval] at he'
  exact Sum.inl.inj ((axes).symm.injective he')

/-- The actual original positive Levi projects into the matrix Borel determined
by these heights, without an assumed identification of positive systems. -/
theorem originalNative_positive_projection_matrixHeight
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : c ≠ 0)
    (hadapt : ∀ α : (originalNativeFullCartan n).root,
      (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
        0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re)
    (x : (originalAdaptedGradingParabolic n μ hμ c hc hadapt).leviPositiveRootSubalgebra) :
    contentLocalNativeFactorProjection c a ha x.val ∈
      matrixHeightPositiveLie m (contentLocalNativePositiveHeight c a ha μ) := by
  apply leviPositive_projection_matrixHeight
    (originalAdaptedGradingParabolic n μ hμ c hc hadapt) m
    (contentLocalNativePositiveHeight c a ha μ)
    (contentLocalNativeFactorProjection c a ha) ?_ x
  change contentLocalNativeFactorProjection c a ha
    ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c))
      (originalNativeFullCartanParameter n (originalLowestPositiveVector μ))) = _
  rw [contentLocalNativeFactorProjection_fullCartan, originalNativeFullCartanCoordinates_parameter]
  congr 1
  funext i
  simp [contentLocalNativePositiveHeight, Complex.ofReal_mul]

end ClassicalFPP.SectionFour
