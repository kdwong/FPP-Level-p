import ClassicalFPP.SectionFourOriginalNativeOrderedProjection
import ClassicalFPP.SectionFourParabolicMatrixSection

/-! Full naturality of the actual original Cartan projection in ordered matrix coordinates. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance realKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance complexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

private theorem reindex_diagonal {m : ℕ} (σ : Equiv.Perm (Fin m)) (d : Fin m → ℂ) :
    Matrix.reindexLieEquiv σ.symm (Matrix.diagonal d) = Matrix.diagonal (d ∘ σ) := by
  ext i j
  change Matrix.diagonal d (σ i) (σ j) = Matrix.diagonal (d ∘ σ) i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    rfl
  · rw [Matrix.diagonal_apply_ne _ (fun he ↦ hij (σ.injective he)),
      Matrix.diagonal_apply_ne _ hij]

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a) (μ : Fin n → ℤ) (hμ : Antitone μ)
local notation "m" => (contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card

/-- The original positive element has the actual increasingly ordered matrix heights. -/
theorem contentLocalNativeOrderedCartan_positiveElement :
    (contentLocalNativeOrderedCartan c a ha μ hμ
      (originalNativeFullCartanParameter n (originalLowestPositiveVector μ))).val =
      Matrix.diagonal (fun i ↦
        (contentLocalNativePositiveHeight c a ha μ (contentLocalNativeHeightOrder c a ha μ hμ i) : ℂ)) := by
  change contentLocalNativeOrderedProjection c a ha μ hμ
    ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi n c))
      (originalNativeFullCartanParameter n (originalLowestPositiveVector μ))) = _
  rw [contentLocalNativeOrderedProjection_eq, contentLocalNativeFactorProjection_fullCartan,
    originalNativeFullCartanCoordinates_parameter, reindex_diagonal]
  congr 1
  funext i
  simp [contentLocalNativePositiveHeight, Complex.ofReal_mul]

variable (hc : c ≠ 0)
  (hadapt : ∀ α : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re)
local notation "Q" => originalAdaptedGradingParabolic n μ hμ c hc hadapt

/-- The actual ordered matrix section preserves the standard lower positive algebra. -/
theorem contentLocalNativeOrderedSection_positive (x : matrixLowerStrictLie m) :
    (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ) (x.val, 0) ∈
      (Q).leviPositiveRootSubalgebra := by
  exact productMatrix_lowerSection_positive (Q) m
    (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ)
    (contentLocalNativeOrderedCartan c a ha μ hμ) rfl
    (contentLocalNativePositiveHeight c a ha μ ∘ contentLocalNativeHeightOrder c a ha μ hμ)
    (contentLocalNativeHeightOrder_strictMono c a ha μ hμ)
    (contentLocalNativeOrderedCartan_positiveElement c a ha μ hμ) x

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

/-- Restriction of the actual original Cartan projection to the ordered general
linear factor center is exactly the constructed matrix Cartan projection. -/
theorem originalNativeOrderedCartanProjection_natural
    (π : Subalgebra.center ℂ (U (Q).l) →ₐ[ℂ] U (Q).C.h)
    (hπ : ∀ z, z.val - Umap (LieSubalgebra.inclusion (Q).cartan_le_levi) (π z) ∈
      Submodule.span ℂ {u : U (Q).l | ∃ (x : (Q).leviPositiveRootSubalgebra) (v : U (Q).l),
        u = ι ℂ (x : (Q).l) * v}) :
    π.comp (parabolicProductFirstCenter (Q) (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ)) =
      (Umap (productMatrixCartanInclusion (Q) m
        (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ)
        (contentLocalNativeOrderedCartan c a ha μ hμ) rfl)).comp
        (parabolicProductFactorCartanProjection (Q)
          (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ) (matrixDiagonalLie m)
          (contentLocalNativeOrderedCartan c a ha μ hμ) π) := by
  exact parabolicProductFactorCartanProjection_natural (Q)
    (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ) (matrixDiagonalLie m)
    (matrixLowerStrictLie m)
    (productMatrixCartanInclusion (Q) m (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ)
      (contentLocalNativeOrderedCartan c a ha μ hμ) rfl)
    (contentLocalNativeOrderedCartan c a ha μ hμ)
    (productMatrixCartanInclusion_square (Q) m
      (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ)
      (contentLocalNativeOrderedCartan c a ha μ hμ) rfl) rfl
    (contentLocalNativeOrderedSection_positive c a ha μ hμ hc hadapt)
    (contentLocalNativeOrderedProjection_positive c a ha μ hμ hc hadapt) π hπ

end ClassicalFPP.SectionFour
