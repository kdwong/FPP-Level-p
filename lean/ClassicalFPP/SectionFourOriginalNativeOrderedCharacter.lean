import ClassicalFPP.SectionFourOriginalNativeOrderedNaturality
import ClassicalFPP.SectionFourParabolicMatrixCharacter

/-! The exact original Levi character in its actual ordered native matrix factor. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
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

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a) (μ : Fin n → ℤ) (hμ : Antitone μ)
  (hc : c ≠ 0)
  (hadapt : ∀ α : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re)
local notation "m" => (contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card
local notation "Q" => originalAdaptedGradingParabolic n μ hμ c hc hadapt
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

/-- The full original Cartan evaluation is retained exactly on the actual native
matrix factor. For a selected Levi parameter, the input functional is `param + rhoL`;
the lower-Borel half-sum normalization is a separate numerical assertion. -/
theorem originalNativeOrdered_hasInfinitesimalCharacter_projection
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : (Q).l →ₗ⁅ℂ⁆ Module.End ℂ V) (ψ : Module.Dual ℂ (Q).C.h)
    (π : Subalgebra.center ℂ (U (Q).l) →ₐ[ℂ] U (Q).C.h)
    (hπ : ∀ z, z.val - Umap (LieSubalgebra.inclusion (Q).cartan_le_levi) (π z) ∈
      Submodule.span ℂ {u : U (Q).l | ∃ (x : (Q).leviPositiveRootSubalgebra) (v : U (Q).l),
        u = ι ℂ (x : (Q).l) * v})
    (hχ : HasInfinitesimalCharacter σ ((cartanEnvelopingEvaluation ψ).comp π)) :
    HasInfinitesimalCharacter
      (σ.comp ((contentLocalNativeOrderedProductLieEquiv c a ha μ hμ).toLieHom.comp
        (LieHom.inl ℂ (Matrix (Fin m) (Fin m) ℂ) _)))
      ((matrixCartanEvaluation m
        (productMatrixParameterRow (Q) m (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ)
          (contentLocalNativeOrderedCartan c a ha μ hμ) rfl ψ)).comp
        (parabolicProductFactorCartanProjection (Q)
          (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ) (matrixDiagonalLie m)
          (contentLocalNativeOrderedCartan c a ha μ hμ) π)) := by
  have hf := parabolicProductFirst_hasInfinitesimalCharacter (Q) m
    (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ) σ
    ((cartanEnvelopingEvaluation ψ).comp π) hχ
  have he : ((cartanEnvelopingEvaluation ψ).comp π).comp
      (parabolicProductFirstCenter (Q) (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ)) =
    (matrixCartanEvaluation m
      (productMatrixParameterRow (Q) m (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ)
        (contentLocalNativeOrderedCartan c a ha μ hμ) rfl ψ)).comp
      (parabolicProductFactorCartanProjection (Q)
        (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ) (matrixDiagonalLie m)
        (contentLocalNativeOrderedCartan c a ha μ hμ) π) := by
    rw [AlgHom.comp_assoc, originalNativeOrderedCartanProjection_natural c a ha μ hμ hc hadapt π hπ,
      ← AlgHom.comp_assoc]
    exact congrArg (fun f : U (matrixDiagonalLie m) →ₐ[ℂ] ℂ ↦ f.comp
      (parabolicProductFactorCartanProjection (Q)
        (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ) (matrixDiagonalLie m)
        (contentLocalNativeOrderedCartan c a ha μ hμ) π))
      (productMatrixCartanEvaluation_comp (Q) m
        (contentLocalNativeOrderedProductLieEquiv c a ha μ hμ)
        (contentLocalNativeOrderedCartan c a ha μ hμ) rfl ψ)
  rwa [he] at hf

end ClassicalFPP.SectionFour
