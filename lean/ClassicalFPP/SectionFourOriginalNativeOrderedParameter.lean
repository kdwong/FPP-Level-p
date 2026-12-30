import ClassicalFPP.SectionFourOriginalNativeOrderedRho
import ClassicalFPP.SectionFourMatrixShiftedCharacter

/-! The selected original Levi infinitesimal parameter in actual native matrix coordinates. -/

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
local notation "E" => contentLocalNativeOrderedProductLieEquiv c a ha μ hμ
local notation "r" => contentLocalNativeOrderedCartan c a ha μ hμ
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

/-- The normalized original Levi character, with its actual half-sum,
restricts to the standard matrix character at the exact native parameter row. -/
theorem originalNativeOrdered_hasInfinitesimalCharacter_parameter
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : (Q).l →ₗ⁅ℂ⁆ Module.End ℂ V) (param : Module.Dual ℂ (Q).C.h)
    (π : Subalgebra.center ℂ (U (Q).l) →ₐ[ℂ] U (Q).C.h)
    (hπ : ∀ z, z.val - Umap (LieSubalgebra.inclusion (Q).cartan_le_levi) (π z) ∈
      Submodule.span ℂ {u : U (Q).l | ∃ (x : (Q).leviPositiveRootSubalgebra) (v : U (Q).l),
        u = ι ℂ (x : (Q).l) * v})
    (hχ : HasInfinitesimalCharacter d ((cartanEnvelopingEvaluation (param + (Q).rhoL)).comp π)) :
    HasInfinitesimalCharacter
      (d.comp ((E).toLieHom.comp (LieHom.inl ℂ (Matrix (Fin m) (Fin m) ℂ) _)))
      (matrixShiftedCartanCharacter m
        (parabolicProductFactorCartanProjection (Q) (E) (matrixDiagonalLie m) (r) π)
        (productMatrixParameterRow (Q) m (E) (r) rfl param)) := by
  have h := originalNativeOrdered_hasInfinitesimalCharacter_projection
    c a ha μ hμ hc hadapt d (param + (Q).rhoL) π hπ hχ
  have he := originalNativeOrdered_parameter_add_rhoL_row c a ha μ hμ hc hadapt param
  intro z v
  exact (h z v).trans (congrArg (fun row : Fin m → ℂ ↦ matrixCartanEvaluation m row
    (parabolicProductFactorCartanProjection (Q) (E) (matrixDiagonalLie m) (r) π z) • v) he)

/-- The actual selected original Levi representation supplies the matrix
projection and its exact normalized infinitesimal parameter, without an
additional local character assumption. -/
theorem originalNativeOrdered_selected_parameter
    (Z : Representations (Q).leviPair) (param : Module.Dual ℂ (Q).C.h)
    (hZ : (Q).HasLeviInfinitesimalCharacter Z param) :
    ∃ π : Subalgebra.center ℂ (U (Matrix (Fin m) (Fin m) ℂ)) →ₐ[ℂ] U (matrixDiagonalLie m),
      IsMatrixLowerCartanProjection m π ∧
      HasInfinitesimalCharacter
        (Z.action.comp ((E).toLieHom.comp (LieHom.inl ℂ (Matrix (Fin m) (Fin m) ℂ) _)))
        (matrixShiftedCartanCharacter m π
          (productMatrixParameterRow (Q) m (E) (r) rfl param)) := by
  obtain ⟨π, hπ, hχ⟩ := hZ
  exact ⟨parabolicProductFactorCartanProjection (Q) (E) (matrixDiagonalLie m) (r) π,
    originalNativeOrderedCartanProjection_isMatrixLower c a ha μ hμ hc hadapt π hπ,
    originalNativeOrdered_hasInfinitesimalCharacter_parameter c a ha μ hμ hc hadapt
      Z.action param π hπ hχ⟩

end ClassicalFPP.SectionFour
