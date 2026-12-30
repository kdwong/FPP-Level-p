import ClassicalFPP.SectionFourContentStagesRelativeData
import ClassicalFPP.SectionFourContentTransformInput
import ClassicalFPP.SectionFourNormalizedStagesInput

noncomputable section
open LieAlgebra CategoryTheory ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 1200000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)

local notation "Q₁" => originalContentParabolic n μ hμ hc
local notation "Q₂" => contentTransformParabolic n μ hμ F hmono hodd hs

/-- The canonical original fine content parabolic and every nonzero odd
monotone content coarsening satisfy all geometric stages identities.
The relative representation is defined by its actual normalized
coinduction and derived Zuckerman functors. -/
def contentTransformNestedData : NestedNormalizedParabolicData (Q₁) (Q₂) where
  commonCartan := rfl
  parabolic_le := originalGradedParabolic_le_contentTransform n F hmono hodd (signedContent μ)
  levi_le := originalGradedLevi_le_contentTransform n (signedContent μ) F hodd
  relative := contentStagesRelativeData n μ hμ hc F
  parabolic_eq := rfl
  projection_eq _ := rfl
  compact_eq := contentCompactComplexStagesRestriction_comp n (signedContent μ)
    (F ∘ signedContent μ) (fun i j hij ↦ congrArg F hij)
  radical_eq := by
    rw [LinearMap.range_comp, contentStagesRelativeData_radical_range]
    change ((originalGradedRadical n (signedContent μ)).toSubmodule.comap
        (originalGradedLevi n (F ∘ signedContent μ)).incl.toLinearMap).map
        (originalGradedLevi n (F ∘ signedContent μ)).incl.toLinearMap =
      (originalGradedRadical n (signedContent μ)).toSubmodule ⊓
        (originalGradedLevi n (F ∘ signedContent μ)).toSubmodule
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · intro hx
      exact ⟨⟨x, hx.2⟩, hx.1, rfl⟩

/-- The same geometric stages construction applies from any adapted
original grading to an adapted coarsening. -/
def adaptedGradingNestedData
    (a : Fin n → ℝ) (ha : a ≠ 0) (hFa : F ∘ a ≠ 0)
    (hadapt : ∀ β : (originalNativeFullCartan n).root,
      (originalLowestPositiveCartan n μ hμ).rootBase.IsPos β →
        0 ≤ (β.1 (originalNativeFullCartanParameter n a)).re)
    (hadapt' : ∀ β : (originalNativeFullCartan n).root,
      (originalLowestPositiveCartan n μ hμ).rootBase.IsPos β →
        0 ≤ (β.1 (originalNativeFullCartanParameter n (F ∘ a))).re) :
    NestedNormalizedParabolicData (originalAdaptedGradingParabolic n μ hμ a ha hadapt)
      (originalAdaptedGradingParabolic n μ hμ (F ∘ a) hFa hadapt') where
  commonCartan := rfl
  parabolic_le := originalGradedParabolic_le_contentTransform n F hmono hodd a
  levi_le := originalGradedLevi_le_contentTransform n a F hodd
  relative := gradedStagesRelativeData n a F
    (originalAdaptedGradingParabolic n μ hμ a ha hadapt).projection_rational
  parabolic_eq := rfl
  projection_eq _ := rfl
  compact_eq := contentCompactComplexStagesRestriction_comp n a (F ∘ a)
    (fun i j hij ↦ congrArg F hij)
  radical_eq := by
    rw [LinearMap.range_comp, gradedStagesRelativeData_radical_range]
    change ((originalGradedRadical n a).toSubmodule.comap
        (originalGradedLevi n (F ∘ a)).incl.toLinearMap).map
        (originalGradedLevi n (F ∘ a)).incl.toLinearMap =
      (originalGradedRadical n a).toSubmodule ⊓
        (originalGradedLevi n (F ∘ a)).toSubmodule
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · intro hx
      exact ⟨⟨x, hx.2⟩, hx.1, rfl⟩

/-- Derived Zuckerman induction for the actual fine-to-transformed
compact restriction preserves the complete outer-Levi central character.
Compact invariance of the full enveloping centre is proved internally. -/
theorem contentStages_zuckermanDerived_hasInfinitesimalCharacter
    (X : Representations.{0} (contentStagesAmbientPair n (signedContent μ) (F ∘ signedContent μ)
      (fun i j hij ↦ congrArg F hij)))
    (χ : Subalgebra.center ℂ
      (UniversalEnvelopingAlgebra ℂ (originalGradedLevi n (F ∘ signedContent μ))) →ₐ[ℂ] ℂ)
    (hχ : HasInfinitesimalCharacter X.action χ) (k : ℕ) :
    HasInfinitesimalCharacter
      ((Representations.zuckermanDerived
        (originalGradedLevi_preservesBracket n (F ∘ signedContent μ))
        (contentStagesAmbient_preservesBracket n (signedContent μ) (F ∘ signedContent μ)
          (fun i j hij ↦ congrArg F hij))
        (contentCompactComplexStagesRestriction n (signedContent μ) (F ∘ signedContent μ)
          (fun i j hij ↦ congrArg F hij)).toCoalgHom.toLinearMap k).obj X).action χ :=
  Representations.zuckermanDerived_hasInfinitesimalCharacter
    (contentStagesCompactRestriction n (signedContent μ) (F ∘ signedContent μ)
      (fun i j hij ↦ congrArg F hij))
    (originalGradedLevi_preservesBracket n (F ∘ signedContent μ))
    (contentStagesAmbient_preservesBracket n (signedContent μ) (F ∘ signedContent μ)
      (fun i j hij ↦ congrArg F hij))
    (originalGradedLevi_envelopingCenter_fixed n (F ∘ signedContent μ) _) X χ hχ k

end ClassicalFPP.SectionFour
