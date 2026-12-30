import AlgebraicFPP.Symplectic.RelativeCartanParameter
import AlgebraicFPP.Symplectic.RelativeCharacterAtProjection
import AlgebraicFPP.NestedCharacter
import ClassicalFPP.SectionFourContentTransformStages
import ClassicalFPP.SectionFourNestedRelativeCharacters
import ClassicalFPP.SectionFourNestedRelativeCartanProjection
import ClassicalFPP.RationalCoinducedInfinitesimalCharacter

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)

local notation "Q₁" => originalContentParabolic n μ hμ hc
local notation "Q₂" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "N" => contentTransformNestedData n μ hμ hc F hmono hodd hs
local notation "Wgt" => Module.Dual ℂ (originalNativeFullCartan n)

/-- The differential of the actual relative determinant, restricted to
the genuine fine-Levi section. -/
def contentStagesDeterminantLeviCharacter : (Q₁).l →ₗ⁅ℂ⁆ ℂ :=
  (N).relative.determinant.differential.comp (nestedRelativeFineSection (N))

/-- The full Cartan restriction of the relative determinant differential. -/
def contentStagesDeterminantCartanShift : Module.Dual ℂ (originalNativeFullCartan n) :=
  (contentStagesDeterminantLeviCharacter n μ hμ hc F hmono hodd hs).toLinearMap.comp
    (LieSubalgebra.inclusion (Q₁).cartan_le_levi).toLinearMap

/-- The full Cartan weight after determinant normalization, before the
outer-Levi half-sum is subtracted. -/
def contentStagesNormalizedCartanWeight (lam : Wgt) : Wgt :=
  @Add.add (Wgt) inferInstance
    (lam + contentStagesDeterminantCartanShift n μ hμ hc F hmono hodd hs) (Q₁).rhoL

/-- The normalized relative parameter on the common full Cartan. -/
def contentStagesNormalizedParameter (lam : Wgt) : Wgt :=
  @Sub.sub (Wgt) inferInstance
    (contentStagesNormalizedCartanWeight n μ hμ hc F hmono hodd hs lam) (Q₂).rhoL

private theorem contentStages_transport_normalization (lam : Wgt) :
    (N).transportWeight (@Add.add (Wgt) inferInstance
      (@Add.add (Wgt) inferInstance lam (N).determinantWeight) (Q₁).rhoL) =
      contentStagesNormalizedCartanWeight n μ hμ hc F hmono hodd hs lam := by
  apply LinearMap.ext
  intro H
  rfl

/-- The complete infinitesimal character of actual normalized rational
relative coinduction, with its actual outer-Levi Cartan projection. -/
theorem contentStages_normalizedCoinduction_cartanCharacter
    (Z : Representations.{0} (Q₁).leviPair) (lam : Module.Dual ℂ (originalNativeFullCartan n))
    (hZ : (Q₁).HasLeviInfinitesimalCharacter Z lam) :
    ∃ p : Subalgebra.center ℂ (U (Q₂).l) →ₐ[ℂ] U (Q₂).C.h,
      (∀ z : Subalgebra.center ℂ (U (Q₂).l), z.val -
        inc (LieSubalgebra.inclusion (Q₂).cartan_le_levi) (p z) ∈
          Submodule.span ℂ {v : U (Q₂).l |
            ∃ (x : (Q₂).leviPositiveRootSubalgebra) (w : U (Q₂).l),
              v = UniversalEnvelopingAlgebra.ι ℂ (x : (Q₂).l) * w}) ∧
      HasInfinitesimalCharacter (((N).relative.normalizedCoinductionFunctor).obj Z).action
        ((cartanEnvelopingEvaluation
          (contentStagesNormalizedCartanWeight n μ hμ hc F hmono hodd hs lam)).comp p) :=
  (N).relative_cartan_parameter Z lam hZ
    (contentStagesNormalizedCartanWeight n μ hμ hc F hmono hodd hs lam)
    (contentStages_transport_normalization n μ hμ hc F hmono hodd hs lam)

/-- The derived Zuckerman functor preserves the complete relative
character. The displayed parameter records both Cartan normalizations
and the actual determinant differential. -/
theorem contentStages_rightInduction_hasLeviInfinitesimalCharacter
    (Z : Representations.{0} (Q₁).leviPair) (lam : Module.Dual ℂ (originalNativeFullCartan n))
    (hZ : (Q₁).HasLeviInfinitesimalCharacter Z lam) (k : ℕ) :
    (Q₂).HasLeviInfinitesimalCharacter
      (((N).relative.rightInductionFunctor (Q₂).levi_preservesBracket k).obj Z)
      (contentStagesNormalizedParameter n μ hμ hc F hmono hodd hs lam) :=
  (N).relative_derived_parameter
    (contentTransformBottomLayerCartan n μ hμ F hmono hodd hs) Z lam hZ k
    (contentStagesNormalizedCartanWeight n μ hμ hc F hmono hodd hs lam)
    (contentStages_transport_normalization n μ hμ hc F hmono hodd hs lam)

end ClassicalFPP.SectionFour
