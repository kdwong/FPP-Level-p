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

/-- The complete infinitesimal character of actual normalized rational
relative coinduction, with its actual outer-Levi Cartan projection. -/
theorem contentStages_normalizedCoinduction_cartanCharacter
    (Z : PairModule.{0} (Q₁).leviPair) (lam : Module.Dual ℂ (originalNativeFullCartan n))
    (hZ : (Q₁).HasLeviInfinitesimalCharacter Z lam) :
    ∃ p : Subalgebra.center ℂ (U (Q₂).l) →ₐ[ℂ] U (Q₂).C.h,
      (∀ z : Subalgebra.center ℂ (U (Q₂).l), z.val -
        inc (LieSubalgebra.inclusion (Q₂).cartan_le_levi) (p z) ∈
          Submodule.span ℂ {v : U (Q₂).l |
            ∃ (x : (Q₂).leviPositiveRootSubalgebra) (w : U (Q₂).l),
              v = UniversalEnvelopingAlgebra.ι ℂ (x : (Q₂).l) * w}) ∧
      HasInfinitesimalCharacter (((N).relative.normalizedCoinductionFunctor).obj Z).action
        ((cartanEnvelopingEvaluation
          (contentStagesNormalizedCartanWeight n μ hμ hc F hmono hodd hs lam)).comp p) := by
  let η := contentStagesDeterminantLeviCharacter n μ hμ hc F hmono hodd hs
  let κ := contentStagesDeterminantCartanShift n μ hμ hc F hmono hodd hs
  obtain ⟨p, hp, hχ⟩ := (Q₁).exists_characterTwist_cartanCharacter Z lam hZ η 1
  change HasInfinitesimalCharacter (characterTwistAt Z.V Z.action η 1)
    ((cartanEnvelopingEvaluation (@Add.add (Wgt) inferInstance
      (lam + (1 : ℂ) • κ) (Q₁).rhoL)).comp p) at hχ
  rw [one_smul] at hχ
  let R := nestedRelativeCentralProjection (N)
  refine ⟨p.comp R, ?_, ?_⟩
  · have he : inc (nestedRelativeCartanEquiv (N)).toLieHom =
        AlgHom.id ℂ (U (Q₁).C.h) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      apply LieHom.ext
      intro x
      change inc (nestedRelativeCartanEquiv (N)).toLieHom
        (UniversalEnvelopingAlgebra.ι ℂ x) = UniversalEnvelopingAlgebra.ι ℂ x
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
      rfl
    intro z
    simpa only [he, AlgHom.id_comp] using
      nestedRelativeCartanProjection_congruence (N) p hp z
  · let Zp := ((N).relative.normalizedInflationFunctor).obj Z
    have ha : Zp.action = (characterTwistAt Z.V Z.action η 1).comp
        (nestedRelativeFineProjection (N)) := by
      change characterTwistAt Z.V
        (Z.action.comp (nestedRelativeFineProjection (N)))
          (N).relative.determinant.differential 1 = _
      exact nestedRelative_characterTwist_inflation (N) Z.action
        (N).relative.determinant.differential
    have he := nestedRelative_envelopingCoinduced_hasInfinitesimalCharacter (N)
      (characterTwistAt Z.V Z.action η 1) _ hχ
    rw [← ha] at he
    have hr := RationalCoinduction.hasInfinitesimalCharacter_of_enveloping
      (N).relative.parabolic Zp (N).relative.ambient_bracket he
    change HasInfinitesimalCharacter
      (((N).relative.normalizedCoinductionFunctor).obj Z).action
        (((cartanEnvelopingEvaluation
          (contentStagesNormalizedCartanWeight n μ hμ hc F hmono hodd hs lam)).comp p).comp R) at hr
    simpa only [AlgHom.comp_assoc] using hr

/-- The derived Zuckerman functor preserves the complete relative
character. The displayed parameter records both Cartan normalizations
and the actual determinant differential. -/
theorem contentStages_rightInduction_hasLeviInfinitesimalCharacter
    (Z : PairModule.{0} (Q₁).leviPair) (lam : Module.Dual ℂ (originalNativeFullCartan n))
    (hZ : (Q₁).HasLeviInfinitesimalCharacter Z lam) (k : ℕ) :
    (Q₂).HasLeviInfinitesimalCharacter
      (((N).relative.rightInductionFunctor (Q₂).levi_preservesBracket k).obj Z)
      (contentStagesNormalizedParameter n μ hμ hc F hmono hodd hs lam) := by
  obtain ⟨p, hp, hχ⟩ := contentStages_normalizedCoinduction_cartanCharacter
    n μ hμ hc F hmono hodd hs Z lam hZ
  refine ⟨p, hp, ?_⟩
  change HasInfinitesimalCharacter
    (((N).relative.rightInductionFunctor (Q₂).levi_preservesBracket k).obj Z).action
      ((cartanEnvelopingEvaluation
        (@Add.add (Wgt) inferInstance
          (contentStagesNormalizedParameter n μ hμ hc F hmono hodd hs lam) (Q₂).rhoL)).comp p)
  have he : @Add.add (Wgt) inferInstance
      (contentStagesNormalizedParameter n μ hμ hc F hmono hodd hs lam) (Q₂).rhoL =
        contentStagesNormalizedCartanWeight n μ hμ hc F hmono hodd hs lam :=
    sub_add_cancel _ _
  rw [he]
  exact contentStages_zuckermanDerived_hasInfinitesimalCharacter
    n μ F
      (((N).relative.normalizedCoinductionFunctor).obj Z) _ hχ k

end ClassicalFPP.SectionFour
