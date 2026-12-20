import ClassicalFPP.SectionFourContentStagesFullCartan
import ClassicalFPP.SectionFourContentStagesRadical
import ClassicalFPP.SectionFourNestedCompactDegree
import ClassicalFPP.SectionFourFilteredDeterminant
import ClassicalFPP.SectionFourRelativeLowestTypeCorrespondence
import ClassicalFPP.ParabolicRhoTrace

/-! The actual relative nilradical half-trace for a content coarsening. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
local notation "c" => signedContent μ
local notation "Q₁" => originalContentParabolic n μ hμ hc
local notation "Q₂" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "N" => contentTransformNestedData n μ hμ hc F hmono hodd hs
local notation "R" => (N).relative
local notation "C₁" => originalContentBottomLayerCartan n μ hμ hc
local notation "C₂" => contentTransformBottomLayerCartan n μ hμ F hmono hodd hs

/-- The compact tangent and the actual fine full-Cartan section define
the same element of the relative parabolic. -/
theorem contentStagesFullCartanSection_compact (T : originalNativeCompactCartan n) :
    contentStagesFullCartanSection n c F hodd ((C₁).includeCompact T) =
      (R).parabolicPair.inclusion ((C₁).tangent T) := by
  apply Subtype.ext
  apply Subtype.ext
  change ((C₁).includeCompact T : g) =
    (((R).parabolic.incl ((R).parabolicPair.inclusion ((C₁).tangent T))) : g)
  have he := congrArg (fun x : (Q₂).l ↦ (x : g))
    (DFunLike.congr_fun (R).parabolic_inclusion ((C₁).tangent T))
  have ha := DFunLike.congr_fun
    (contentStagesAmbient_inclusion n c (F ∘ c) (fun i j hij ↦ congrArg F hij)) ((C₁).tangent T)
  have hr := he.trans (ha.trans ((DFunLike.congr_fun (Q₁).levi_inclusion _).symm.trans ((C₁).tangent_eq T)))
  exact ((C₁).include_eq T).trans hr.symm

/-- The compact relative half-trace is the restriction of the actual
full-Cartan relative half-trace. -/
theorem contentStages_relativeCartanRho_eq_full :
    relativeCartanRho (N) (C₁) =
      (contentStagesRelativeFullRho n μ hμ hc F hmono hodd hs).comp (C₁).includeCompact := by
  letI := (R).radical_finite
  ext T
  change (1 / 2 : ℂ) * LinearMap.trace ℂ (R).radical.V
      ((R).radical.action ((R).parabolicPair.inclusion ((C₁).tangent T))) =
    (1 / 2 : ℂ) * LinearMap.trace ℂ (R).radical.V
      ((R).radical.action (contentStagesFullCartanSection n c F hodd ((C₁).includeCompact T)))
  exact congrArg (fun x : (R).parabolic ↦
    (1 / 2 : ℂ) * LinearMap.trace ℂ (R).radical.V ((R).radical.action x))
    (contentStagesFullCartanSection_compact n μ hμ hc F hmono hodd hs T).symm

/-- Half the actual relative nilradical trace is exactly the difference
of the two original parabolic half-sums on their common compact Cartan. -/
theorem contentStages_relativeCartanRho :
    relativeCartanRho (N) (C₁) =
      (Q₁).rhoU.comp (C₁).includeCompact - (Q₂).rhoU.comp (C₂).includeCompact := by
  rw [contentStages_relativeCartanRho_eq_full n μ hμ hc F hmono hodd hs,
    contentStages_relativeFullRho n μ hμ hc F hmono hodd hs]
  rfl

end ClassicalFPP.SectionFour
