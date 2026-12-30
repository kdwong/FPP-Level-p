import AlgebraicFPP.Symplectic.SplitRowInducing
import AlgebraicFPP.Symplectic.SplitRowAxis
import AlgebraicFPP.Symplectic.SplitLevelNesting
import ClassicalFPP.SectionFourCoarseFullParameterShift
import ClassicalFPP.SectionFourContentTransformParameterShift
import ClassicalFPP.SectionFourContentTransformSelectedWeights
import ClassicalFPP.SectionFourOriginalCompactRho

/-! Compact and full Cartan restrictions of the refined Levi parameter on the actual signed axes. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1660000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


namespace LevelRefinement

open RealFineSupport
variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
  (F : ℝ → ℝ) (hm : Monotone F) (ho : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0) (a : ℝ) (ha : 0 < a)
local notation "G" => refineLevel F a
local notation "gm" => monotone hm a
local notation "go" => odd ho a
local notation "ht" => refine_ne_zero μ F ho hs a ha
local notation "s" => F ∘ signedContent μ
local notation "t" => refineLevel F a ∘ signedContent μ
local notation "R" => contentTransformParabolic n μ hμ G gm go ht
local notation "C₁" => contentTransformBottomLayerCartan n μ hμ G gm go ht


local notation "ω" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "c" => signedContent μ
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "m" => p + q
local notation "η" => contentLocalTwistedWeight s a μ
local notation "t₀" => contentLevelDelta s a
local notation "π₁" => contentLevelIndex (s) a
local notation "π₂" => contentNegativeLevelIndex (s) a
local notation "v" => Sum.elim (fun i : Fin p ↦ t ((π₁) i)) (fun i : Fin q ↦ -t ((π₂) i))
local notation "σ" => signedLevelIndex (s) a ha
local notation "l" => ((n + 1 : ℕ) : ℝ)
local notation "D₀" => originalNativeCompactCartanBasis n
local notation "Ξ" => originalNativeFullWeightBasis n
local notation "Λ" => Module.Dual ℂ (originalNativeFullCartan n)
local notation "Y₀" => splitRowAxis (s) a ha

theorem refined_angular (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hw : (η) = d.lowestWeight)
    (ζ : (C₁).Weight) (hz : ζ + (C₁).noncompactShift = (ω)) :
    ζ ∘ (Y₀) = fun i : Fin m ↦ (d.angularWeight (finSumFinEquiv.symm i) : ℂ) - ((l) : ℂ) := by
  funext i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin m).surjective i
  have he : ζ ((D₀) ((σ) j)) = (ω) ((D₀) ((σ) j)) - (C₁).noncompactShift ((D₀) ((σ) j)) :=
    eq_sub_iff_add_eq.mpr (LinearMap.congr_fun hz ((D₀) ((σ) j)))
  have hω : (ω) ((D₀) ((σ) j)) = (μ ((σ) j) : ℂ) :=
    congrFun (originalNativeCompactWeight_coordinates n (fun i ↦ (μ i : ℂ))) _
  have hκ : (C₁).noncompactShift ((D₀) ((σ) j)) =
      (symplecticRadicalWeightCoefficient (t) ((σ) j) : ℂ) :=
    contentTransform_noncompactShift_coordinates n μ hμ (G) (gm) (go) (ht) (C₁) _
  rw [Function.comp_apply,Equiv.symm_apply_apply,splitRowAxis_at,map_smul,smul_eq_mul,
    he,hω,hκ]
  simpa only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_intCast] using
    congrArg Complex.ofReal (angular_row μ hμ F hm ho a ha d hd hw j)

theorem refined_inducing (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hw : (η) = d.lowestWeight)
    (Φ : (Λ)) (hr : ∀ i, ((Ξ).repr Φ i).im = 0)
    (hlabel : d.LabelledCharacter
      (fun j ↦ (signedPair (c) (fun i ↦ ((Ξ).repr Φ i).re) ((σ) j)).2 + (t₀))) :
    d.InducingCharacter (l) (fun j ↦ (@Sub.sub (Λ) inferInstance Φ (R).rhoU)
      ((C₁).includeCompact ((Y₀) (finSumFinEquiv j)))) := by
  refine inducing_of_rows μ hμ F hm ho a ha d hd hw ((Ξ).repr Φ) hr hlabel _ ?_
  intro j
  have hφ : Φ ((C₁).includeCompact ((D₀) ((σ) j))) = (Ξ).repr Φ ((σ) j) := by
    rw [contentTransformCartan_includeCompact_eq]
    exact (originalNativeFullWeightBasis_repr_compact n Φ _).symm
  have hρ : (R).rhoU ((C₁).includeCompact ((D₀) ((σ) j))) =
      (gradingSign (t ((σ) j)) : ℂ) *
      ((n : ℂ) + 1 - (contentLevelDelta (t) ((v) j) : ℂ)) := by
    rw [contentTransformCartan_includeCompact_eq]
    exact contentTransform_rhoU_level_coordinates n μ hμ (G) (gm) (go) (ht) _
      (row_pos μ F ho a ha j) _ (row_grade μ F ho a ha j).1
  try dsimp only
  rw [splitRowAxis_at, map_smul, map_smul, smul_eq_mul]
  exact congrArg (fun z : ℂ ↦ (compactFactorSigns p q (finSumFinEquiv j) : ℂ) * z)
    (congrArg₂ (fun x y : ℂ ↦ x - y) hφ hρ)

end LevelRefinement
end ClassicalFPP.SectionFour
