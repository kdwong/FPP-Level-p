import AlgebraicFPP.Symplectic.SplitIntervalGrade
import ClassicalFPP.SectionFourContentTransformStages

/-! Normalized induction in stages for the refinement of one
absolute value of an arbitrary coarsened signed grading. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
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

theorem refine_ne_zero {n : ℕ} (μ : Fin n → ℤ)
    (F : ℝ → ℝ) (ho : ∀ x, F (-x) = -F x)
    (hs : F ∘ signedContent μ ≠ 0) (a : ℝ) (ha : 0 < a) :
    refineLevel F a ∘ signedContent μ ≠ 0 := by
  intro he
  apply hs
  funext i
  have h := restore ha ho (signedContent μ i)
  have hx : refineLevel F a (signedContent μ i) = 0 := congrFun he i
  have hz : collapse a 0 = 0 := by rw [collapse,neg_zero,sub_self]
  rw [hx,hz] at h
  exact h.symm

private theorem staged {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (f : ℝ → ℝ) (hf : Monotone f) (ho : ∀ z, f (-z) = -f z)
    (b c : Fin n → ℝ) (he : c = f ∘ b) (hb : b ≠ 0) (hc : c ≠ 0)
    (h₁ : ∀ β : (originalNativeFullCartan n).root,
      (originalLowestPositiveCartan n μ hμ).rootBase.IsPos β →
        0 ≤ (β.1 (originalNativeFullCartanParameter n b)).re)
    (h₂ : ∀ β : (originalNativeFullCartan n).root,
      (originalLowestPositiveCartan n μ hμ).rootBase.IsPos β →
        0 ≤ (β.1 (originalNativeFullCartanParameter n c)).re) :
    Nonempty (NestedNormalizedParabolicData (originalAdaptedGradingParabolic n μ hμ b hb h₁)
      (originalAdaptedGradingParabolic n μ hμ c hc h₂)) := by
  subst c
  exact ⟨adaptedGradingNestedData n μ hμ f hf ho b hb hc h₁ h₂⟩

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
local notation "Q" => contentTransformParabolic n μ hμ F hm ho hs
local notation "C₁" => contentTransformBottomLayerCartan n μ hμ G gm go ht
local notation "C₂" => contentTransformBottomLayerCartan n μ hμ F hm ho hs

theorem nested : Nonempty (NestedNormalizedParabolicData (R) (Q)) :=
  staged μ hμ (collapse a) (collapse_monotone a) (collapse_odd a) (t) (s)
    (funext fun i ↦ (restore ha ho (signedContent μ i)).symm) (ht) hs
    (originalContentTransform_adapted n μ hμ (G) (gm) (go))
    (originalContentTransform_adapted n μ hμ F hm ho)

end LevelRefinement
end ClassicalFPP.SectionFour
