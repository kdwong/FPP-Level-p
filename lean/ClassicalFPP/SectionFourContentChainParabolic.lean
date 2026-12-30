import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourContentChainGrading
import ClassicalFPP.SectionFourContentTransformInput

/-! The actual parabolic whose unitary factors are the nonzero content components. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

/-- The chain grading retains exactly the original zero axes. -/
theorem contentChainTransform_zero_iff {n : ℕ} (c : Fin n → ℝ) (i : Fin n) :
    contentChainGrading c (c i) = 0 ↔ c i = 0 := by
  constructor
  · intro he
    by_contra hi
    exact ((contentChainGrading_ne_zero_iff c i).mpr hi) he
  · intro he
    rw [he, contentChainGrading_zero]

theorem contentChainTransform_ne_zero {n : ℕ} (c : Fin n → ℝ) (hc : c ≠ 0) :
    contentChainGrading c ∘ c ≠ 0 := by
  intro he
  apply hc
  funext i
  exact (contentChainTransform_zero_iff c i).mp (congrFun he i)

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "F" => contentChainGrading (signedContent μ)
local notation "hm" => contentChainGrading_monotone (signedContent μ)
local notation "ho" => contentChainGrading_odd (signedContent μ)
local notation "hs" => contentChainTransform_ne_zero (signedContent μ) hc

/-- All content components are separated within the same original pair. -/
def contentChainParabolic := contentTransformParabolic n μ hμ (F) (hm) (ho) (hs)

def contentChainBottomLayerCartan := contentTransformBottomLayerCartan n μ hμ (F) (hm) (ho) (hs)

/-- The original prescribed lowest type supplies the actual input of 2.3. -/
def contentChainBottomLayerInput
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible) (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hδ : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))) :=
  contentTransformBottomLayerInput n μ hμ (F) (hm) (ho) (hs) X δ hX hlow hδ

end ClassicalFPP.SectionFour
